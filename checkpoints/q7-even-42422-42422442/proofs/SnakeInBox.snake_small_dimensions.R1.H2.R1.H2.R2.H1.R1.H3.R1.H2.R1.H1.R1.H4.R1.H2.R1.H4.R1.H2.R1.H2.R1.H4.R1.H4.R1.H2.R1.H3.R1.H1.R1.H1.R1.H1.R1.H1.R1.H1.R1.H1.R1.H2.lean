import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29888 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 9371900836136794882072) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 7379562420672666271798) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 103363623419918) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739467) (lf 7526956208386795044880) (lf 1006739467) (lf 1006739467)) (node (lf 105564995911824) (lf 7379562407478526738462) (lf 105564995911824) (lf 105564995911824)) (node (lf 8855446076609906933904) (lf 7822320312737077985344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 792723702155706404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844559503) (lf 123154966773776) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524816023605) (lf 8855301938875533361192) (lf 66524816023605) (lf 66524816023605)) (node (lf 679963) (lf 14966620196) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 882808892869345328) (lf 2072701) (lf 2072701))) (node (node (lf 221195) (lf 109961363914776) (lf 221195) (lf 221195)) (node (lf 15503794375) (lf 136353267253326) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 6272631652368769122316) (lf 7852630117) (lf 7852630117)) (lf 3408159))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 7527028273677414498334) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 9298086854736732602422) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 93468420816916) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140957189) (lf 9297870661063897497616) (lf 1140957189) (lf 1140957189)) (node (lf 31339638579221) (lf 9150512888952648220702) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 8855446067257749012544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867093) (lf 12617809956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1220629) (lf 9150485859658302554128) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 100067638165556) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 11812110384) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579279) (lf 9150395792063801491480) (lf 10671579279) (lf 10671579279)) (node (lf 99135754527527676485877768) (lf 139654889193596) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 93467883945996) (lf 6912794663) (lf 6912794663)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 163834346430474) (lf 139648580960286) (lf 163834346430474) (lf 163834346430474)) (node (lf 62128917192781) (lf 113263120072776) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 9932570644) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9961376916589078724614) (lf 105562780467216) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 846776247694688404) (lf 112161460944936) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023623) (lf 9298086864632337252424) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 846773498377797674) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230218758660702340) (lf 9371954874934276915216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 794719) (lf 8560036922513145774088) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 13153894456) (lf 3285391) (lf 3285391))) (node (node (lf 123155906756752) (lf 116558433779736) (lf 123155906756752) (lf 123155906756752)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 9395699724) (lf 66527500509225) (lf 66527500509225)) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351106279309082636) (lf 7600878300367170224158) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 132506252353743) (lf 139651802185806) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 846768000416923684) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398543) (lf 8264952072126085890064) (lf 44533509398543) (lf 44533509398543)) (node (lf 855784546461073558) (lf 8264961092519480180776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368585) (lf 9298276019115222040654) (lf 14564368585) (lf 14564368585)) (node (lf 136905708339416) (lf 12617859114) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12282159239) (lf 9297870665461944008728) (lf 12282159239) (lf 12282159239)) (node (lf 117111747322053) (lf 116561118134336) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764496) (lf 129751499767816) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457297) (lf 1540212) (lf 3457297) (lf 3457297))) (node (node (lf 1324114368224616454) (lf 8855337958876459368472) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 100344827939107644646129676) (lf 9371900851529957670964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803241) (lf 114358605185036) (lf 136905372803241) (lf 136905372803241)) (lf 3539277)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 9150666008041444212760) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 8265006136212335362102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 130851414065166) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 9297843639466133225488) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475564830864) (lf 9150449838557864919070) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1745107) (lf 9298059838636526469184) (lf 1745107) (lf 1745107)) (node (lf 8892402629997261095088) (lf 97867541135396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 139647641436176) (lf 11879456909) (lf 11879456909)) (node (lf 35737953443865) (lf 9150485872852442087464) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 1728568) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436586065690716) (lf 103365905121328) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 156132396138508) (lf 131951596797976) (lf 156132396138508) (lf 156132396138508)) (node (lf 1035941177416278150) (lf 136353669906516) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852564517) (lf 7010501415318493364236) (lf 7852564517) (lf 7852564517)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 98966650126366) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412365) (lf 9371954895824997842998) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152652) (lf 7010555462912068419604) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 630797) (lf 92368640737296) (lf 630797) (lf 630797)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 9150666030031676768320) (lf 679959) (lf 679959)) (node (lf 68727329169461) (lf 11006804004) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3556974613) (lf 8265060158517142978576) (lf 3556974613) (lf 3556974613)) (node (lf 1432179870104207390) (lf 112162266251316) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 6241820749) (lf 7231763262812585050120) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 12617924658) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 7084369463003828371480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035269) (lf 9297978767246163886132) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 7010555458514021908492) (lf 15638257831) (lf 15638257831)) (lf 3195187))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 15704875146) (lf 7527082316872943042590) (lf 15704875146) (lf 15704875146)) (node (lf 53331750363153) (lf 136352864600136) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 12617678868) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 113810124955787) (lf 116557896908816) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 136350717116456) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 9298239987019668127816) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 96768432144426) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910035) (lf 6198817661073102192664) (lf 1677910035) (lf 1677910035)) (node (lf 175926223028272) (lf 1572928) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 8560081958509419560968) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 15838576696) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 1062952875548573708) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205))) (node (node (node (lf 79791760605869320014209028) (lf 3441023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7583703081) (lf 9297978755151535980574) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 139652204838996) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 765702100364902436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398537) (lf 9371756716550672252944) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 109962437656616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950553) (lf 9298239993616737894484) (lf 16711950553) (lf 16711950553)) (node (lf 136905708339416) (lf 1062942978333311018) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330428896601853558792) (lf 92369177608216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 846754804666581004) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 1062953973449588798) (lf 3408153) (lf 3408153))) (node (node (lf 127005875298439) (lf 7600977376260437671960) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912724033677) (lf 9298239976024551850036) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 129751768203276) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359)))) (node (node (node (node (lf 80273610948740) (lf 3408225) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833158153) (lf 9372062965723380514840) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858267791) (lf 7527172402059630149686) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389533805) (lf 90169885884436) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 6715326490739862650896) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 8855337962174994251806) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 9150503900445091135552) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 1071946878650089508) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026940553) (lf 8855301925681393827856) (lf 14026940553) (lf 14026940553)) (node (lf 94298575369917379513745432) (lf 9150503887250951602216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056413) (lf 129756533588076) (lf 2056413) (lf 2056413)) (node (lf 139104127525053) (lf 855780694008774704) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1279072873453092876) (lf 6715425574329711493144) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 57729796874309) (lf 136354475212896) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 91268860657676) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 109961766567966) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434569) (lf 112163071557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 801722101290909716) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 7600815242275805528080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 9298239963929923944478) (lf 64324987297813) (lf 64324987297813)) (node (lf 974871) (lf 9372081002112122585152) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 8560081975002093977638) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704687637) (lf 9371864802941729341456) (lf 5704687637) (lf 5704687637)) (node (lf 140200686117023) (lf 136351522422836) (lf 140200686117023) (lf 140200686117023)) (node (lf 761933) (lf 81372987424776) (lf 761933) (lf 761933)) (node (lf 1148555360443547838) (lf 11946328114) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12953313425) (lf 7822239225953552613400) (lf 12953313425) (lf 12953313425)) (node (lf 7969930299079227113608) (lf 112162266251316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 792710508016173068) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267627) (lf 8855247890182446678046) (lf 7315267627) (lf 7315267627)) (node (lf 101553901350691461164236816) (lf 131955086458956) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144045712696983758) (lf 114359142055956) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394321764486) (lf 138548129792016) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104730989123407855638) (lf 7379508369780556333096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 9150512914241415659596) (lf 5973385241) (lf 5973385241)) (node (lf 66528440295481) (lf 1062942977796014122) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080563219) (lf 86871619387416) (lf 2080563219) (lf 2080563219)) (node (lf 12953575601) (lf 1736788) (lf 12953575601) (lf 12953575601)) (node (lf 1843297) (lf 1044909887320424456) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 13154877508) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063557) (lf 7600923333064909127704) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162629) (lf 8855337974269622157364) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 7231979437793722482700) (lf 136904835915977) (lf 136904835915977)) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 5829855753602429288464) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416572945) (lf 112160789856286) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579089) (lf 139653010145376) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 765702104391434276) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605734408) (lf 7527091316375616405520) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136309) (lf 136350717116456) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 9372081032898448162936) (lf 16711884953) (lf 16711884953)) (node (lf 8523833459) (lf 7010564485504485965872) (lf 8523833459) (lf 8523833459))) (node (node (lf 10330573028832560971784) (lf 8855193843688383250456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 954875284611965060) (lf 138551887888456) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1990887) (lf 6493920523659648335884) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 129756331606096) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981128999046) (lf 9371864807339775852568) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306960629901) (lf 109963377180726) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052578913616040) (lf 846758103335731214) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 6715371534432717832222) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532684431) (lf 8265060179407863906358) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 765693304271880212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 7526983229984559317008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133052988022930) (lf 8855355976573503766558) (lf 133052988022930) (lf 133052988022930)) (node (lf 990910679573217476) (lf 9298086860234290741312) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727597867123) (lf 936852087592583204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 82814444134824463330082835) (lf 7527172381168909221904) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16913006781) (lf 8855446054063609479208) (lf 16913006781) (lf 16913006781)) (node (lf 2056403) (lf 5239505895649074839560) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 127555160834096) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399830) (lf 7527082313574408159256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 138554572243056) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1062977070777794724) (lf 846770197829599244) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 123155906297886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434513) (lf 131954281152576) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 103364025581588) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1171471) (lf 9371702673355143708688) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 9372080983420424912926) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 9150503904843137646664) (lf 1777815) (lf 1777815)) (node (lf 8523800631) (lf 11140530214) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 9150539902853831098384) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287656606) (lf 105565330604086) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980386013) (lf 6494001586253917896712) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 1540152) (lf 3162371) (lf 3162371))) (node (node (lf 15100747921) (lf 105563317338136) (lf 15100747921) (lf 15100747921)) (node (lf 8560262142083443753096) (lf 136351522422836) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454227529) (lf 97865930522636) (lf 62129454227529) (lf 62129454227529)) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288637453) (lf 100066161770526) (lf 3288637453) (lf 3288637453)) (node (lf 114912858316945) (lf 123159127523406) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946225) (lf 130851816718356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854093) (lf 7084360451406527102992) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642841239) (lf 100066832859176) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 9298239989218691383372) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466033208) (lf 936852087995236394) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282175639) (lf 7600770210677578252312) (lf 12282175639) (lf 12282175639)) (node (lf 46734412161093) (lf 2064508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 104462731952136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293455) (lf 15570796648) (lf 3293455) (lf 3293455))) (node (node (lf 125355601207428) (lf 9298023787849274884120) (lf 125355601207428) (lf 125355601207428)) (node (lf 100344827939109294114947140) (lf 9298077846437966217268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 107761535320076) (lf 132506789388457) (lf 132506789388457)) (lf 3391821))) (node (node (node (lf 7379382255801213173892) (lf 6715299469142098378768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751733905) (lf 131951999451166) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353681) (lf 138555109113976) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 846773497975144484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114908697059469) (lf 105562780467216) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772715033) (lf 7527136365566029725736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007709) (lf 1004399484933111844) (lf 1007709) (lf 1007709)) (node (lf 16980599019) (lf 1044931877552980016) (lf 16980599019) (lf 16980599019))) (node (node (lf 972861642219094152) (lf 98966247473176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 138552156323916) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 7010429357724455305228) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 15838642284) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174565) (lf 9371873814539030609944) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132620) (lf 123157516910646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 9529917454) (lf 16040960235) (lf 16040960235)) (lf 3473749))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490135) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727649128487) (lf 9150593950447406153752) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465414) (lf 7527136373262611120182) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 12617629710) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 7600743184681767469072) (lf 2885787659) (lf 2885787659)) (node (lf 131954281685160) (lf 7527136360068471586846) (lf 131954281685160) (lf 131954281685160)) (node (lf 8855446076609772716176) (lf 8265042170506912530496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 96768029491236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 131951059927056) (lf 9731940489) (lf 9731940489)) (node (lf 31339638497305) (lf 9298023796645367906344) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007691) (lf 14161362986) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 936852088397889584) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579283) (lf 112160387203096) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 138552290541646) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 6493992581253686394892) (lf 7315693637) (lf 7315693637)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3309923) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 7600815249972386922526) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 9371873831031705026614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 6567833605142233874452) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 139277) (lf 9371657637358869921808) (lf 139277) (lf 139277)) (node (lf 64325255864371) (lf 9298086841542593069086) (lf 64325255864371) (lf 64325255864371)) (node (lf 729159) (lf 9150593972437638709312) (lf 729159) (lf 729159)) (node (lf 68727597867061) (lf 8707718976887310499876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677893651) (lf 9298059812248247402512) (lf 1677893651) (lf 1677893651)) (node (lf 69823350956087) (lf 1474612) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 5460875831733246869512) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 1062947375842525234) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819095707) (lf 9297969744653746339864) (lf 12819095707) (lf 12819095707)) (node (lf 99135754527527676485861384) (lf 100067638165556) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 6567833600744187363340) (lf 16040927463) (lf 16040927463)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 1400970) (lf 6715425577628246376478) (lf 1400970) (lf 1400970)) (node (lf 53331750395921) (lf 116561655005256) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 1044938477575929876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9961593089371192508422) (lf 109960827043856) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103366241058964) (lf 113260972589096) (lf 103366241058964) (lf 103366241058964)) (node (lf 1630359) (lf 9371873840927309676616) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 7010555475006696325162) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 9298275985030361579536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047669808) (lf 131953610063926) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 846770197561163784) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 13959299128) (lf 3293443) (lf 3293443))) (node (node (lf 123158188507288) (lf 123155503644696) (lf 123158188507288) (lf 123158188507288)) (node (lf 13758980235) (lf 7600923348458071916596) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 882808890453426188) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 7822239229252087496734) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175837705) (lf 8855247882485865283600) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 9297978760649094119464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 9372062995410194464846) (lf 16711885013) (lf 16711885013)) (node (lf 16712122600) (lf 8707718980185845383210) (lf 16712122600) (lf 16712122600))) (node (node (lf 1253401) (lf 9371657641756916432920) (lf 1253401) (lf 1253401)) (node (lf 112713432342661) (lf 131954281152576) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 130851011411976) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 7674728344649111994430) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912192706764806) (lf 9150485864056349065240) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100344827939109294114897932) (lf 9298167918430513791028) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 8707908114877520871436) (lf 132506789159081) (lf 132506789159081)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 9298239960631389061144) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 6493992585651732906004) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 9371630615761105649680) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298023791147809767454) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9371846814931498893376) (lf 1990867) (lf 1990867)) (node (lf 1085498367919390896) (lf 103365099323428) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 7379562399781945344016) (lf 14026940557) (lf 14026940557)) (node (lf 66524816023593) (lf 9298059825442386935848) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827037) (lf 1826872) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347548) (lf 12617908272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279072873453092876) (lf 136349643374616) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1646665) (lf 138552693194836) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 7674584201973245181964) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 100066161770526) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434573) (lf 9298276005921082507318) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416012) (lf 8707655917696434176020) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787531) (lf 7084306408210998558736) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 9298167906335885885470) (lf 31339638464533) (lf 31339638464533)) (node (lf 778263) (lf 9298239982621621616704) (lf 778263) (lf 778263)) (node (lf 112434676557187077582389300) (lf 846770199574429734) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5704458261) (lf 8855355968876922372112) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719620923899934) (lf 116560312827956) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 8389369941) (lf 639585921662042120) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 8707718984583891894322) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10671562897) (lf 7379517368183718068248) (lf 10671562897) (lf 10671562897)) (node (lf 128107668906181) (lf 9371765743541136310324) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 7674638245168773726220) (lf 16040911047) (lf 16040911047)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 15704875146) (lf 7600869293167915466782) (lf 15704875146) (lf 15704875146)) (node (lf 62127843385361) (lf 138551887888456) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796814) (lf 8707718968091217477652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 711647915559436422) (lf 123154966773776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 138549740404776) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 9372026963314640552008) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 801734195918815274) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080579607) (lf 86871619387416) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047669808) (lf 1638472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 96766150443016) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 950328) (lf 3547567) (lf 3547567))) (node (node (lf 3557105701) (lf 139648178307096) (lf 3557105701) (lf 3557105701)) (node (lf 59928551710789) (lf 9150449850652492824628) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803303) (lf 1071960074803331084) (lf 136905372803303) (lf 136905372803303)) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 3473791) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477585) (lf 9371765731446508404766) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 131956428636256) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510992432) (lf 846770199440212004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10035389073414974177288) (lf 100065222246416) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 112161460944936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272217) (lf 9298276029010826690656) (lf 15101272217) (lf 15101272217)) (node (lf 16712007896) (lf 129753781469226) (lf 16712007896) (lf 16712007896))) (node (node (lf 10330573011789929414664) (lf 7084306412609045069848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 7674485122781442850828) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 129755123646526) (lf 3424537) (lf 3424537))) (node (node (lf 100066833784966) (lf 8855355973274968883224) (lf 100066833784966) (lf 100066833784966)) (node (lf 121510062301325) (lf 9372026952319524274228) (lf 121510062301325) (lf 121510062301325)) (node (lf 8855486620552901755048) (lf 130851279847436) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490127)))) (node (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 9372080980121890029592) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967695) (lf 7600959378354602573878) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 747678905762365460) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (node (lf 100067639189650) (lf 9150485867354883948574) (lf 100067639189650) (lf 100067639189650)) (node (lf 102762974726248130400632900) (lf 9298077853035035983936) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 90167738564644) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027202705) (lf 9150449830861283524624) (lf 14027202705) (lf 14027202705)) (node (lf 139101174472885) (lf 9298077839840896450600) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810587) (lf 14161510516) (lf 1810587) (lf 1810587)) (node (lf 139105000063196) (lf 104465416306736) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 156136825323532) (lf 98966247473176) (lf 156136825323532) (lf 156136825323532)) (node (lf 44535120437257) (lf 138553498501216) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 6494019602851450667020) (lf 15906676933) (lf 15906676933)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 112160789856286) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535523123217) (lf 113262583201856) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574823) (lf 846774596413046804) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112159850864778) (lf 8855193839290336739344) (lf 112159850864778) (lf 112159850864778)) (node (lf 11363716797751741415444) (lf 9372026940224896368670) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 103367511432038938879508502) (lf 7600977402648716738632) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 96768163708966) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 8855364976076177129488) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833759) (lf 138550545711156) (lf 140200551833759) (lf 140200551833759)) (node (lf 1024093) (lf 6493992579054663139336) (lf 1024093) (lf 1024093)) (node (lf 1148555359906676926) (lf 104466221613112) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100797073) (lf 8264961083723387158552) (lf 15100797073) (lf 15100797073)) (node (lf 8560226109437932765320) (lf 116560312827956) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 96766418878476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211577))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 2885984269) (lf 9150395795362336374814) (lf 2885984269) (lf 2885984269)) (node (lf 114912858317001) (lf 136353133035596) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 127553281785876) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 139647641436176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104703966975552176150) (lf 8264952085320225423400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 9298086866831360507980) (lf 6510288969) (lf 6510288969)) (node (lf 66528306077753) (lf 93466273447978) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080563207) (lf 7084261376612771282968) (lf 2080563207) (lf 2080563207)) (node (lf 12953559217) (lf 1835104) (lf 12953559217) (lf 12953559217)) (node (lf 12986944728738600517712) (lf 9127264264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 1062963873886077008) (lf 3293449) (lf 3293449))) (node (node (lf 125906229469349) (lf 7822284261949826400280) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 9150485879449511854132) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 8707718963693170966540) (lf 136904835915945) (lf 136904835915945)) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 6198790635077291409424) (lf 110512261177481) (lf 110512261177481)) (node (lf 62126769446953) (lf 113260301500446) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 136355548954736) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 93469494558756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 7600878292670588829712) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953558569) (lf 138549740404776) (lf 35737953558569) (lf 35737953558569)) (node (lf 9150593986187708924056) (lf 950356287794053132) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523833451) (lf 801737498480230448) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268893333) (lf 9150341748868272947224) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878649892996) (lf 139651399532616) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990891) (lf 6567707499954620760076) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 129757942218856) (lf 3375389) (lf 3375389))) (node (node (lf 126456052375686) (lf 8855364980474223640600) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854109071898132676) (lf 112162400469046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1925227) (lf 846767998940528654) (lf 1925227) (lf 1925227)) (lf 3375445)))) (node (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 92369580261406) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297862) (lf 9298077847537477845046) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 846770198366470164) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 7600770206279531741200) (lf 1155085) (lf 1155085)) (node (lf 133053122240658) (lf 9298077834343338311710) (lf 133053122240658) (lf 133053122240658)) (node (lf 8117540287063797563540) (lf 8855392024062220468288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528306159701) (lf 1044938478649671716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 7600959357463881646096) (lf 10403094675) (lf 10403094675)) (node (lf 16912982196) (lf 9371954888128416448552) (lf 16912982196) (lf 16912982196)) (node (lf 2056395) (lf 6493884492663606050824) (lf 2056395) (lf 2056395)) (node (lf 1139548160517701820) (lf 1062946276868194352) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399822) (lf 7600869289869380583448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 139654083887216) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 7010528436916257636364) (lf 7449944167) (lf 7449944167)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881915957384) (lf 131951999451166) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 53331750395977) (lf 136352327729216) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 855765297222058004) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17043571204107) (lf 98965710602256) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915996881045) (lf 1376296) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 9298077857433082495048) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 12617826342) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 9298113855443775946768) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139650863194270) (lf 112162400469046) (lf 139650863194270) (lf 139650863194270)) (node (lf 14832804045) (lf 747672308692598792) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 882809985133166648) (lf 3195139) (lf 3195139))) (node (node (lf 15101075609) (lf 109961363914776) (lf 15101075609) (lf 15101075609)) (node (lf 1663051) (lf 138550545711156) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 103363488710668) (lf 66528037642313) (lf 66528037642313)) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315267621) (lf 7084369466302363254814) (lf 7315267621) (lf 7315267621)) (node (lf 123709085573321) (lf 131955220676686) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 9933062164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 7379508356586416799760) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322675) (lf 7379517376979811090472) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 9298276018015710412876) (lf 5973286937) (lf 5973286937)) (node (lf 113643491687329514818043960) (lf 1044938479052324906) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10671546515) (lf 7822131139562495524888) (lf 10671546515) (lf 10671546515)) (node (lf 46734412128261) (lf 2080894) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 7674728314962298044424) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 129754989494380) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682362613892) (lf 9371810764144247308312) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100344237589254090412032012) (lf 9371864822732938641460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899593) (lf 8560226075896518934540) (lf 136904835899593) (lf 136904835899593)) (lf 3440973))) (node (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132504104607913) (lf 136350046027806) (lf 132504104607913) (lf 132504104607913)) (node (lf 8855446076609906966728) (lf 139654620758136) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 7010555471708161441828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956873) (lf 109960827043856) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 7600923341861002149928) (lf 66524279136281) (lf 66524279136281)) (node (lf 761883) (lf 122606552809508) (lf 761883) (lf 761883)) (node (lf 17114816755) (lf 1062946276330897456) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 139651667968076) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 8707529812508821061644) (lf 7852597349) (lf 7852597349)) (lf 3490077)) (node (node (lf 22542605918217) (lf 8265096191712208519192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 136351656640566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 882808890587643918) (lf 16846266603) (lf 16846266603)) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 9298167903037351002136) (lf 31338833174537) (lf 31338833174537)) (node (lf 100948774286038799349235726) (lf 7600923349557583544374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 114358739402766) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 8855121781696298680336) (lf 2885804043) (lf 2885804043)) (node (lf 131953274978448) (lf 7822284265248361283614) (lf 131953274978448) (lf 131953274978448)) (node (lf 696403) (lf 8855337980866691924032) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 801730897383931940) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97316510998665) (lf 136349106503696) (lf 97316510998665) (lf 97316510998665)) (node (lf 66524279119913) (lf 9371810772940340330536) (lf 66524279119913) (lf 66524279119913)) (node (lf 614427) (lf 116011094638640) (lf 614427) (lf 614427)) (node (lf 1711436586065756268) (lf 1044938479454978096) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579275) (lf 113259898847256) (lf 10671579275) (lf 10671579275)) (node (lf 15503843527) (lf 139651802185806) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 738667308461096972) (lf 7315693605) (lf 7315693605)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 8855193846986918133790) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 9371900852629469298742) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 792714902036152340) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167521805) (lf 92368640737296) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 9371873817837565493278) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 9298167925027583557696) (lf 974937) (lf 974937)) (node (lf 66528306045013) (lf 1062939679798427684) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5704425491) (lf 9371846788543219826704) (lf 5704425491) (lf 5704425491)) (node (lf 69823350956063) (lf 105565196386356) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 6493893499862860808200) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 11945836594) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546511) (lf 9371756720948718764056) (lf 10671546511) (lf 10671546511)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 792710503989641228) (lf 16577798375) (lf 16577798375)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 1917099) (lf 98966650126366) (lf 1917099) (lf 1917099)) (node (lf 62127843418129) (lf 123158724870216) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485263) (lf 1062952876085444628) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961593097067841052678) (lf 112159850332176) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1499191) (lf 123156577386536) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 9150539933640156676168) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 8707655929791062081578) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813060) (lf 9372062961325334003728) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1441187619047669808) (lf 138550679928886) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 792708304966385672) (lf 1040479) (lf 1040479)) (node (lf 3326211) (lf 15570108472) (lf 3326211) (lf 3326211))) (node (node (lf 123158188507280) (lf 131951596797976) (lf 123158188507280) (lf 123158188507280)) (node (lf 15772278987) (lf 7822284277342989189172) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 936852085981970444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362477609) (lf 8264961087021922041886) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595473) (lf 136353669906516) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 91270471270436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 9150395787665754980368) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 9371765736944066543656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368537) (lf 9150593983432754987092) (lf 14564368537) (lf 14564368537)) (node (lf 16712122584) (lf 855777395473891370) (lf 16712122584) (lf 16712122584))) (node (node (lf 31337759301641) (lf 92369177608216) (lf 31337759301641) (lf 31337759301641)) (node (lf 125908377215173) (lf 136352327729216) (lf 125908377215173) (lf 125908377215173)) (node (lf 876645) (lf 9127755784) (lf 876645) (lf 876645)) (node (lf 3391763) (lf 107764890763326) (lf 3391763) (lf 3391763))) (node (node (lf 100616656707719) (lf 9298059816646293913624) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886871693) (lf 9371954894725486215220) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 127552744914956) (lf 136904835670185) (lf 136904835670185)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 9372026936926361485336) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405666967755) (lf 9150449851752004452406) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389501035) (lf 738671706507608084) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 86871082516496) (lf 13624254603) (lf 13624254603)) (node (lf 1378164161762459699) (lf 9371810767442782191646) (lf 1378164161762459699) (lf 1378164161762459699)) (node (lf 1728659) (lf 7600977398250670227520) (lf 1728659) (lf 1728659)) (node (lf 1085498367650955440) (lf 1044925280483213348) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 114910844559501) (lf 7527136352371890192400) (lf 114910844559501) (lf 114910844559501)) (node (lf 66524816023577) (lf 9371846801737359360040) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810643) (lf 116011631607876) (lf 1810643) (lf 1810643)) (node (lf 1711436585663037532) (lf 7231979457584931782704) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 156136825372692) (lf 138548666662936) (lf 156136825372692) (lf 156136825372692)) (node (lf 40136939708425) (lf 139652204838996) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 1294366) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523155985) (lf 9372080996614564446262) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930598604) (lf 792714906062684180) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787525) (lf 7379454313390888255504) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864357) (lf 9371954882630858309662) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 9298276011418640646208) (lf 974919) (lf 974919)) (node (lf 112434528969722038816768052) (lf 792724797640802342) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 9150503874056812068880) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372703) (lf 123157382692916) (lf 106115691372703) (lf 106115691372703)) (node (lf 761941) (lf 6051198663690790535176) (lf 761941) (lf 761941)) (node (lf 140204578824383) (lf 114361155321906) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12953313433) (lf 7527091320773662916632) (lf 12953313433) (lf 12953313433)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8560081960708442816524) (lf 16040911015) (lf 16040911015)) (lf 3522869))) (node (node (node (lf 11208417415) (lf 3473785) (lf 11208417415) (lf 11208417415)) (node (lf 3288686629) (lf 7822230222052832739358) (lf 3288686629) (lf 3288686629)) (node (lf 62128917192721) (lf 139651399532616) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374734) (lf 855765300845985812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 927820697673220230) (lf 131951059927056) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680295) (lf 139649252048936) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 9298276015816687157320) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 7010564482205951082538) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 6641539518842936737816) (lf 1677910023) (lf 1677910023)) (node (lf 175926222979120) (lf 1671244) (lf 175926222979120) (lf 175926222979120)) (node (lf 2089183) (lf 7010564463514253410312) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 12752224318) (lf 3178761) (lf 3178761))) (node (node (lf 6778429477) (lf 7379562404179991855128) (lf 6778429477) (lf 6778429477)) (node (lf 42336231399437) (lf 9298023803242437673012) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 103363489202188) (lf 132506789404873) (lf 132506789404873)) (lf 3342661))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583834161) (lf 105563719991326) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 136354475212896) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510795824) (lf 7010528450110397169700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389090457605750796) (lf 7084369458605781860368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953558581) (lf 116559507521576) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885001) (lf 9372081019704308629600) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 11409457194) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988180) (lf 7527028270378879615000) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125907840311429) (lf 131954818023496) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 6051198665889813790732) (lf 1990885) (lf 1990885)) (node (lf 3473689) (lf 12751634494) (lf 3473689) (lf 3473689))) (node (node (lf 126456052383911) (lf 9150503878454858579992) (lf 126456052383911) (lf 126456052383911)) (node (lf 130306155323533) (lf 9298276004821570879540) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150634525732254580904) (lf 9396191244) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539279)))) (node (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 92369580261406) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 9298059833138968330294) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 7010510426915794632724) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476885643) (lf 7084261372214724771856) (lf 11476885643) (lf 11476885643)) (node (lf 133053122248883) (lf 9298059819944828796958) (lf 133053122248883) (lf 133053122248883)) (node (lf 102762089264516544363790356) (lf 8855365002464456196160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846315699) (lf 11006312484) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638247921714299016) (lf 9298023783451228373008) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12886450356) (lf 9371864816135868874792) (lf 12886450356) (lf 12886450356)) (node (lf 2056415) (lf 1728700) (lf 2056415) (lf 2056415)) (node (lf 139105000063164) (lf 107763951239216) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 6567806579146423091212) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 113260301500446) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192783) (lf 116561118134336) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 7010564470111323176980) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112159649513604) (lf 9150341744470226436112) (lf 112159649513604) (lf 112159649513604)) (node (lf 103915996995749) (lf 9298275992726942973982) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 8265060189303468556360) (lf 1777863) (lf 1777863)) (node (lf 8523800691) (lf 103365233541158) (lf 8523800691) (lf 8523800691))) (node (node (lf 117108257235077) (lf 9150512881256066826256) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935550622) (lf 139650057355316) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 846766899026231304) (lf 15101305045) (lf 15101305045)) (node (lf 1148553160883421374) (lf 129754989428792) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15101075615) (lf 9297978751853001097240) (lf 15101075615) (lf 15101075615)) (node (lf 8560262138234951729288) (lf 123157382692916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 801717703244398604) (lf 1908841) (lf 1908841)) (lf 3244351))) (node (node (node (lf 13745036271623) (lf 3375485) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315218469) (lf 9297969747952281223198) (lf 7315218469) (lf 7315218469)) (node (lf 123709085573325) (lf 138552156323916) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 1062930883705405460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 6715425569931664982032) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 8855247895680004816936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 9298167931624653324364) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 11408965674) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3691241495) (lf 7379409281792660979736) (lf 3691241495) (lf 3691241495)) (node (lf 106115624304816) (lf 1966192) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 936852085713534984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326217) (lf 13960183888) (lf 3326217) (lf 3326217))) (node (node (lf 98967322140804) (lf 8855301930079440338968) (lf 98967322140804) (lf 98967322140804)) (node (lf 59928820162573) (lf 9371846808334429126708) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803301) (lf 855760902799474700) (lf 136905372803301) (lf 136905372803301)) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446929) (lf 116558836432926) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 138554572243056) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107217) (lf 6567833613938326896676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956877) (lf 9297978747454954586128) (lf 9731956877) (lf 9731956877)) (node (lf 35737953558553) (lf 139649252048936) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 116011094343692) (lf 761939) (lf 761939)) (node (lf 17114833147) (lf 103365904629808) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268876937) (lf 9297915701458217795608) (lf 10268876937) (lf 10268876937)) (node (lf 1026937276696404100) (lf 116561923440716) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 133056612319460) (lf 666609714423037964) (lf 133056612319460) (lf 133056612319460)) (node (lf 3391773) (lf 130857453863016) (lf 3391773) (lf 3391773))) (node (node (lf 1384489) (lf 9150512885654113337368) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 113261912113206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 846773496498749454) (lf 7449976939) (lf 7449976939)) (lf 3391829)))) (node (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 7084306415907579953182) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 9371864823832450269238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 7010528441314304147476) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140957195) (lf 8855148803294062952464) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 990910679573217428) (lf 9150539929242110165056) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 64329148440629) (lf 1062952877159186468) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12013707411) (lf 8265042144118633463824) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550132) (lf 9298239969427482083368) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056347) (lf 846753704886501384) (lf 2056347) (lf 2056347)) (node (lf 139104060407996) (lf 129754184122416) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10551960982613777367054) (lf 8264952076524132401176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754491495030974873608) (lf 138555109113976) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274535) (lf 8707628891700623392780) (lf 7047274535) (lf 7047274535)) (lf 3162411))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881915941000) (lf 136350046027806) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62127843418185) (lf 138551351017536) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 1062930883168108564) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 17043571204103) (lf 100065222246416) (lf 17043571204103) (lf 17043571204103)) (node (lf 103366241173668) (lf 105564391079976) (lf 103366241173668) (lf 103366241173668)) (node (lf 2023635) (lf 8855365006862502707272) (lf 2023635) (lf 2023635)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 9150593946049359642640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287656606) (lf 113261912113206) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980353237) (lf 846767998537875464) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 1062953972912341048) (lf 3252619) (lf 3252619))) (node (node (lf 15101075601) (lf 112160387203096) (lf 15101075601) (lf 15101075601)) (node (lf 5302231115) (lf 139650057355316) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1044912086343680012) (lf 66528037642281) (lf 66528037642281)) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315267597) (lf 7379517371482252951582) (lf 7315267597) (lf 7315267597)) (node (lf 132505178595529) (lf 136353267253326) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854089) (lf 7527082309176361648144) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642742935) (lf 7527091329569755938856) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 9150666037728258162766) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 1062952877561839658) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282159251) (lf 8264852997332330070040) (lf 12282159251) (lf 12282159251)) (node (lf 11953940561512800755716) (lf 112163071557696) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15101305041) (lf 107761266884616) (lf 15101305041) (lf 15101305041)) (node (lf 3375377) (lf 15839232108) (lf 3375377) (lf 3375377))) (node (node (lf 125356406513796) (lf 7527172385566955733016) (lf 125356406513796) (lf 125356406513796)) (node (lf 100344827885064449117683724) (lf 8855392017465150701620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835899561) (lf 8707800028486463782924) (lf 136904835899561) (lf 136904835899561)) (lf 3457357))) (node (node (node (lf 7379454317793767399558) (lf 7084234350616960499728) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030800529) (lf 138549069316126) (lf 132503030800529) (lf 132503030800529)) (node (lf 8855378520966094717072) (lf 139654889193596) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 8560081973902582349860) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 112159850332176) (lf 11879456911) (lf 11879456911)) (node (lf 35737953542185) (lf 7822284270745919422504) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 116011094540324) (lf 680011) (lf 680011)) (node (lf 17114816747) (lf 96764808331312) (lf 17114816747) (lf 17114816747))) (node (node (lf 253979) (lf 1245208) (lf 253979) (lf 253979)) (node (lf 12027736546106405347334) (lf 123159127523406) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047258181) (lf 666609718449569804) (lf 7047258181) (lf 7047258181)) (lf 3522845)) (node (node (lf 57727112241189) (lf 9150539907251877609496) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 936852086116188174) (lf 15906726091) (lf 15906726091)) (lf 3539285))))) (node (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 9371954879332323426328) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 7822284278442500816950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 129751902421006) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 9150269686876188377104) (lf 9597722763) (lf 9597722763)) (node (lf 131954281685136) (lf 8855301933377975222302) (lf 131954281685136) (lf 131954281685136)) (node (lf 679955) (lf 9150485886046581620800) (lf 679955) (lf 679955)) (node (lf 1085498367919587504) (lf 846774597486788644) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114908697043081) (lf 138548129792016) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279119897) (lf 7527172394363048755240) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007643) (lf 14966816824) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756252) (lf 1062952877964492848) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86871821664394) (lf 123155503644696) (lf 86871821664394) (lf 86871821664394)) (node (lf 13893165191) (lf 123159530176596) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 846766899294666764) (lf 7852564549) (lf 7852564549)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 9297915704756752678942) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523156041) (lf 9298167919530025418806) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416036) (lf 846773496901402644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5167521805) (lf 6715371526736136437776) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412517) (lf 9150539910550412492830) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 9371954901322555981888) (lf 729111) (lf 729111)) (node (lf 66528305913909) (lf 129753378816036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1677893637) (lf 7600977371862391160848) (lf 1677893637) (lf 1677893637)) (node (lf 69823216672799) (lf 109963242962996) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 846754804398145544) (lf 794717) (lf 794717)) (node (lf 14093884494345342271550) (lf 103366039339058) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12819095695) (lf 100065759117336) (lf 12819095695) (lf 12819095695)) (node (lf 114912455614601) (lf 9150404814656219037748) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 846773496364531724) (lf 15638257863) (lf 15638257863)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 15704875146) (lf 7379508364282998194206) (lf 15704875146) (lf 15704875146)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 103364026073108) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124972175) (lf 113259361976336) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930803) (lf 131952670539816) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 9150666034429723279432) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783975) (lf 792727000690589738) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 9372080975723843518480) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 139650191573046) (lf 175926223028280) (lf 175926223028280)) (node (lf 778271) (lf 846773496096096264) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 129750157590584) (lf 3350935) (lf 3350935))) (node (node (lf 123158188458128) (lf 136349643374616) (lf 123158188458128) (lf 123158188458128)) (node (lf 1053955576194228362) (lf 8265006135112823734324) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 108807751488355205487591464) (lf 1044938477039058956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178821))) (node (node (node (lf 79791760605869320014209030) (lf 3408255) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670225) (lf 9150404802561591132190) (lf 3288670225) (lf 3288670225)) (node (lf 123709085556937) (lf 138552693194836) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 6494019616045590200356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 9297969740255699828752) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 105564391079976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272265) (lf 9150666041026793046100) (lf 15101272265) (lf 15101272265)) (node (lf 136905708339416) (lf 107763548586026) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759285257) (lf 6715371531134182948888) (lf 31337759285257) (lf 31337759285257)) (node (lf 117111478853765) (lf 138551351017536) (lf 117111478853765) (lf 117111478853765)) (node (lf 1594336947366314084) (lf 6493893502061884063756) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3375385) (lf 114361960628286) (lf 3375385) (lf 3375385))) (node (node (lf 127005875314855) (lf 9371846792941266337816) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323589) (lf 9150666023434607001652) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 1062926485658894348) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440975)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 9298275989428408090648) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967751) (lf 9298023804341949300790) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 846766899831537684) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403045515) (lf 6641539514444890226704) (lf 10403045515) (lf 10403045515)) (node (lf 1378164161628233746) (lf 7527172388865490616350) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 1085497268139327664) (lf 1062939679261130788) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456905) (lf 7600923328666862616592) (lf 11879456905) (lf 11879456905)) (node (lf 66524279021593) (lf 8855355982071061905448) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810635) (lf 114361826435152) (lf 1810635) (lf 1810635)) (node (lf 139105067180221) (lf 8707718983484380266544) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 156136825372684) (lf 139648178307096) (lf 156136825372684) (lf 156136825372684)) (node (lf 57729259986953) (lf 131956428636256) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 90169349013516) (lf 15638241477) (lf 15638241477)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 105563719991326) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 109964048269376) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399366860) (lf 96766955749396) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 79174300680324) (lf 7527028265980833103888) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 9150666011339979096094) (lf 64325255864341) (lf 64325255864341)) (node (lf 581655) (lf 9372062987713613070400) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 846773498109362214) (lf 2023543) (lf 2023543))) (node (node (lf 5704425477) (lf 9298077826646756917264) (lf 5704425477) (lf 5704425477)) (node (lf 140200686117047) (lf 131953475846196) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369933) (lf 6272559592575707807752) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443678942) (lf 129754318340146) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15100797081) (lf 7600878297068635340824) (lf 15100797081) (lf 15100797081)) (node (lf 8560262142083443769540) (lf 109963242962996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 8707655913298387664908) (lf 16577781927) (lf 16577781927)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 3288686605) (lf 8264952079822667284510) (lf 3288686605) (lf 3288686605)) (node (lf 101553901283135817486237712) (lf 123158993305676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341966) (lf 104463537258516) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 927828394321764490) (lf 136349106503696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638307680279) (lf 98967321215016) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901717) (lf 8855365009061525962828) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 103365501976618) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 6715326495137909162008) (lf 3691192343) (lf 3691192343)) (node (lf 12953575613) (lf 1687630) (lf 12953575613) (lf 12953575613)) (node (lf 1826975) (lf 103363220275208) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 1062957276816310340) (lf 3211529) (lf 3211529))) (node (node (lf 10773348927599102173188) (lf 7527136356769936703512) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 59928551710733) (lf 8265042163909842763828) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404841) (lf 12617613324) (lf 132506789404841) (lf 132506789404841)) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 3539327) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703057) (lf 109961766567966) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 138553498501216) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488242360368) (lf 8707628904894762926116) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605750792) (lf 7379517363785671557136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339772813337) (lf 123156577386536) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 9298276037806919712880) (lf 14564270233) (lf 14564270233)) (node (lf 8523849851) (lf 801737494453698608) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330573028832560988168) (lf 8264898033328603856920) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1026937276964864197) (lf 136352864600136) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 114362363281476) (lf 3490073) (lf 3490073))) (node (node (lf 126455112851590) (lf 9298077831044803428376) (lf 126455112851590) (lf 126455112851590)) (node (lf 130305886822541) (lf 105565330604086) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 6272559595874242691086) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 6641584558137745408030) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 9371846809433940754486) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 6494019607249497178132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 7379409277394614468624) (lf 13624500363) (lf 13624500363)) (node (lf 1089971177462849682) (lf 9371846796239801221150) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762974726248130400632852) (lf 9150512907644345892928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1126035163082014898) (lf 882808892064038948) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3422724115) (lf 9371810759746200797200) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550132) (lf 8855364989270316662824) (lf 138551351550132) (lf 138551351550132)) (node (lf 1728715) (lf 1827004) (lf 1728715) (lf 1728715)) (node (lf 139104999932092) (lf 114361021104176) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 10551960965571011592206) (lf 7379508360984463310872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874249) (lf 136355548954736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 765688906225369100) (lf 15369543845) (lf 15369543845)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 8560081976655523119240) (lf 116558836432926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750412305) (lf 123158187999296) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 8707664924895688933396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112159850864772) (lf 9297915697060171284496) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996995733) (lf 9372062969021915398174) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023641) (lf 8855355999663247949896) (lf 2023641) (lf 2023641)) (node (lf 8523800679) (lf 1044926379994841126) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136316053) (lf 9298086833846011674640) (lf 117110136316053) (lf 117110136316053)) (node (lf 139650863194294) (lf 1490998) (lf 139650863194294) (lf 139650863194294)) (node (lf 15101305037) (lf 90169080578056) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 12617416760) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12953264273) (lf 9371765728147973521432) (lf 12953264273) (lf 12953264273)) (node (lf 8560262142083443769480) (lf 131953475846196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500754985) (lf 8707664920497642422284) (lf 66527500754985) (lf 66527500754985)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315218445) (lf 9371756724247253647390) (lf 7315218445) (lf 7315218445)) (node (lf 132505178595533) (lf 139651667968076) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 129752305074196) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 98965710602256) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 9150395800859894513704) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 9150666036628746534988) (lf 6510288921) (lf 6510288921)) (node (lf 13872496543863466164280) (lf 882808892466692138) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671562903) (lf 7526983234382605828120) (lf 10671562903) (lf 10671562903)) (node (lf 1613893) (lf 2031736) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 12617580552) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 127555966238824) (lf 3162383) (lf 3162383))) (node (node (lf 125356406538405) (lf 9150449835259330035736) (lf 125356406538405) (lf 125356406538405)) (node (lf 59928551661581) (lf 9150503893848021368884) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 104463000387596) (lf 132506789388489) (lf 132506789388489)) (lf 3375437))) (node (node (node (lf 6198790635083801870468) (lf 6641512492847125954576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11216124835161333628944) (lf 123155906297886) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 132505178546321) (lf 139654083887216) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107185) (lf 792723698129174564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015053) (lf 9371765723749927010320) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023607) (lf 7379562412976084877352) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 116011094409236) (lf 761931) (lf 761931)) (node (lf 16980599027) (lf 855780690384846896) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563877013) (lf 9371702677753190219800) (lf 14563877013) (lf 14563877013)) (node (lf 1026937276964839556) (lf 131955086458956) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1876069) (lf 846758103201513484) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663461) (lf 9298086838244058185752) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 116560447045686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 7674638246268285353998) (lf 7449960491) (lf 7449960491)) (lf 3424597)))) (node (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824421) (lf 7379454321087469649950) (lf 97318121824421) (lf 97318121824421)) (node (lf 8781650092566125297806) (lf 7822347328837284118582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8707628896098669903892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 106507) (lf 9150296708473952649232) (lf 106507) (lf 106507)) (node (lf 31339638579237) (lf 8855364983772758523934) (lf 31339638579237) (lf 31339638579237)) (node (lf 972894631594852500) (lf 9298113881832055013440) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867109) (lf 103365099814948) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403111059) (lf 8855337954478412857360) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 9372080988917983051816) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 7674476113383164837896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 130853695766576) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 8855247886883911794712) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99135754527523827993837576) (lf 139654620758136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 765688910251900940) (lf 7449927719) (lf 7449927719)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 138549069316126) (lf 1400875) (lf 1400875)) (node (lf 44535388905489) (lf 139650862661696) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 81371645542420) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43432789811215) (lf 1179664) (lf 43432789811215) (lf 43432789811215)) (node (lf 103366241173652) (lf 109962437656616) (lf 103366241173652) (lf 103366241173652)) (node (lf 2023647) (lf 9150512912042392404040) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 792726996664057898) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087250813074) (lf 9298167898639304491024) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 139650796011678) (lf 116560447045686) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980353229) (lf 7010510420318724866056) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 12751192120) (lf 3260675) (lf 3260675))) (node (node (lf 105563720712336) (lf 113259898847256) (lf 105563720712336) (lf 105563720712336)) (node (lf 13893214411) (lf 7379562419573154644020) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 1062926485121597452) (lf 62129453998121) (lf 62129453998121)) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315169293) (lf 7527091324072197799966) (lf 7315169293) (lf 7315169293)) (node (lf 114912858284177) (lf 138552290541646) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856716849) (lf 747687701855387684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898505) (lf 7600869285471334072336) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505322663) (lf 7822239234749645635624) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 9298239990318203011150) (lf 15101272277) (lf 15101272277)) (node (lf 13872496542763149099064) (lf 103365502468138) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282224791) (lf 8855148807692109463576) (lf 12282224791) (lf 12282224791)) (node (lf 11953940565911115702276) (lf 113262583201856) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101272273) (lf 114358336749576) (lf 15101272273) (lf 15101272273)) (node (lf 3408145) (lf 15973449838) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 7600959361861928157208) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 9150539922645040398388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 8781587004781436207116) (lf 136905372803273) (lf 136905372803273)) (lf 3490125))) (node (node (node (lf 7379454317793767399556) (lf 7379382255796850196496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 132504104607889) (lf 139648580960286) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906966672) (lf 7527172407557188288576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 8707655926492527198244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940559) (lf 113259361976336) (lf 14026940559) (lf 14026940559)) (node (lf 35737953542169) (lf 8265006128515753967656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007699) (lf 14161313828) (lf 1007699) (lf 1007699)) (node (lf 1144052860663513322) (lf 11811618864) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 221203) (lf 105563317338136) (lf 221203) (lf 221203)) (node (lf 13893181639) (lf 131955220676686) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149)) (lf 3359007)) (node (node (lf 31339370061863) (lf 9298113859841822457880) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 139650191573046) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 1044938477173276686) (lf 15906726059) (lf 15906726059)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p29888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc40b90bf0331408e2449022a1df426c0a5881b03321e263e287888f63212c3d850ed8a4e135c84d816d21d7204c874c84b0ed5439e35f86bb0ae943967ce909ca0bb41740cc50e390b2215c38450e18dde425a86fc7b90f82219440c877f102e066427d8556a12f0c8c84b90a0a0b7416c43150b7a16e1dfa86ec4130c95436e37e86fb0ae94366014813b001e02d2856c48b0df61a5a3c3c787215a0d2286bc4890a76127286ac4890939434e1b08498a1a311641df83f4a19f163431350cd89121262865c819102d432629f90318bf219cc8184293823a0a4a863c18d218b1dd43b44fa182fa052c828819880ff3e840b6407d80fa001403f50c38a721c5a835c5d520d5403e2d1858d201d4306318866ea17f129c2ab50bd9e523a8414f8f38a17716d437450b9825641ce24290728c7718ec31f8574a0ef151483b50b790ca203a83bc557101e21943bf886320ed424e2a29092a0f314cc83c50b590321dec0c6507d89a2121483e50b39f1642c61a390af902e42b640c87c0a15713b42ef86e8a1531bbc7c5909d214f203c852c86510c5428e2ef868ea143151435c83230e45427e4078f8aa13b151435c83270e4541e61929078a137135c2ab50998e46425e4318865212b1ee41a350938a4a415483f8857094a21644088556a1230dfc1db508f9f661c1a846c85910ad422e42d87f7092d42264088f8aa10f1fec40c885f0e0d42163fa908390b21f423fbc84b0fed420629684850996125c7de8f8aa0ff151437790550e46215c42c8866a0fb125c0b6907b8fea21643b450798a8a1bbc82a885710b21e044339077833212c439150758fea21643c05073892e41c63fb884b0eee0632837c5a30e5d41b638385571f673ecc42b506b8d7a15342e585750dfa18ec39750698a0e1c1a833c8190f0d41967da818c8eeb21643ba50638db2418640b8819109d417e1908f9120bb0d1c3bf905b90ca1ee282cc15920af1b2417250558dde1c1a829c17d1f2241460c6904f8efe41364328772a0971af4824c4e30dc9411e29d83610935411618684dd02dd410e045864e8f27018c3c988510e9941062d885af098d40fe3028648a07b1b2439846eb8b621baa81dc04503dd40e601480b4a06f213c81ac8190edd40ce2c685e8a0631634314502f81ee02ba816c5ff0493022c12440b78b5a192204ac0950a3d02ce0598007016d40ae27684c69fcb16b43028fe503e540a62ff8244a04f16a41138ff49f9b12d425b8fcca04b168c32450238a6a1272810c6c1203f13b42f286e6a03b14f438b47cb901a1f2a3c5c8250f15406e05a901987ca0fc428f5017823a4056014813aa027022c121501187060042807c6730bd51bae02781f08dc71b8c25b86ea90572114415500d8bf2189a805c04903e5402629f8716a00f15cc32447398e72000a39dc73b000540162ca8626a0071c443878f7e9fe33fc413b500187de0dda7ffc58709220d7a7fec02f057607723d3c4e109391dc642887a68e971d2c3b8471d8a360fe238ac7150a221c727fdc04f098d3fe62d185ea9fef00ac0ea4ff5809207ba412c8510f251e5e019859703b51cf639e87968e8f159c3a388249fe7012c20c85ab071117ee2fd85fd0a3d3fc63c988510f413fbe0b082e88f57087c3d581d91fcf15a42b58fe68f57001400381ef0ade091a3a0c7410f553fb6019859706e53fae019859706e91e76428879c9fd317fc31447a990a61ea27f3c1ef1fcb002c12343fd89720ba21fbc3fd0a1e0fda3c7c0330b2e0762304c8450f1d025e304809704913f8e00481dc90431cf441085669fc30a4c14a80090c5f15b40ee462b8c5615ac3174fdf807a07827edc75d199f21943bf4cbd8b46179a659c58f0bcd24e62c9871281a312cc3c1884b1001033e067800b01a124ce49c8ccf1fb610f42138932927324e47ed891f0856246a49cc939196e10b465e4939888a10e465948e591ca24e43548942999f112c21f8433199d3f7647289a100b62f4a7edc927125610c448c4fd980763f5e2ce81e09fab08ec11985910bcd3f4e6a986d31ac93f462ba86410c513f3e048824b8bfe092a328c5ad0bf219427e6c5490abe1cbc28d841a8be320fc3ea45ef8be215a42f74fcb8a92122426f84c69f93152422a83bf08393eae2a58faa9f8f022c05743ab87560e942634fc58c0a192a7e1c69305b60a6a7ccc607048d0ee67cc81a9030a00421d9c3b9096a0eca7e0c6030c02147a7dfc4ef02f13ef640885c990b21fd22e3c5c90ac6171a7ddc18b1f731fdc42587769f6f149c0c585551f6b1dd47d9c85910213ec61de83da8fd71afc35d86f90ae91d263a487ea9f5f139c2a4845b1f52143c2b044ab896212ac3914fad8a960dfc1df845308393eae1bf84209f530dfc2a4845b08393e9e2a484670a6e15827d2c3bf07e53e8e34a82989a7334e46a282071a91193e302824a8c9b193c2b7864c9f431dfc43287669f3f1c8c7cec787103221b23f7c095049111461c9835d08a21f2442987ee9f37166c2fb86389f33056c0c181a89f2f0c041a3461b8c363e5631185749f2709d422280a501d93e462a3817d1f193e3e26e82fb0db13e361908f889f17150426585210aad3e260aa81989f0f148c22183da9f0b150422684d70ab53e0e291854108863e0626b85529eff0224046851e9efb15ac7bdc02f03b9) (ReplayFast.packedGroup 6 0x67e2a3819e832f151c0cb419d8a8e0672392c5450e491c862a287208e531514394440b8a86102a204c5430811100e2a18402880f150c20347ad8f8a1eb2284c8190a111d1640c87448ef720643bd4751908a1d42401c85310051cee429873a8f93214c3e4478d90a61e323eec83f0fb91e7e41f879e8ec320fc3b0476590961d92400c84b10911f3e42c87ce8233216408c47d990b21f623dbc86510010df63db837c90171edc41a48098f6e20ba3f8c7b70fe11f363db87cc8eb320343ac4753901a1d4a2b3c8510acd1ce64288738900f2144418475790a21d5a2b3c81d0acd201641185669007207c2b3450990161422400c8070a111f3e4048508896720142594765900212ca3a2c80309650df63e7837c82331d9408c40038e8a000a39fc73f0005154e2a08552a29f05540ccc547033115562a08554a1a7138429d90d28e4f15143934f8f8d663e3a7c6c5471f1941be29e914e9fff1534837401d803a3ffa34bc48b0d2d15862a4856089431224250449b8912126a24fc489093d10762a5841c883f152c20f441b8a96106a210c54b0841108e2a584228e6f153439b472f8a9a1cba399c54d0e651cc62a687308e6b153439a514d8dea45328e6c32f225d42b636190ac9f4f139c7d350ff8dca1b8c8a986bb21fd472e37d906b0dc506a62a781a887030e0426351c9832e141420251c786fe117c1db50eb829e3e0626b854102de43ac7c051c5877e0fe28e1c02100ed47062b885e8a29f12248a7506f8d8e41ba8dfc6f520790e7e2e0839ea377185c88f51a7855e0ac4745515182be0b923eac6a90fa9448e2a082f922a142ee36090baa2031aa48dd50bf82fa439284dc85f0fbf20643ef47d5890a14cc3ea508b8ff6217a842c5492201420e1bd8fb10736420c3ec481782b205e23eac7070262422a3b7d08507311dae2a0909b102e204c40c884b109e1dac8d344998a8242fa1cfc48900be1374187876f096212b40b7876d107e1f541cf835709311b6e26e86a12256448c36d512b89ba14cc89551a789ba0c3c02f85c1234d46f60478186a37714cc8c045578a82155a8dcd0c702d11dbe24484dd061e17048dc86dd095e2134427883f10321f543b7839f02d20d5c090849aa3731374187805f0b8205bc81b86dca36f1ac437785330d460b8c38351b5908e1b528d9c547029606628d8c4470cdd416e09090d4868b416c1a251af8f720d228d6c6f90dee15d23e9c84b0fa545ce8b986e2a35743ac0b451a58c3a46928d4c76b10961ef41a3477d8f8a1df28d3d18b02dd469630b8574a34714e488e486390ca15144318722a343418436e519f8eee43a40b4519d8c421c5283bd077094e12947cf519b8d661b7224ec4e5093940f62a78333207902b60568010892b121424a5199814a063a8cbd16306994656094852d0d4e41f28c9c5490ac2464623c81bea31f04ac83e518d80ba03c28c5c4b10db946263ba87baa30f0dec1d050f389c643ca864d0c90e2941ce2969072a30b13c437251838dd2169c2635181826241ca8bfc6bd0dc945f6098818ca2f70af48b682be8e87000c4068742a2f3149c0be90ef8a8e43ba8bbc14b02d945d63c783b2a2e719cc38a517180b205ba8b7c12103193e262a383271f1145b601781d8a2d71dd43af51698be21db28acc53122b11fee40c87fa8ec71f143b147e390ca1f8a8b3c021015d05c68b3866e82d305c42538168a2cf429441b51658a0e13e40c6516382da458687487bca1e71224879515f894e129416a515d890a133c09886a70a5a125a869c48921a5411e2449046a2b71f0c1a650af8a82444c8578f96907b20fc41e5159814a064a8abc4b9098a1b928aac53f0c421c4a8a9c6bf0b961b828a8c14f21d9453e1b28498a29b153435e87308f4f122429e87a6a22b134488a449d891214f424e4d399d62087469c514b902e20648a4c7c10699451e22e8faaa28b04ac0c6505d8a8e417242bc48909390b8e36c82e310ad450e299812921fa43140b64f9f8a8a3e7a8a0c4dd0a66121409586a1092e44fe89186d8a133151484c513d8dde44ea895c485025644aa89dc6a320d944e62dd83a0a26f0efc28f506389aa3e2c3539062a14f150429286ef214d1c0e2958702a26b04c429686a720e50b8e42c884685c30b8426282e2a2671dec40c885e8e071bbc3588485099e1a8438151318d461c1a7cfcf9f033144be36491198a9a4462896c48522571a8424b51298a66137435090b8a24f104c0675125a0b60d223fac4e521ad1c0e24b87f50ff6216440c884710ce217c36a87210caa1c0a891c5c9108d41fe358907ea0db150426a852520d91ebe43287aea243211c36c47ff90ca1ffc259511f8d861b1c2ba509d8a0e427288ec54908e6139c2b047c38f8a1f0a88dc86b0fd320fc3f44f879f0e14140c751198dea1cc288bc05b02dd4456095816ca1cb151c19390e4a22713542938556a22318d433450a78e46429c2ab449d826e1272887c4d9221b16ec36e455389a6111c2a9510b8b5217aa884c6f70e2d11962328420a20f12b41d051058d821b92881c6ef2139440629b846d0ac143fe2ea90f90ae943f6094818ca1f7016c0b550f98c2e1be438950f78b22075a826c18d209a218a872c6ef21ca3e2287ac4d308921552879c53d093943c64328863214142fe293909a8eff1ee43e088651032)) (q (ReplayFast.packedGroup 6 0x9646cc533384a6369a996ce79265a39aa998c24d04b63b72997c2551e0d4cb61278d86a6572cdc994c327145927ee26a89fa80ff052c03f91b29f03016c7c0524f80b6493a993c4f90aad27ee26784dd13f54c962d385a5098d3396290849693fb27f426b8ce4a6471f641ef5321a5fa155298fc59503b94c760a7816ca6370d6424a5319a1164152473c6a711cd4c5e26e880121d21b74258816ca62b001c123507d8a5641f294dc35925354ace04592b2a62713ec27c8f9ea6231a9c35189fea61f2e9c3508ba8a61b11342ac52858a4e4a12985c32102aa20fc1a3530985de450a983c12910894c161939178a59b04a49664fa58c423e92981c775031d4c06863816aa5ff1b0485552fd90c6203a97dc5cb0dc53ef67de915ca5f30c3c97bc05902d105163ba9088827f0514004813ea5eb04ac422507d829e1aa483e51cb8d7a472c39852f38a5a3e2c408877525094bc62388114a5df001c03c52ed8da63792975c4e922094ba6095852d064e20d283ac19920ea125a973c4e922fd4b96094830710894b8e09482ef10894b86052809d06ba1f3400152df805602ba96ec58d0e294b6e2c686e28e8f16d4131867080ab1d1c02a8002a5b31bbc3ea52d78bfe4012832c12b0a5a419296ac12b0a5a05f4832d065093148b69168408a0fb0bbc83e52d38a1e1582831c30720c54b461898355259f4b1c38a52cd85de05b28b8c30f22e14b2e84e880ea593115c20f52c78cfe1b8a962c27b06a94b0e18f8354a58317fc31652bf8a42155295ec643083542de85b8f8aa5773e7439352b98b46436a81bc05b0b7640da95bc595256b00ac0ee52b38ad6091a955c5f90ae9191e364864725554ac637e864aa4cb02fc9328406a55f02fc0cb52ad902643a440787af029e05b40b7812100a60afc11d828b03be0b4a955c32f21b61cc2954c1d9000a07ba953c20d1dfd1e463e687909e2b3c542488e2ea54b191c3228574a547164c1b947ed8e5e1cc4318831f0fda10227c4c17d1f114a860be8198a53f0e24263529d826239223fcc4930ff20f8a94dc5291f621fe424947ed8fda1e240cd52998ee6333c3f19269a4d2065a94bcfb50aad4a568658556a527021c057529185e21b62947c37f08354a3630d928ba35a1c4a944c81123e31dd484691f0a50f140c1ef528582fa0632941c6430e5d46ee30e91baa5031884238868ea4ff00b41b8527d89e249ee2f086e8a4f31484265843b06b2210293bc5e10dc547e68fc8496a4eb0dd42c983f89f4b115c7d25273a16e1552938c6f50d7a1cba261c4b5098605e2937c5dd0ae949b6278817886ef165c1bb526b8fd22052934c4af0809499e31a8409080e12bc932c505032d498e1bf847ea4c317e4314525f808a08d292ec3572199496692c8768a4b713042115259814a488a92bc14f05f6445292ac5a30c9544fe89f8496a4a700b41b947458a8a053c35c874510da1c82928c40322361c82927c14b017e05ac926d0e910a5492e3a58860a4930dec05f88530fa60e82923c7d307354916295812d0d52125a921c15f0d92490619982e4a47f0d5c090849aa41f136c25083570746483c1cd523d895e05ba91dc51b07f548e60f386cb0b6548de05c81a8a46b0f7c919c7dd0ef1489e37786b1244d48c603c922f801a04ea916c7e90f0948ae183816d245312c436c52278c6a1c82912c3f3005a0dd2911c5310eea1f640c592218a0a0f6a90fc029015d487683d81688d2f1b141488696a437140c39052198a0e1c8a84ecccf214a42747c4486589be21928dbc4dd060e46da90bc6ef242b1ac43905037a40e40dc8cd5213801e04ea908c0910c9d214e3c187e710a5483e25786d302dd48363588722a3370bec8cd520b86fe1072904d153235a1c5a1e1c3c307e9481e0a782fb02dd48161bd840480230584008520389d215827ddc53302563eec8955201829605f40cb51ff8a4e155c0be880f199e065a8fed04f032d47ee03984ed0bca471a8fcc5c91022155a8fbc359092a0f643fcc7dd0ff1210624a85c9102215523b7c52906b21dbc24a4749880619a43a48840a2730dec89c51f58d6247ce3778722a3e3459438351ef89da17948f6d181076947ae42d8706a3d30efc20d512189a21a84295849720fa17242589120a3cf15547de8496a3cb16b40f951e3863e06a28f0c4a11fda0b0a8efc60b0e2943b6298812b222a0d6487648058e8620128eec6c90e610e3e1c787fea3b7163c1b951d98caa100a8c5d0e9100213748c591149fdf07947f751d3a3a60d5c25051d78066165c0ee51d5a0c2156a8e9c7d3100216ec1cc84ad0db9474637a872ea39f0ef420151c98eea208a8c0c4c10dcd444e86690d502720dca87ec03106e543d61df841ca1db41ec24a50eb8c6a100a86fc58f06dd42e60e981d106ed3f661bf83ae9fa30be48754fc38046009c24d4fb786d243327d0c121093d219629a85608023057400848598856183c1ec84030fc61f5a429c543239121462fc8fd0909713c48bf48498a5a4602422c54121d920fe2a090de906b151c7d048318a5a42e23bfc5410efd0ee62a783b8905f15047db48238a6643f240fc00f1f8511962a58464903b150487a48198a664152406c54122251f161048fd88337151c0cd455b8a82156a202c5430809125e24284968927121424945598a821562391c5450e45) (ReplayFast.packedGroup 6 0x8b49fe540d82b2131a83ac13102fa41d2a05c0a9031150260af82e8a0c70c349b54c2b8d62418a3b7c37b0a62136c1ac812b092a1dbc3f987e318553f6622e8fd8a80f14d424d526f8ba649ba418c4d1106150162d186010ae91c36137866c8e0b1c1427c870c8cdb1844336540389f2141c8775001805a164c80040d38a96153c002800701a54aa62d4821f0b224aa2a00c22d03b14ffe1218245000e4ffa9c1c02b27054ffe2b581d8a7fb16449fdc02b03b14fe607e80cea7ef16a40f653f58d220a3a9f9c591045e4fc601281d8a7cf08a49f353ef8ade18a29f6c75701854fae2d481f0a7d32a141ac8a80a7cf16a402281f0a7cb18d45c153e38b5a07b259cc325064e2ce29f0c12b12f93e6e2008f9aa7bf01140f553dd808a4f6e2d481ee958718d456153d99f3a1ca23c5c78b278d4f5e192832314b14f5629384d325954f4e1938a6ca7a30cec17253cf80764f129e6c225008a16b40f741e38076078a9e5c65d2793166c2e253c7807a4f129e0ca1b27822bd29e2c59f03c14f0e2a5854d0ce619327ebc03d1fad4f061938ad8a77f05f4293818aa57f132c95f52fd8dde4bf42ac53bd90121e6a9ddc5ad1fe94ee627886e8a76f0aac74f53b5841e08546a250dd8bf216b433a90dca767018c9d8c7cd0ea9331e26a84d3198d4dce01080f326e518962fc8624a75f138c9d6c53d21991906320838508354eae1b483f2875b13c409b90d7075a127a8f6c4ed23d91fe626687f8a4d7134c217855490d7134c2ad44a3886a18d42518721094a12b42aa926b0805128e435886d0fd2432c20184a30aa94ea68588556a74f369c73c825f1e0d0eb636081590dce05e4013c0270b1e0eb41b953a58bfe4e7e2ca8628a73b00ac05a538f820604441fa4f0589aa3c142ad4f95907a2052782d32310292b562c9871495a32b542dd8ad09db73c2c75082591b9d36d66da8f9506a93a6e76d8e9b049a3c128ddc8cd014a2dda88fc41d0c953e5688f856b1b6a446436386c309821bd4399938f1f2a46ec38b850f273a4e7c059539d9b6a4e3c2ca939d1e8f3d1c75053a385864e8608e829aa73b1bd49ce539fa73e192a88fcdb522321bd4399911f0bf21c52765d3a11d96366412a8d869d97095c76553a19b923a741298edca73f03dc086841ca72b001c007813ca71f36d438a53898ce640ca047c1a1011e032a9c2c17500ed4e0e2ca81d8a3cf132c8f353818ec6206a981c0a501e147de22a85609e8f373c1298ee09e4702a405188fc85671a9c1594ed391ae099c5674ecb84be39aa749c53f23ed3a1698187809c33028c4824db5a7124e541a98313223212f426284b70dea1ccc2a68db5036e3b2c7498eff1c324e2c6cb824d04a236147428dbe9c33093c12c825d1c323a1474a4ecb816614fc7bf80af004200a40bc4e9385e22c8a6dac313239a4e0c9c291cd06264d9c88c86f50e6636d45914e19a7163b426dace191b6a09341288ecb1d1e17e49c08e93027e0aa47064ecba71e04fc7428e3d05523d1a742c5f90b2a447a70cd38b1d9638649c793811cd217e412d8ed09c3304fc70c82a91da536d61268251049e3a1479192b71b694e769c58732a70b4e541a991cd062644649c293670dea1ccc7778ef7059e4e749c58ebea73b2c8c4be84dd025205b47128769027e1dd49c7818904a639da9cdcf7f243d24e629e893921994e663b493978eea06229cad1cd166d3a967da818e8f5b04ac71742b3a2ba04c43fe87ad056539c67388ea504a23a029c9ce831b1e09747535391812e18143f7c7ef0a3d4e3e29e84b726de07742b59380a71b0c4c591538b8c0a09129c0c53d0dea4e0438951a189aa16f48d08556a71345345ab53879efe4d740575383a7064e1617d82f112f14e0e4bd830716414e0625b90cd0b26447a0ebc59503ad4dfe0148142a6fb14c40548190a01716b48054193814624020c4c18909f6064a9bdc4d50aad4de629e861d0e254dde39987350d8e436a9bac02d26e7021c0584f8790221f643ba85271f0d4dc601784a0a6df00bc019849aa627055435984d5064e4c4c965d2cb0aad4db623486210d1d416e874905aa3ab135422391d522194c8e41e866ca2d34c8c40844058f0a1fa43c1854708090e8e8b483a2880b02fc1bd876509fa10129b5c4dd02d940de26e9036a0b7137482d53698a06100a82dd05b02d94d8e866936321a94d9e14a86950d261cc29b2d0d5219a04749b1c03102754aee19392bb1f114d86052843f01d5411e2709046a6bf13841db535d805200b424d535b8b1a08da9acd11f0e693e062248f80a6af135c2ab50b7a16e453a7c7cf8f20c212629aac25b1cd94cce0399332a6a71ae485353518d5242028fcc52123f11e463c8835c9f2b17e47ca51df899614b422180a50aaa20bc40885050fb2477c1ef52e181424b829a7c75310594d360a79306a697104c23f5349829e211289ac4cf22694d1e28d8732a3ef1bd438b51d980b605a2875c43d077a0dec8754c2b887a0ef48ec91f6974f30ac3548ba6a68b0cc43985343896e1cc236dc6b30db5463e296814f231d4d060be91b2a67f137402d9206a67b0dec068507d825a41f299dc5730c511fe629483590ff1493e1bd924ea10f421c24b53399bda3c8412c8ea8a66f090c99653358c2a1c22999c5e308ee0eca996d32d266a4ccc7605335849a))) (q (q (ReplayFast.packedGroup 6 0x1dfc1a4552b888e156aa94c80f10d5202e405879aa36316ec8d85527a52a1f02a45d48b1379549627781350069548e8b790d4aa431eec3ba9164aa3f3e4459b551d86422cdaa24c3252891546e0be812900fd546610093ceaa2f05f40cd5515860225e20f2d0d3137901a60f28068a3c314f48f055138dea4552a88d0e51805543e2c990ccaa1b00a409e550b8b26189a919d50929f648cc94355098a665422a49c4c1096e178ca4955098c2a53eca83d1330e1154162b78626aa07540c223842f18b5540e6208435188d4cce42790cb29c93c06305941704ae097475f407380e6178c999827d1e0143be29290eeaa030d248c4818ea9ff005c0e754fd82fa41ca633cc4b18ce315249dc93b12460d644975275a4ea0fd2421c4f7031d159e2b38842a9f714c4054818ea9f32e0c05f88d0a9ef11c41fb54f582424c5aa79c7c3069153c609b9022a9df0994135826d116553b61358348a9d7028c0c7536f84da0d321ecd35d01610d9ea1983d8806b0d9c7e1935d26de00d23c3c78703313f367e6864308c2143c288841b09821cbaa74c60f0a660294222818f287f1de43be87dd10c250faa73c3bd24660f6a27dc80f09f63e7aa72c4d529b144b6295912ca9c703741a64b07960e32dc2e08b0e960f16f42dd8b06a9c309d405f9426a9bf0c344bc54dd81ba22eaa6dc3692839491e923881289f713ec2ab54d98a4a155a7e0c51f1f820f1aa6bd4d70872112c4ef54d790fe10c444149e193c227cc2198884a88b1a8c18083470f7a2004914944509f64172914c4a7245133a692e827519d153561869176a9a714bc384850307b1534641e885ca53302fc1de9299031d533e13a88bca99b46241a6525d8b761364400925d095a443aa65c2730699532641e8778a46b029491a9198a98f0c9459a499185ee0c041868990a98b09c41a554c391b20bc44764b7d971e190c5be54c18c161a2a1c0c6cb070152fe2c9836ea97b1bd4a5dc3350e6152e60ac80751f7d4cd62979334a96f1364294835909261b4c1cc54b5817e2612a59c46110c952c6273845b0ac152be13a834ca95b014ca5543e1a8660f82674c7bd06992f766748bdd17d152ae273837f08b60ec2a54c5930b1a0ebaa53c5b500a650ea92ec7d324ba0e62633c35918cd52962da943aa9471114053861307bd3f3632184611f9a1582a50c6c90e5d527e1268ea0a93b16342f3549b877a019aa4cc325064230a23c9c7c500761e4a3d4c6a10e0d0a3e3ca87a9051d525e1908b40a92b0c94377872310da419c9a0520d999e4294906549380e60edaa48c05f02dd33a65ee86a719d1523e99285e6a27f133c89f548da14a1c9a1bbc03306ed522e1ac89c0a9132b541b74ba9860e0bec5d454878c2619c2145c12105155216039823aa90700bc98f53a3a7460af2a40c087019551fe08e8298a8fb3bec74782591b7d51ee7f6941ca8f307ac0f6804d2081408e26f9022a8ef184c99dc26f014e36ba1f1c56d26750f761ee84f707c551d625b84b905cd51ce32985bd15a1476e1d491daa25b133c896547185f63d22a37c4b709720b92a36c90928d70c9c47554698b7626ea8eec32f23b9519e17082e902ba0a62022c235008a08f2a32c14b255d0b6e16d82d9098d518e3648734a8c3164c25047b18d46498a145c2fb0d661ec4168828b057d517e37a8718a20721548529102a4bf497c11e545d97e2016c475545b83963a82a2cd3111345515e197835487fb12dc1fe525fa4be01e2a2ac0bf18c1514e2148c94a4c713542ab8813100243a491543b5876a498c1d947ed817e1fb2948c6b32521514620f842306fe120aa27c05b241d2f7635086a317b9478686a84e123c1011602281f2a89b074c161544b8b7616f4456544986422ffaa23d3d714fd51161a3905d0f76141c8469130a887001400380caa877139c22d9090a12b0c9484a8ccf214a50eaa20c26b069950fe384928789f24a1a84ac30d212950f63078704a8770c94906d20d0a0e46caa1cc4dd061a1b72a1bc5cf0bb2436a85cd0b90d461a845e250b9979a1a9c64f4f1b848e15ac0ee4f01a17208f2738ce711e02096c1268ee89e033c6c12a8ec69c4f15ac2b785ec8dbf3c0478484911c4d0e0e7a58e4109223d02034c38300a1019e24285290f9d0006033800100d11b5e36b84a50dbd50d619088eaa417117c905531b8a524c6aa19c35728394f4e29392caa33314c48cc52cd829e4b328b8c4dd22e14436269910ca76f0c8c9e9538580464e129dac2132769479e29091e6a65f0abc9db5207849a4cba4fec9fb13f9466e26e919a890f13749034119890e046283cc17d20f150c61898714a85f1bbc85053898b464e228fbc53723ed4e76045939ca80f0244121524589a24912381c5450e05210626585211081480e26f9406a0df14e49014ff389c241ba208cfcb10ca10447f985ab08e6192aa16c2f720bd50ae31a93690e494bce09892f2a8531bbc1929076a84f1e1c0cd54258aa6111c40a883d0ce1508e36386c321b618ec3995421885e0dec2014859877a14bc42c541fa202141c3ea50878d52421aa0ec4df0a6a43329dcc6bd2771422e8458704a83708ac0ec541989620662424c4cd109141d62969074a81b1b24a0651698a4610a41de9169257d505e6d28dbf04a2365aa0ac5211d4a4afaa09c4f122095046116917aa81f) (ReplayFast.packedGroup 6 0x5f437790990962417227ac14f259a04a43b387690ffe1dd428084f503194cc63be84b2a40f181c9c5872ea05717ac2f486c1205539e673c9331240e3b0273cce791d3a094473555ef81463a12af6c2f91e7157ae79c8ea103f23aeaaf4c0b30a7e3dfaaf3c00905353e7e0aa817d1f3d469e7b086d31eb1398610882051cc13cde1f680b29c7338e48d38f36a7f3187438a463d8c7a4a3a8e7c2ed20bd45f6296917c8e43069c9fc44ad8fc642948e784ad0e41579636082e4abc7135c853555b8a66556aaf0c6151b91577e2748539062650c496d85a4a52b0bb41a346ad894a4a522b3c2ff0ace1ab2aeec6ef2ba9557e22a955eabb71ae41919536abb3013c0f755d785fa532a41fc7b9107e1dfc85284a52431169638b86e30dca16948d6416d829e0bec0b655d585ea425aae9c6b1061a4262ae8cf5d2b9f3a84ae6c2551dc146be1929327235d572e30f8574a48f134c1bd9246ab931af439a55c7a8c2128486a83ef09c2494aae2c5a91fe93c9e2e887369d3f163c1ba4e8787a20e4c1ae4e3387de3fa2375c10d016507c637581f1009a131a3c5c78b039d01ee005800700f50a961528e0f1d3e0aa474342a5854a38cc1538e46854b0ac41528f2680ef002c00380768aff15fc0e75373a6ea4dcc1d855c38a3a06a2a92c32510694c7617a931ca57b11d42738560a22f136c88b50eb866236d23f2c60f0a661bbc87590e30fc9487690e931aa0231f8c667817d257911ae2989023283a04841ab94e703110f0e03884ef0a760d84823846b2a4a0ec4099901101560f0a1dac3b5090557066ab83951ea156fe006800f019956f680585ad019e1934325903d0ad6436a7bbc65d0cc63ddaaddc11b030d3356298853319a947f60be91fd277d56e62838708ab6f13548ff54738886029c2919061a70203b236ac4d50b76154c83086d483b700942c881da97a31234244814295a351cc56885c117a156d678c86d31e4156ce01c801301ae018aad8c5790b3a0e5c33085c4ab5f15f43e295ad86ba1f243ca53a7a2ba04c43fe877d0311361e00380cc895f4e9c6c343a1894e12bc1d0416589b612bc0b283a090af139442b55ab8626467201ac4e1006956a63be886120a9569e430870690c71bbc192817d0f0e0d242588862ab4b1f8c852819cab47048481143878836107c1c380ca9e370ad4ace8299001e3c6aad0ce771d1a080c72f53a7ab424e9c12c8dc8ab43097c12d8da69b0f3a746c393a6ab3f410494f52978dea430a16ac6b905a9181e3038244a43704a441a511b8fc6333c94b45238a46110c2ac440b8a7a1bd438944099cb63d2c1558ea8880f046c09d40ef889203ba0cec409080e12b490d419b833a066c25784b10a0a141c205911b0e5156760048007048e15cc14c5561872a0d72641c0d52ac2320c2258ca0a24b0c8c892942eab370c840aa959982fa1e1aacbc14b25c956562938556ab2704840b3920eab23058417245db825620d2255c325095517462ed85d121b512ae8528ccf095549963f18ccf24c9563e29285589f6f138c7db558da892511a672c4cb19c9524e23b9492a637133498d505b85f6416a9c3c489270d48ae26e922aa8531494a14440588661012984c14f261143b626890eca107109c8414451803211423b7c42b0edd542ea8583f4ab1756040cb525ba4b61cd2ac4c68d07ce1a1aac3c4e322095616292955ca30312d48c055838d523192ac0c0bf170155fe0aa8f9ea9e753cc40d44ab8336067428384aa90d71124435557d825a479aabdc5df0dc555e630f868e90c7218c3dc5327999e429439287270a0e506241fc3250f721f0441f90a521964c9c25555778dde0bb484b4d8784ba361a843c5250996421aabac5ff0c4d55ce37787089bef35ac0718df6961322d402d8b08aae30bcc1a546ab8ace1aaaa15c727095a50aa985c4d705ea4c2a8f7c05323dd55be1c2841c9817302c17c8b00aad70164ab54f9f8d723e7aab6c4e321ad3f4602f8fd0aad70be40b754038baa1b8a906c33526f113eea01814b09aa1ac490684fa8b9b175c2e6554f89aa553a2e6c5cd0ae955a630a83deaacf09d45aa5565a9722d2aab1c78f0b2e52e41ba548da91a203aab0d5611216113464243c1878216ac32553d182b24f42ab0c449088e2442aafc3bf083d55767d98708aab7184438455598c223d7222bc3bf08ae0fe2964c3bf259144de2a59136a9eb10dc05f92698fc6333c283850324d10dae1b5849aa89f1124a27906c85170a2c4095267817e499a8e9c4d50b7654ac223881329ea474aaabcfad0bcd55563e48828a4cb02fc932548784de521aaa9c30f2341499693284af08115546308826f0ce1114e1df8453251d03be02d80eeaa9f0c1c8bb554d886e148c2aa880f199e1f8c95e554b8d920cbc39a52bd877a4a5e05f9268a4d70efc22b92bc88cb0e142325247885e491c9354fbd8a4e4a5c9df4f9d9f7a3e2a0cfcf9d033d55262da8668aa8f0abc0c655458256125aaa1c09b031146560a59194aa8304ac9425195860e46529bcc6f526f2508aa9fc43d21d618d41de837b0fce494427f8764aa7b435425084e11fd9508ea118730aa770dac25052638a4204b43539262aa7315b414c5537a1325486a908346aa6b00bc0a15533864a2e6a7ffcfff293a1c4aa98c30d12f554be1368348aa53333c2239528aa5b)) (q (ReplayFast.packedGroup 6 0x3d12b3acee11e1609447ae56738aa2070a8dac707211a46d2b38c333207a057cae14ea581463a92a5dc05d1abd49ce93992a089ff18d427f45098d7a52ea254c4a90a1159be29c84e9232559b62749084a9970c24a65566b82fa59a68639176accf0c8c9a9560389aa580a84fc4e5213d076e11781daaccb133488045158a3214542635663a0c2155291bc18f01d605ec91b5661a6ba4a4ab2fc4dd060e450a97ec305060e25da944c5370ac149260a59248a3bf042c05951a18152028c4984d978a72158242cc02f05760752393c4e90dc113fe1bd835910b1108e29391a109622112145c49902524a220cec32d06620c7c0d8828b036a06b41a781a716a6365c59b8b5b12fa1ae445f854109ae053c5aa8b59089a3e14293880f264242940ce84ff0dda1c9c5a787ff0e2e18c41bc850f0845365e29288bf166e2d6c5aa844d0d724bf2145c1b50515361e0028d8695ab36946c2824d1b2d2afe56a896500b62afa56ac05900ba2602145cb53069e06b40d8832d06620c7c45f8b3716b625f435c95e316b20a2c5ab964516a204ac56a428b8516597256acad516a2477c8ce8b4cacbb126440990e92c7a2c8a56ac4e315a954b618f935280db01b40ec428b829e0bec24c828b10893ace1058eb2a5c7053c9715369a14a1dd48b290a0a42b0a1c6d94fff8dea3ffa427c129268d21361bd84310c6a4da490a45f180b616ec225910f109a213c2f890352a59596e0fc8ef8acb31ac418095368d575514b0485870d55595e360927aacab001c0ee438f829e1acc8cd838f090d591eb238522aca702942918fb50311427e09b849e8f0b1e1484f56518062476aa15c1372ad9066e21c819a833b42943f18635087250aa0cdc3250c6a067405f819aa2430c34890470382561c0a916c37b0c6a02fc91692aeac9f10143b28501255d43ee26d90faac9b0ccca31524d817e10cc1bd814b249a445aacfc4b70e5d492626d805b24913e3629691449d0b14c4052817d1d0a3e327fdcffb2b3d463e17a918eac9705f4418564990ca408ca0e858f0062476c1d4846d0bd506660be9285209e0662b23cfb5233159060be962b9f1259043c054c18d764612114c22927b93e9629f8fa4a8231c2c31894c0a80343140b544bf8a7a12249d790f30dc641242c78031097e1afc35d84070aea46b4b155231a7420a6c161800928014026a0882bc87c71bdc80483e28047008c91856458a7a138c87f550580325412a42c2792909590e03781c4aaf3175cabc45d18d7a13b42e886e8841f3adc1078eac9a7b398469e52b98d7a572495c8730ac831dd48cc563f86b2420ab1ec4d7259955ae26b9209829e55aa56ad3af0a7a2b54904521b8a66486ab1dc1ed27c61b1c8e8528f88ba4a3ab1cc17d220158de0eb8714ac6b11b443245db8a5a176ab19c5312531450e0be814b228552a6a54868ea3234644432563189b21012b17c47310c958b61bd84f4ac5717ec38956298b1a19cc31356278bf219dc3144387870e033a2e1c3e923b5050e2ce82070b85019601582bb028500560b3801500c9589608683e901650fae2ce83eaa77b20943e243eb8b8a4ef47ef4143816602bc1f5800f028604ecb11c4e521995886250853b01655606ac08a3cac3f01e49fac00b015d170e01e85c2a217089c8854117822e4fd2817c087205d506e012941aac3b0f4c0728918ac3702a40518880ac33028c054892cac2f0abc0b389788ae715cc3164843817e05f4051826b01da1d743af911b0eea210ab0ac0a31b815336a668188ac27016c186844b0b760d2cb08c7bd0fa643a4a96c3a1222d44860959120a60f0bfc983532782fa149ca96505b8f1e127a3f4c14f20b51e161929326833b1e2443787850fd202fc31a819cac1f139c22d92d3251d015e02480cc80ab015c02a537180664dc2391c17d0f0e0d2425887b90f7642943ba91650e45583637b8696ac17149c051826b2b0558260958494ac0f0c948bc548da91a1262b02c039029a05aab01c6a123f1426e84d870887c31de43be87dd10c21c2428183e0a66b53ec28393348f6314cc09487b0ac030484ab655458a5a55128f5c7f70a0e47aa9a3c34d24b745840b4519fa33e06223e3d34724b500d609c8034813b027439c87c706bd57fe296812b031557f62f283b6a03f1af480f55fb88664812907d20f024205a40b586d302c950a60be9428abf344cc40c528b89d614e42b093af21e604d48c286e30d7e476c2c783e7251557de0be8325031e1dcc66790a5254212c48f9529b89b21a8494d518d84ce46328a5c80d0616452aac1d0610ab14a660be80a5085a4a62301c06f02f10f1e30183c6aac305f496191b2876f13b41db551d88261932a82c57d2ac1170e0f093bd0b8553fe184812b00be48728d5d1ab0aad1fbe04b85ff0fdd1be6189853d20462194a0e87150e2e04e42c983e70df20dcc88e8628a9df42c424c47478c161d1a673d58318f12a9e5538ce6a81b53bca068b0104de22aaa06c26704d2244285ccaa714a5339e6738a548127024c0664aa7a1722ad43548aa6a1731a8c3538aa89ccf54745164ce78d422932656c54d2819327612b8e6691cf15a4a8248e591ca239c46443a7a17232b464e86a91795011e1d38047071116262c494fe97bb2f746778be70d52339aafac3ed0c55239e35088e6abe70c6479c55f1864a) (ReplayFast.packedGroup 6 0x2fc87d8c5d1f523122077c5330dea147428d86ed0a224ac48a889c70252126414588111026206c6738775211a1f4c8748763250a0624384963d14f6026c305860f17f60cc40af8c53036206a486983f9120a02e4624842521f603bc02d866307414ac637a86ed0a2206b49589332a77329ec9798c64a66714cc37687070e121a8c673860f14f61394629817d2b42434c408855318914ac642f877b227629ec979928518ca0484b0e5291a0d64ee2937c4d50d464ccc9484b899712394291cc6631dfd454635186ed20d944c6aa586431f470cbc364851d0362057c8a881a92b7e3e8a82bc307025a1a9c71f4fe3aa1e1a1c662c58f21992f7626087349713174424048e593223ce207dc0fb16451a2645d8275165d03ee37a8341062e03ec344884b0df6239414a8f4d06662f72472c6f506820c5c344884b11ca2e225eed2e703852e267948f3905423922472c6bd209204fa344cb570dea0d0418b958488331a8c898885f10b640d4400922a81f71bec37e8b8901f6076e93786e281f70c7cad786c92562057c37d962901f60c7cad792b102be14740d48b8903b60d04288841921aa12d426f81c701fe03f4a1b88e524721a24a3090da91cb1bec288863b28c21a3a20cd5630dea0d0418b946681f74ac41a086f5062e558c18f95af03b603ec5ee81b30d92057c28e81a90dfa14642a6946320ae3e8c20895bf0832104c7b084c71eaa1a8c35488e509ce33125eec15f0a3a06a437e81c701fe03f406394631e163d5432586670b463d6207dd5af2562057c18f851d03522e240ed86c906821bf4a318bdd038e03f407d80c70c9615a40f385a305d608dc7f18fa297bb076cad7831f0dea0d0418b85112c122f74b2dc4df21a92f765ee8f60ac13518c0af851d03521b2437e8411027d4ac61a081db03864b9cab186f5062e4ac426f9466a5630d040ed81bf0386144418f95af28c64b9c36495630dea0c5c28c854d0ac2464c23192b10b56131c0ae936328cd4ac618f92b128c5519e7b086a319cd2e260ed86f506820c5c37d8b89032a59ccb048e4897131beca338b892cb659cea3f834103b6070cad786c9063e144409f84df027e0b940ae9362acb70d0437a83171c91519e0ed812912962e2618f851d2b5e057c0d486c90df655a4a3341dbab5e558c37a8341062e3d8437d831f0d92596c0ac8b8909e21b9c0bc81db1c712e2635486a30df60c7c364965b0a2258745c4565b82b258a6a3f82e4ac3b139486a5609825225f2ad7cb3705da1bd41a083171e71568629985110eea548aaced2bd037d56161808f38aad34eeca31535b8b2a4d6aa85d50b0c55558e37a8b58a44b11541df9225238955167fd82e8a8330c94a0c91f2a53b19649af46ad868e426435687c09b1704fc94e437186e2362c1b7553584ba3442a43c1d9000e092aa3dc2031fad505e2d681ef0016193a2e2d5550b894aae1638ba2891b122424695349e03168c7804f07872a521a780c48b0b1a4aaa77dc6771da317e43254ec1807203740314bd180522f42405c59f278e202c31c4e6f9e0e369c12b8ec09b3b3c04a0b824f1da136367808efa9b03360412c825d049e39ba6c0cd811b1a09346ce4d8184a2096c6c0532f9fda4332848d47b04713dc6277807521212396472844b17b932d665a84450882247265ac919089a32d22a5c3932c3910562a584bb082a147a723ce471ee20f4c6f44e4787a20f5c6f0472186a21c8407e81a72a8a07147e6833a9c7338e49978e0f055a391a065c00d001e032aaa2c3512a7f03f4143552b8a6e14e43125507802603940314ebf823a04f22add5850ab52b5656a8ebf1cee093c7344ebf84b2094c75f54d782565492434c26f10d1015e04380f90826015a41fc325107d521e00c95aea3f3132c8fc416d89ba05b29afc5332ae549ce0ca9672a49f136c927526789a2582291ac6c9240d3a1e2c18e8686bf162c1af47278d7a1c9a08bc2a9022d40062fc96288c7b1344aa243c5878a18f266ac2b52b3905862938cd480d305840344fb78a763eda790c5452a7d3c5621c92668c8f191caa54eb78066558a758c52f2ad13ab6222948693c3535c4f0406b89a654aa034c06b00d10d7e00f835e9cc7149c9394e5f8a62397c28285032a0e466272fc531014a0f7c91a87dd0a0e21743844e5d8eea568c0c44d5182fa53aa6a4d0cb2619351601092929a8304ac4d241078042022c08380ae9a7700b480083ef26be4a8a1b5c53b06d534e678a8f20843309746c2420f841e34ec69c8219042e350269dc20f1a763ab410d8eb6841f083c6a28201040635426a2c20f1a8a082477c420f83fe081c1028d4883fb083c0fe95a103fe081c73e420f9cba083c10582131d61397672f8e5d0432398a0fec1f703fa596a8e0c53f0635362e2b593149aeb586c6c54d739aea35f41518d729b1736ac6c5825b1bb9062e2b691c0825f01bc93640a18a5a0284097818aa29709948a5524f8866493ab46cd9709d606fa434c0a301d91f9e3f3886910995a2e359814f0ffd5a262488d7ea3f304ac8fc56878d421c12b42c0fb07610b8e35882e310314f6619386b927b23e22b41c31f25414e5e408812b272d4bd617a92f4ad0304ac98e51c9a39220428a2c527228959fe2de8f5888470c3c211567d8c62552ab3dc275069559e67d38b7aacef0c3479c4f458b76)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c1338269027e34cc4848c77091214f410c8cfb1cd11fbe26b814b025645143bb90e902d6085c8bb470f86a639b413381cb04d2382c4458a0d1c1a04c450084890a7a43cc5088cfb04321c3cae387ef15a938360e58e109c1704a470642199d1e086412e86311b0a042c3454d33827e12fc508c303060a2842007c00f001202ba0c5c353039639dc0c5873f9c160abc740418b86a6072c73b83131cda4a440ba8d33043a1cfc73a922b28fe1a548aa818aa523072c73b92fd0606284425f8a01027e4a3e0988e0aa47b02cc8d08d831b4a0ab46d85003861e3422777cec904a636ca771cf1d1dab097c6d94ec3a70e137c27281c09b1336246d44e91814636ca739cf0f04aa3b0a204cd8f1d06093c73942199cee3a3c20482189cd31c3c1a987ef15aa400c777923d203134261a98d091d2a3bfc685824d1dc63b54388c7110e1e1fba204ce771d223a3c1288e688563102415882ad055e3842734d0431cd10ac672082b11d293bc67788ef6a48302cc6e0523da73606c4add4e0d86063832771cf4904b63a52751d23d1d460934771523d84a24d5204ac09504853bc678882a31de143de11190f6a45f455caf2522ba826463274fc02d1d3d18be78d8cd50c5d4226910915d0b924224480522181464e9a909c26301d203746fb4d899ba6096c6c451f184c64e4c12d82591bd1047e006811f253d479e1a98f1ca3c7014c9815061ab3e51e27c2c44d20c23e128dcc2e10b5a46e281dd0412075401e2b89006a38f217c3bd8188a37307b40f786c92b213be607791dc9cfb1b2473e4e8d8d7a39f607787308e871acca1c47418a76138c866473f8e7e084410b8e7c8e7f3be41068e8c85a714cc43182d32bee1e04846825d26bd0b4e0be9418822f1acc7c782fb2336048c24380390e7e1d0c3a08799022e1f141694b1ba1ca2c6a284c0ef0a1113be27791c6833f106c20e86310172067c394519f968a45345a3518d852a1a4c8c243df888a183c1ef5183836222fa8b7c0a32319398e0aa8e62a2a3149ca7594ed2c1605ec8a85159a8262cda8a8c0b923c544c622192bf026220443ba9158a0c706cc45f503989d247da779c86516a13b1629990c720c539fe6c08e7f1d8a094c6d747df814a1dec3ef922123313aa62998445014a183c1ef9198853f0a7c1518ea89d7f04fc75f82bc9cdb0d3c6da4d9b9de6366c73682571b11366e12f82551b353bce6e98ea304a63b8a777cf7f207139d67778e751de60a7c7404e75855a0a8c73a4efd9b460a8c6d84eef9dfa39dc1538eeea20314cc8f850fda83a43f4811509b826245f4843cfb926350e6e26d87d321d248f41cd496f92e625bc8378974a06b15a49f74fa98a7e0fe23c9c0130f25280e85e8b228bd3164411685e893fb16547fe43df8a0a141c84d83de93f727f44fd84cb09a2280a7d1c51b0a224eaa6a4c4472b26474a61bc34f1e152e2671c947f21791fee37d86fd0c764d623b6c2fb1e711c2e002922e8e0f132c880450183ce0ba21d3c1310252274a1d0c0072425056e1d38f6081f7016c8cf40ef81f62d240ad80ef16a9056e1d092e702b62d4a145c4e305150f56354964a8743056cab18b230a660f540b1812907420c1cb2f850114ee06c41ea81630742597c2998129060e140453b83310a3624043838643251e1f1cb268735188a02e45fc84c100b605b4935876d189e1d849b0470787aa14cc094816307420c1cb2f850114ee3e8c5fc816d0ed21dd40c981888a03137428881b5037a44747e6889314de29cc02d854308660dec8dc81690a0214143b3968b0fc62964b3e840287ab14cc28883d513863ea40de911d1f9a05f443d89bb137e4a64b3289bd2c6a27021eac1bb16a5056eab18b2302b645445ab415b82b61bec35e84e320d61ba20adcb232ac6056c5a881290a66146c37685110d52491483e957d2c961ff43fb84250efa216c0c4870b0136182c1ea83f914e244c45f9415b8dda44ec299851b0a22056c35481310996125c8f391010ffa1fdc212817d0efa216c0c4870b0136182c1ea83f914e206b44de415b8df6319494889c081df2c8c07792e716a6056cab192f301de05f442586bd0a6617448248c43138247242a9415b82b62d4c97380ee85173314370415baac603bc35e853301f61bec37e86ed0a3215341458a6d02b6055c27881ab11f211342ac8811211a1c1c38486a90c1e30d46188fb7230615d20add5630d7a03ec3768511137204a424c9087102630d487484e326ca58f49b18bef02b64902145c7fb2ac61bb407781ad03620a2c35483312b921544329851d209604fc4e088c9025211345c48e510826208e8ab81a8851714cc383828b10be352443d47fb81de212cab180ef0dda25440949087209629d2077d5630a6603ec376851101de30ec5d686a30e0e217c42d877b206a1fec400915d186a208c536916f227630da8b7cbad18761444b2d8121035e48ac4dc4823975a30ec299965f02fa45bc4dc40ef9646558c29986ed0a2203bc41181ad037631b453b86a302fa1c1c42f877b0ff64574631916fa2de5872411c0ef0a661bb41d086a30e0e217c42d877b206a1fec400915d10463ea4094922a9f53270c673c1b512a1208e1d085330a22597c0be89c3138245bcb2d43a18a36271c6368129036a29ec0be814b10461dcc3bb8ccf21d2065c05c81bd120a) (ReplayFast.packedGroup 6 0x8fe17781291c8107261898193027e019416280751fc20724736834f177a08fc4e58c6905de0acc71d8e3118f60b3437190f71c25064e032831300ea475c73693af283a0a8427284e103262ef44e58c71189a0bbc094814f0a4e1c447c081b11211064e18980750542138427284c923ae50749d78065069e18bc16789c302524b343b38769199e1dd47c4818914ee06c40c942cf8a4e0b3c4e38c4905de053cb1e8f810ece241466781b11f1229ea167c5270d720b147f091d705e24dec7928f411e7e204c16782cd10024b9475c86dd137602341ca8fd28c5f0a8427084e523ae50749d78993175e2ed45dc9305029e149c39f8a451f0206c446b42a1a3ae4eb2130c53d094108fe098812914010236012822103a901969c68b37011a20bc189807500ca520c95b8cf901460a846b74065811a20bc06a8313069e01d41a9862f014601940908131047e03548eb89fc80cb028c06a862f05c207240c487790f3e098411f8ff700564b7c94980650442022c5fb8dee847f33e46ca8c63054608fa317c62f1a122bb4631823f055e387c70b825d1add08fe7638d9f04ba3ba2046c82f01460234417831300ea08fc95b82a19bda0abc6e0423f847e035403a835306260a845768c63055e36c41288de68543048406a831300ea475c1a98131054227f6b108b50854308fc63182a11b6e09446d1408d847e20bc06a807506a60c4c67f80a315aa27f40328c631dfa09446db82a31bcd01964fe91d700ca4b7c059808d23820fca56ac07506a60c4c62e82511a0238f471b82a315a9340695b8d7299ff0354189807506a634245768d7f049e38ba67dccfb049e095c7154cfb9ae209446bd4aeda56a003ca9c4ad59c5a35f412892b71ca9284603a8353069e0c4c67c8cff19f6284456a8aec99ff33e41a9834f1a122bb46968cff1a0134b66968f3e95db33e479f8aed1a5b3b941578e1c95db33fc5764d099ffa15b4a3f4d01849e095c71489fd1e1d33fe67f824f1dee0abc7884cff9e7e0abc7888dd504a24adc7b44cfb9e7e3b341518ee499f30914121856b2ca920be8c18313069e01d44178b5719f206dc0de8a2d16a6565c4be4cf986260d3c03a882f23ae2234482817d226a232429e941d2c46070264ec307119d318e6ce8d8c98bb389471182a31c59310e03a8353062635fc06a92b500564b7c05992930b22002c045936d1bde01e45fbc0dd1a5d2b564fe8ef104a22b52576ce291af2094495b8e4a95ab3cac79e82a31ed128461278ef0905f1b8c87b87ad8d82455c174473f85f6264c0dd81ad176a4c4c5224305849a09646d042939dde3a0a03ac075271908662fc86732049072e73f81cb04be32720e5cd8304aa364a0c5ce731cf501d60c583531cda0c4c0e5830504321cfc3d681b70fde1dd44088293121221ac6268075047a17942f18c7b09aa099a149c7ef0eea2044293937b05251fbe94281890146224a149c7ef112629ecb2290f32b0e29e4149826f1ce91fbe9428773199e3e245ab90f32b0e0a4c47592771cea09bc5a147ad83960c4c25f8b57060a086439f852726f6342440883070eea4a144a84711939631ec53f9285218a553a10cc1cb0a7a086409081290e2258744e147118242408c0e5421984322d4c0dd897c84330c140e5853d0626058c25f821918da29ec0de817d0296386448281890ee61ddc66790e9255e43ec62e94b118910c160e58313035a06d425f830518da08644e143058626072c0d684bf060a1c4439fc12105611c4629381890eea204424c937b138d0c1618981cb035a12fc0d880a31c3221ec10cc3071a11072e0c58e6d039608640988c69138206ec0d681b718c629d4464852702fa028c0c787730eea333c4088f8926f621ac5fb8c652042310a10cc313056204fc0dd81ad036e08641828c6518c629d446484d50e1f028c7de4305a1124ee4636421986a6062c18982b1027e05d411e81b7035a06ec2f085e50e1e0c143888c6b1202064c13782191b051c469798a79112609bc741470f98c629d44648c4302fa028c22484d3105d0c163878c4514ee0c1426694fc8e1f4204182c2ad1a11099e53f890918ee05f4051844d105d072e189816304cd062e736831303162b3c57a81cb12d23424177830715b22bc4ac38267827e0ac20e5c1bb035a06dc5778a1b1152149c0be80a3031e1dcc3ba8ccf10223e249bd8ad915e2561c9798aec83170c4c0c581cb04ce06ec0d681b7176a291446b852702fa028c0c787730eea333c4088f8926f62e8c5dc95871f162eca133c1cb04ce0c4c4c983531a120be41878ba31772561c09f87ad1765099e18981cb1da606dc0de81b113262ed4522817d0fde2ecc25f90031771072e1a983130e1e099c0e58e7706060c144e384bf027e4a3c4e042678e1e0c4c1338711039634241818305042e271c25f813f138204c469681031ad91c4612c809b06a610248f88cff1a021c42133c70f04ce21ec1818d088e1f062c0dd81ad036e1c3c39f8267112624040be8527031e1dcc3ba8ccf10223e249bd88eb2826241239fc70f036e3c8c04d826704d2240c31091f08e1f0d4c0e58e8284330d4c73b8cf9036e0c4c007821926fe1cfa10cc313036e02cc8e081ad06a6139476186f71cea51fc86a418b86a639b41898bbd043206dc4848267031648f210cc3131cda2ef40e583532522)) (q (ReplayFast.packedGroup 6 0x5e411482e893f7149c98649c1814609aca8045818b024c324d0ceb70585259622c83f690a31ac4aa9482f80d20ee23f9c51d0e611fbe13795828c331864ae5479f86020d323a2c53f21fd1cfe3d790cb22be155a38cc4692af11ade224916e8d6b2044aca45cd861e3ce2056c31322ae1732055c0ab01591a4e6e7807780ee459a317d4eb0c2f141caad434586460bd426b834489770bd425d428f8de2080414793ce89770c8c26b8347097657522e7c0a303111736360910525a250c4371835505d216e627692db22150d2e40d876322dd0d161a2834b097713e4a93439b84de028c6d24055900a01540a69044813b52bc3df87610f7a43a413a805b0976445c0b480f1073616e40a4814d024e02722d9c26f014636ba2c0c27529e5159e37795d30a4a135c84994d9214e203c408881b0d6a1adc852908d0f861c94ab983470b0217d42b34345a1420bd41a244fda42e0c348ad886e8977016cb08834c895b12b458e8613162512b630a8611160e335a16fc4d91e410b7616e82df1ff5119666290fc882b494427e874486cf18d4377852f0c1e0ef425687d706cd0ace9f28ba0812714dc89b404b809612ec28f841501250a9e901829f87d2219210acd571d4208547ac420f9b9e3d7412b8ee0816b02d47928e89055a3cc2012c1b7004902d614f8e95054e3d2a012c075004a09fc1599281041e119401593f903b2042c08180b48b4f4c7c38a40b5805609fc34680b50476002c8f2451586fe34ea286cff11fad142e002800b016913ee25a84b70b650ace13f846503624b740128355056613ec15c871522f6173c8d290ad067d13ee159827f06aa11940d88025041e4ff42e78715057e19cc8d2869323a20cfa107c27f041e0b361058f0a856709fc23293f325ba083c0ee92b5005e0b34785420b85663b820fbc4fb04164f9c2858eff03ee3ae2285c1f91d6513ee74a8e83042e07fc69b93e71cc91196107827f05b10b9e1058e951d06085c69b420b85ce354c1058d4a85cf084495342db8aca18e216ccee1293e3c2a133c08b205a3e6438c420f80ea1c5430b824483fb4c540ec415da7161a1a032c14b0c7a1fcc1aa8ccf2d050096162806502ba14f4012902900e7181c38c402580e609fc1628065004a083c0de81b106aa0c7c0ae9587239a099c3398651046a07f2133c0730c2e187413f82c500ca00940de81b106aa0c7c0ae82d72b0e4734133868d02164cb2133c5750b9e16a4996810305b2099c73582db1d55099e1738d351cc2099a173c24d1d5e0b6e0fc826685b33a2c767824d1de9083e16280650e2a0b14032815d041e0b5e29e9108841f187413f82c500ca0094107415d804a0b14032827f02ba0b3e25790131cf1057616782d9027e09fc162806506aa0c7c0ae80250362182c3109029265a026c07a810b05ae1bdc38b91731c72143c20f82db17662ec48b485db13350b6e5268a4922d2292a16cd60d28620b5e97d91a4859f0094162806504fe0b3c38a82c320523afc014932c859f06f44fd815d004a06c41628065239a09fc09f919d05b238e40d88b2b058a01941aa831f059e0b5c2ed89a085b304fc71c8a5717c22f6c6a080a91f790b5e27d8992859f291453d8951185629d2107c6210c2e40a499680f510a211942ba415d837a2d4a012c02500e70b14032871480db150ca4d4025859e5834162806527f2185c13f81bd06aa18bc2ba92fb0d9601b401285cd0b4e13cc107406d8d9645ec15f81d103ce04f40ae82e6804b09fc1628065059e4fe4b068621037a06c41aa862f0c2e15d497d86cb06ee0c7c8e682d7004a1a342d5820f09e601cc03683b2804b044411d8024841f0b6428a87170a16143416d402583b2009410782668c5f0b1403282cf2c1a4fe429e871526e2076431781e723491c467848dcd049e3b7a317d5ab0a7a54f415c82c500ca4fe49b881d90e2a5834317948528ea444a317c5cf23490b3e13f82c500ca58dc67c8715263e0094a4192b7258a30dc166c2b31a863b3c70d96171dbd0ace1278dce854339bc15082b3049e3722159cedd054309741288d9883fb07f4133cac5159a2b244b284fb142908fe098915d1f724df20e5c4e50541062e751818a839310f41ac83dc832751bc86b40f981f23cda046cd81039501d61898e6d00ca064c04681ad036e01d45de8bb3148a235c2968f8902fa57ba03aca11011a06dc0d681bb03260194189807523ae39b40e4823f18d224246388a7f0262028c89884cb04ce05548fe8c571f4a515211fce6d00ca0c4c04681ad039206dc0dd8193064e29d453b8131028a1fba0e4cbbd064e2912046c19300ca0c4c0e485450d7208fc159814f011a0c9c5d98a45090a04ac26881b1036a235c5da80a303121dcc3bb87750ffe43a4408837902da05ac87d9209257e2ee40298baf159e1094afe408d856608fc1898193027e0d3c0468e3b02562eca046c2b3047e0c4c0c9813f00ca0b1403a8fe1069e0bec04682cd02ce04ac5ef82cf1a7e0b246a642cfa7e61b8a166ce3505923852046c2b306260d3c0c9813f011a059c727408d862601d4046834f1ab10ace11f8313132508fe189834f00ea01941628fe1032604fc11f89c102620acc71d8e3505463932159c065058a064c189835300ea3f8409f81c9047e2704098832712a206c443d80a318ba2b541378c431389) (ReplayFast.packedGroup 6 0x156c4b2884516b62d4c59b852d1f1620442e4926706ae1dd440d87c3025645940c681892996141404d8abb094640845a78b4b1cd649e45a64e6d8a7e4a32422c55b108a0b144b287010ab61aac7364845931e04ac17a814f108a2e5273dd2eb17fe272c0958e23218a173a726c17d064a2702725c1af25d64614ac686af1c960d243dc90a524322702725d2eb1c9938f621c88690c6a56943ae4c6784ea14b463389cb25d6392c4d34c67825609d46338e3d25d641bc212853909d2035456c86e50dc61afc35d85e50bba51749468f23159139de1ac8f508f0f06bc0dc92eb2b1a4bac475889302aa05f413687869ceb3e445ff4e73864623aa737ca6f06b229c2736c9c3134e3e2c40d87c313960c8ca974e6b8a7e434271bc3250e4525964b28b549c6309c471b496596b238c4715896504ea44949758b369cd313a4372496592ca22fa392c6ef0ee61df43924e658256263a72ac5372449394622a91e89c9f131c82095d89c9b2904712d59b168d20c629688308d571514242814f09a21ae471187670ffe0c8c17a87af05aa16848c782d10d221da42e490a50a5a389435590a09c970c8c1a489c10f72141c8784e3d8612016492d94ae9c77028c8e3955a906320c48f5863c98cf04ac2688c669c6f0c2402c93469c6338c4a09855b12ca38dc63a855b18de31f45fe852d064616044834e379c6e2d0c6358f8b101e4294a178c769c6f38dc7c5880f214a2d6ca178b369c6f31c44808275224a2fe2718c96518893636aee90bf1b1a38524b2c965037238c2513ca2705e629a271ac2f3212d38c65ac8e3112ca06ac71a90bf2852504c5fc4e3594ee3e2c40790a5285e504c52c4e318ab625946388f8b101e06ac6678a7f1f22504c5ff4e2f836625424b2c9651c5625f4296812b2a4a38b60d98a2c92cb38ac4b28b58908321044e4496596aa25f4377852d02562d4c7c588110eea172484691450312499c9af850501360d5c305860f09462d344b28b4e8e4b4294430929d0e4938ae2ad8b5a9c5341c498d4497a632125a068c6b90a8a3e240aa80d09c4b04c470b4e2389a25a026a6c3231a9a258270fc14f05ea43b270eca432bba2532355c6f30d55385e17695da9c2b25744b189612cce253a709ce511cb2197c7174d4d825613446a64e118a7e0c5438b436d86da0fca706c6f50e5e14e433a87129c174e2c15a808c9bdf0bcc82f4de78c26184466d4dd584ca55c26dbc4b7098a180a6d8c17d14f536be22a91c48ab7156c5ab47f3ac9a057c19986c91b3e16b47fa87f30351368e296911520f6499a6cfc6c9066650226cec7350e661314ae14d95831204ac4e34a1985fa0bb450c455b90964b9c2ad469794322974a7f8a5e8b9706540e1455b8ab63a346ca83331ad9156e2ad8d9d1b3e1b8c2e585d520d6436c34b4d9f86820cd48e54d9d8ab6365419991ca9b2b36542ad4d99a11e53626cac6e324ee175495c831f16a642cc6c989a706122b626c9c2f505e625a26c6c4cb09a225726c1d41316851a2634482ed299d306e8fb8c1a9afb4a940674ad385e60bb4569455b9096156a139c273157535e69428a2c9a6728a46998a3e9a6f44cc3824d3382624d422add2e70ab5319e17a931d22c252ba2adc55b188928d609584d109324b5451a4c458682071a420cc6f1a6e2ff23b7d50318d6540c6229503086231622adc76f03661dbc4be855b09a204ac5a98499102643a498e8b368ab725f42ad8b4d066645345a98b590a5a126440885c924ce0d5c846877502560ccc0af9165228a0624384817b0136182c0d480ff07ed156e09584d1066645342968841171e126440887750b92499c63a855b07a60622420c3c902561344199914d0d7a14b42478b5309321104408881510821dd441e83570ab6319c8108af304e60c248d5805323da16d48608f26946b204c874931d14b126764d991cf13391dbe3b7897d146a34cc2748a331ae311bc9444d37829e4bd2699ca351472126440887751a6528d696a92e716a51dbe4be8d37229a0c7c2ed8d6d20de11d42318a3b146a1dbc5184d6d8682070a6a6c2f523524c726a1d24b0e1134de69b8a2d12fa05f429684d1025606343bb90e90fee45dc98d830925ce2bbc80f8c448ab745940c483d70ab534de265959510221dd469b84411a8328ec69fd541131134de265959510221dd469b894b147634fc51f4d3789965654408908d0fb21dd4aa089891a6e263269fc12b0c1e45942ad4d378c1e50f4942849129a534ce4be95411459213e17f951a8c1b53ec8278f9088330bfc42742e38a6604a420c4055861a1374171869f0d321ac42999441014609ac3dd87bd09fa1dd4846880121d2063c0c49573287205fc0c081270c1a166c02a4d2fa3120622696d4af23123aa2684c44b0fce1f4c62e409d88960272680c195037d33fe2de9171096250e262ec4dd00b644e2362c6c505c92cfe5c69641167d310ea1f8190986f02cc6e7447fa8a211fa5fbc60f088a397a5f0d08d0eea4cd25efc19d06a92f6e287851b0e2d1696189853f2862188c2d24bb38a661a8c8da4ba18a66354435195a8940342fc5004b2ba17e2d0a58ec32d06a92bb634783f31d3e0fe23fdc7fb28452b56aad94d10e192b260c4916b01e1293678583511e99292e299955b226653aa508d2db0c4d27f679c8e49055e3d82114c4f10dce))) (q (q (ReplayFast.packedGroup 6 0x2d54293844d261a204c5a587d309a60e622c0c49d166e43cc09083231c2e149c2c09645176d21065a98b5121e60484ac3892910821bcc19186b90a4e1604a9b89c524ee364a494c8eb0de621ea1a2c63302de000c5a88b53125222fc271834512d924a65a88965125225b6ac38b369253138c494897692cb2d444b2896d075a22f24b6d58712d925965a8892912c90d1651a83230a4e2eec1768e17252a0d1409087c118aa411c865881d189528d6191852326a655dc5d884d31357434c5d748419082269a4bbc4bb139212ec191852326a626f4269896fa1a626ea4b6c96511ea21e4739856692cb12ec43d494985fe04a425242d186460b441a4492982ae009a391d04b1729148eb298723014a3e1c2914027826e427ca15926d004e1b8a453c67b1ea90d16858852285ab122428283bb2b42147a147c0a507be53a20b7c1b302de0a3a168c7b926d21eea147c1ab12f905be00188a70c65048e24c881321d2203c85287af09ae1ae419182f5029e0d1437982d521425234168816f02460a3a453cb5316a2561c420c4bb166d205e289817b2a45201617a8b408f0f1b042718489204255123c2c4c520911296a909099068e12c425291628ecf04a470b443b88763f423a2c4410ab220443ba87d9211a183c38494d322ca1c8e1ab8fa086cb0d9424f46f385ea4d22355d04b16a118ce0018b5120962d6a2adc5270932155c26989e687f7000c5a843b78bf6189a1b7c52d1c510bce3ba8e191b29000e0018b5684e30eec0cfc461033d09969799413174507fe9798bba8303590c40b415180e211dc1db40038302504c2ad815100060604355826506820fec319966d2af606e419c86f303fe1d143718325091e17541b782f311ea3054138843f06b23c343418f6285e70c940be82f32c5624ec79d41ff864a218caf8821703fe1b8c6ac93e71d791bce2ad815100060604355826507f618cc0be81b92cda1bcc93b88b715c658ac58946f38d56156c0a88003030218cc93b90bf15b10fee27883fa8c67504c1a083392b1a1d9a132c18128260604355800302a2156c2478341067256343c286330de61e1c8c286e325f61aec2ef85d51cda0dbc4028ad904ca3db47b284910e4520160be8f910f02333c3ba87b929f637545754787ab1a2ff40be90b718dd1bce35594290de51e16001855b2b1a0d0419c81510ecf296493b8a1b05e63cfa3a2d66d16f11bce85f8b408d5706042ad815100061aac0dc8a7f282659b45ff8c571d0a2422355c55b0006060435594130de51ca6360927c8de75634638817d216e2ffa355c55b000629fa348c80f199e39d219ecaab2bba29920c0c15100060d040c0966f038506060c086c11cd20cf20c0c15100061a4471586ab0ab6123c1a083390de61544b36957b030211e493b872928060dba394c3250a5a1ca44da89e513de25bc1ac82f31e751ca619295f7217e3d947b383d313591bce42094291b1a26ca355c52d29ad1a4600186910d8239a46b6469182a2000c2ad8a7f0d22253c93b86aa8d23000c53e855b14fe054451a95dd17f255ecb3692770d211bc64da8def12e91a4634886ab9a9a4384aee869785e62522348c697129d18dea1496071369128e09584aa8317029425540038ab60544001818b094518ce93b815089670bf4572433795a62b8417e8ba4831713c425980d506821b8c882927704d6028c19b828116b6062c1918b36831736a405993fd202618840c545a1815224a2259c4b309e244141a0833703561d140598e731bae02a446244b38356234a251c003035e000c7158b5316b23e2c40790a5285e456201fc26b11a5000e0a8803f000613a41fdc53921fd0df63bb81888007054401f81b30ab6000c4c781b325d60606abd966d24ee0df44e486ef07f6128c6c989a680074bac0a8957b0ab605440c0966d00050606b36957b0256060462b44aba10e0622251c52d21c226ac4b38359087e09c43ef914887f721e471a887286fb27bc4d6896d06b71bbc71a400382a249dc095800306b60df405281890eee43a43fb931b15b60c2497b437d91de53fc453435b95ba38c44784003abba388c17a8323000643a4589892f0f7a53120c0c181014a06243bb90e90fee388c98d8c16830323dc70f8924807f054419e803f12f905fe0988992807f14b40958b531f1620443ba85c924ce0d5c01f812b1f1620443ba818901522d3201fc53f0c42455428d954307f5000e268812b0a8a14b4242918f029e388c17a86b90646387c6d187670ed21d2c259858706b61ebc852877505a20b540c691650d2200fc2d0818102fe1ca400188050c6e0df21ebc09b29ed0cf64be855b02a22d6c5a98b590a5a3e2c40885c924ce0d5c3ba812b211a4d7c0c4860b07ae026c1a08b4d29ee071a114c2ff2699054e17a82f312ed05465aa896502a2156c0a982290a5a1e1c13a8e4a845341bc1a081bf02264bac19e8e6704da3c4a0a9c15112ca4bac0d981af0e02156c0a98c6710ea1aac45e4153836606bc73d88d282a32d54251855b16a631141a0833b1f1620442e48775101e333c265852d16b639fc3608159045204845169081092a4efc0be832520ee1e1425592a10b0e006c04086f30de218cc0a98151100939fe5168e6ba5962cda622c4a302ae2d4c7c5881b0f8620443ba81ab117e11348a848458d724aea251c97d188a) (ReplayFast.packedGroup 6 0x29ac23a846f152e2a7426d860f075507968118139283a13a41a08865037e35c42c04199813a01ac1fd83410332408c0908a41145625b44a541df94ba29843f28a5e8333408c09c941d09d21c9c43281bf1ae2476a038c16f140227fa035c07100d659141fd406b80e2027400181df03ca2d44879812120962d4c516806b2a660662035d0f30242138c36086e70a4e08a494281990eea0c943dd88112bae1564035844104e62c548698b0c84e717945b94229a1e6048417a8bbc83cb0274038800303be2d440f2822921e6048413982f5864a0662139c527209643cc090827316862eac94287750f762044aeb89fb0ab201ac57288f7086a0abe60b91fb184509ce29390f30242414a114d04b21e6048453f8a451c2e29620f2d04b21e604843a48a65149e385c55641df8452077c3558b51093a09cc87981210a4e0abc8bc82f503ca414c5a141e5a2f212744d3849d0a4e427440781e485eb149c82989b6855f1c0418f8321064a467a139ca5921e6048424e86f31295077e0ef8b87147212741a24229ab0e2d420efd587170d05462ef83611fb104be44888a3114255dc4474071813a0d040e2809d07f609cc0a8822903be01c409782af0e52149c41f9429064a0d1c59982fd15950abe59682af172504be114904b0e461ca4293815902fa138c244812f0efe0d1c59a82fd159904be360831f298e0ba45668e4f05fa342a038c1df013a0fec13981510452412c03882f5066e1314097812107850bd617a84c506b60f3c097407187f609cc0ef815100e20c8c19bc33728522b8a19bc3372be22e4a191c4e324f50bd65ca8b350646129c17e93c080e302741fd8273209605440ef822905ea129c5a385271f220bb48298ccf0242203c038855709a62f52253d05f168d0f3e6148ced024214cc82943c3864a0664357832502fa19a4299904d23e50d6e2628527292604bc0909053250a305c3ba84d30d690c8e293817d0efe0d1c59a82ed09650bd661491cf17c9077e04e83fb04e605440ef82290d82056482584e306820c5c19d872905ea3ccc2448341063e0ba450a8a291c9e0bf418e8d0685eb286c17e8a4483bf02740a883fb04e608a482582f5013a077c5209447147e149c50b86ef14321ab20efc52709c601bc13e85e10476077c52093d706460d6c53482ed14a90d6e2f086e70d5e524c85384d315b6291a191c6ad068e1bbc3dc87c10e7e29a217aca4f14ca2aacabb8aac8453412cac3822905ea0c8ca1496070c6e473c4d1432386460cf64d291cf136d0c8e0a5930b260e2eaa17ad4990cd2267490d883884530cf411484a71c3a55dc515422992c6295c1148a6a82a30fecac3815082c3138cab69253093d054e24c894a82a30fec04e82732096054c09b942b02c20bd41e1807102a20c8c5fe8def163e4f545854323a8522ffc6f78aba82a301c40a88ab914d2289c54a832309a64ea20a8c35b14b101c603885df098605421adca41285e1ae41ad832310da429c51090cb09a6156450f842900e2177c2778a228787412c17a942b14ee0584637949902fa151c1e18c2918321bbc16995f710ce21b4846906726be4a841e784a8878705f46f78b1a85eb04dc27187850c05054e1fd809d04e6412c00183c305ea12ec2ad8153100a1bc20a9d42902a626dca24917882a7054c82f455ba926412225dc4bb100a284c4da93d513c912eea1486910ab50bd682582f51572129e53484bb12c10bd6253904b0fd61d1417a8a6b0ace253a17ac2f50d2d1fae8259446894f0a74825904929261fac2538ab9024629a2253d04b2092524c3f584d70d5e129c3a282f5214e29aa3f5c95509a638523a2d4ef129e43844b144a7a09656321e1c09d07f6412c19e83c30d5e41221e1c4a702fa0f0c3a28c29292a26ca3a2c2f521ca281a1e1d5f120be30a219ec95d067a2ab2139c3fb013a28143f58b53145a09cc271941307862b8ca14874515ba473c5a343c39686473c5f5942917d109ce04e83fb140a1fac5a98a2d0a9a1af45708b5516b2056427184890e8a0f0c090812f1c9e0ba418f8273264d0f0e9428775169a20441e1806b16952b865168ae11686473c5974ae195c22b8e5a291cf16652b86271874515ba473c59b4add96522c841e18f912a522c9a56dca972aee297250bca5714860d6c50b47458a4e1d1254eca9d14be55dc524450986821422569c13506d520e65d290bf17c91d265da91cf168119a65f191cf184d140e33487491072140c87142ff85fe136c8a14a0587f6009c3f54805ac0e45e41908c2c8fd702746b641e58ab201ac22081e51375129e502816f184d0d164c3949702fa052c402905c804f455c0134199a50a06643ba84a70d690abe299817d2be241e416982af209905be17a905e813b000c1a2809d16a214e483790f3275e00c42c093af1f6e0f9c38987eb209102761a281af16b20d141fd800302de24a482588bf2b0e0274ab39125166d02764e58bff18ee0bd46968c57013a28d68698c4c92ef028c6e7496d8d720c8c17a953692cb3314371492989d249dc8a996490dc50e161c28fc89083029423546338eea423483491988b03476c37144f589b614d427a86af098f0a2c87e43ab825214cc984931d0a0e350a1a2c16f000618cc1a28b5310822d4445f93af06ae12240ab84f10a9e160436084c70dce59141bc85b50756)) (q (ReplayFast.packedGroup 6 0x11e0238b58809758bc7e684df210a14d42a48489195a528431f83890016408cadd8fc0808f14d402388570096137c84283412322066c0b88b3720460484038853509be25f45a687e9014a0df20b8c86508f222fa023c071009621947e684df210a122416981af02ea011c0b88071285a2cecb198b3c82e3219423c8170808f03bc23c8fcd06821b2465694a1062e1cc4067863f0cf60c7c70180471e165114a6e8d5682eb012c432847900e20b4c0d78fcd019e28a4025886508f201c416981af0682122426f82d502e2079c3519023024205d48808d531bf21eec06e879e85ab03bc23c8fcd195a528418b80cf0c7e19ec70180471e16355c06e888c85a703bc1a09191207a0c5c47242af864a01c4ad196588097012c5aa41e785ee0c0452141df80e214d426f8ce880972d64025853510ae012c0dc88bf04ea01c459186a30f3e1eecad1910082e301c445e942d1119024e17b830111a9012e0258b54811f3314a47404b8096023c4c6853300e2219421284df139605bc717887b04ea0a3c4de8fa723ee26ec0b889be811f012c5ac8071061a023c04982751a5a0bf45bd4093a0c6023c038832110ca14d426f8341037e56740888113265e024c232823c81272bd40ef8a1a811f01c41868865084a14d426f8d711f4e47dc0478275295e0bf43de925d1899023e038830d121223ec16a88fe8097012c4c4804b1732012c191808f00e20c3462880a52ace0d3472e87ba811f01c4186804b06820c8c06a81bf0a6a137c176809316861fa43de95670699012e047898d011e0c8c299828f03ce260c038834101aa06fc02589a70d660bdca5787bd1002443c4b7404b89be0abca6d80d50095079e299828f04ea26f4038899306021a8c3cf87bb0f7a440440081210dae411ca34409389be0abca6d804b8a6a152424486c90666057c7e5804b1c9e367a047c09316b1012e0af86c91b3e3fbc0f383b921b6023c025409380e20c341918d2d169a01c4186832304ea0d343de82ff0b76137c29a87e906420b4c1a080d5037e152424489ab29b60abc8698ae917e21b24199815f1b3e3fbc0f38ffb0772436c049432392fa418c5ac8071145a05f40a595a31d890c8618685bd29960bfc3de43099cce0d1a17fd5a3262d0bf603886b10a660c341a684fd0f761ef484688012ae61954a1c42f5a4ba1f9a0b8c5bb0c6a05c491342ed85a62cba16ac2d50fcd0b8e8eb941c85ab14d426f843124b90b4e038830d0d460b8c094850722023b144239228834714d426f84890a921bd420589390c5249842fd81a30e650b46432840b07ce507215bc2b720450abe09c836a85174d74153800f027509ce05284450a6252bc3dd87c10eea1f7c91f818884531dd4ad1818c83cb14cc05483e129f5077e29995a32a49066e0af86c9066640f4b26851d0dfa10440d4416f8a6605f48118121031a066c3b941359ae206fa097d41d204604e429c840b2b3a4a8a08fc4df091214e42a486f50d9232b4a50851f0b56047c1c4800b030d02761f38f5c80e32d5c035c003013a01ac097892900e2504cb368b7500e206e446481350e3e2cfc51b413580e206e4464966d16ea28dc7429633184a3f3460f407189d244140b78341232259bc09a871f00e22e2a0b7c34123224b9c5c64071abe201c44d8927706122b7a09aca6312b65774554413384ea234a097c12f0d820fec035816f02b23f2c1d68535091213a42a4809d0682408ca0e92e70dce04d40998cc5074a4c941b985eb03724f4414c86950676401c7f787872abe024e04780928337429416941998a6259a20b7c3fb00d602740cc812e8063408ca0e803109d205ba0ccc6c10a6a0d04432959d051606fc23790fc82df219437081bf08de476a097c06b07f602740b7812f033606649458c748333066c5a18f910f1221bc29a8857285e06648e78bea833707940ef904b045209d4139819b064a05f42748e37069204843dd90f30eea30848cc8c1a84e74a2c616422983724a2c47a41df83ca08a429a88570372077c13a88631c49077e47b88d50a6605f483c95f103be551a114c17d0a6a215c35e8e8d01de1cbc43281b9063e22f413a94e12b32051c7e5840f167907960aa83210a6a215cacc905f03721a22097ca3b145604bc9458a3e825f066429a885709d214cc38085350a92408ca0e812106ae06e40978275051e0b4454e8a5706c20bb456d94af0f721eec3de87e30eea42343e988170312459416a809b0e12182c0f28daf15490796225837b240a100c06b86550739066629a88570a1105be03583fb013a06640f284bf02de2d0c2848229239e2fa2114cf910f1221bc190942f141a486c5f5416f8a122b8c0b782730682408ca0e812106ae08a40df427382de14cc0be902321a604840c681df17560cf417f8c1682df42fc0b7833c83cb0fec035809d03c908a60be8533031a1de43ba877d03be1f743dd8861136e3074a65860f15ca534c215843d055d077e192872510c5066603583fb013a06640f284be833301ac1fd853509d202741a0819903be2d0c4af8a5110ca56740df8a911ae2118c54f854306f613d20efc19907f601ac04e834110ca06fc0ef82f50451077e13981df14d108a64b1822915710bd61a081bf09d235c429a959d0d7a131a0efc46308ea11bc0ef427384e625843b38a5484e755dc70e422994ae) (ReplayFast.packedGroup 6 0xf448f1414796b2012c08f8133835e28b2097c61907e5047e1d6897c81db06bc520406b80e20c34095852d099e465c1a684b1029205343dd87bd227e1dd42e490e923161a940c483ab02d20e54970404b96a2011e023804b00d61274591404b80960abc07640fb835622fa076c0fb00e20c04035804709be14d4076814704e63e9c5a640ed80e20c0407681df169503b603584df0a6a03b45aa94b30ac206bc5398425108229c2076c4df210a2d52025c04700d612741a0804b062a4a5a03fc31f225e50d2025c06b0372242403f807100960c0426f853504e659e203fc06b03722424038812f009701ac29a807f0372011c02591a301da52c47d388cd09be14d40238561084a1bd40be806b091205d45a18cad0d920de43f68b7e809701ac29a807f0372065402384df091203b437a8561023e066c025806b0372047c09989028337137c8428902823f137c29a80470ac21bd403581b9032a122408f819b0097012c65694a1081e11f20cdc11f02662d0c0bace8518a104ce02381950682483208fc0470dea065403584df091242148fb8133023e2d0a099c0710d663e440aa8c5b2c62311a076c06b0372234c0768b7b18ee01fcb1994b3170903b626f9085173501fe07d80710602137c29a80ed04e601fc0998fa7146504ce07680710602077c09940ed808e01ac0768147a346051a076c175296603b20bac0d500d6011c1a08175035e068c0cd8a4100971bd4025419b80d606bc0cd41a388fa5a320cdc04700d60d040a3833526f2290208fccad023e0f04a50417589be42140764147835e28ea09ac6350cde20dc3f190a5109904ce03f8a30825f0c040ef8b7281f701ac03f81b9111903b651d807f835e01ae038897d061a01ac03f8a2d00e2408c090897d05a60c3407690d303663c8c697936e81db06cc038897d05a601ac358830d082101ae1a0804700d603b40978b5a81db06cc02380ed00d603ec09a8b7b05a625f429a84df219a0d5c8118139024204cc4848071061a029422292230f76211c3b4875f2cf64dac0b68cff1f260c7c0a38bff15ea02e44174133808e03b407d813516f625f429a84df219a0d5c8118121121201c41868133189904d602380ed01f601c4169897d09ba0c34811812121a606cc136936f232e1ef4258880105aa443c492413380b610fc92c8168825f0b4409740fb85a2068a035c3410a6a01acace813501f604cc0ba8071061a14d40d984df165209cc45d417581da03ec597413392f203ee03585350682567403882d30a6a06cc18084df01f609cc45f40fb81f604a403882d30a6a01ac0d98301026a137ca588e4107421c2c1ec8dc1019a37e447e827501ae106207dc2d3036604d4038853509be0c044c1827310e901ae591806b00e204cc07d9095145903ee09a804709be100c03880fb026601ac094830d02ea137487482ff22ee06662dd8a9682eb04d45bd853102521ddc0cd818c81f704cc035812900e204d407680fb02ea066207dc0fb026601ac03884dd01da011c26f85350ac2118c16e8b43225e0c7c4278a78833301c426e830d15662dec0be8198826706cc038806b061a0b4c09a840b02661ac4208c8bf0be22d2a205c135008e137c201c6f505d724e487e413380e20c3426f853516f609cc49285bb05fe1ef4099879e85a703b45aa40fb80d604a4038830d026a03b45b688cd237603ea035c97905d601ac157894a80d703b4023853500d60b4c4c78fff137601c41808f4485d725e40d9813505a621d4038830109be14d40ef827313b90b4e076898882eb425451d413582ea0d0426f813482eb418c7d3834101aa06fc076807108160c340ba8bb703be2eba0bac4df0a6a102c094817500e20c340af8047237e12242a4834129b638449b291ad0d964104175831f1292100c3de90e905a5102e038951501da27144dd81df8896077a16ec0710d66137462d8411188d05d6038899106820c5479c40ed808e137c29a8071068244748429191036652cc2b08425084e102c1868175265e408c86690f92226091430e858f1272477c6c0808d0a3a586c14080ed110611ac44040ed824206243bc876102be137c2448549159203b402980b921220b740d4417580e205d4205442789be14d42b0842529660d048c881b3210a01c420582f7061a26bc43c8841135910462a1962c88170d0426f85350ac246440d99085081623f48ef80a91b81102e26f85350ac242148ef961485fb0bf485c40938126530a201cf9700e10fee07a929287c7216482d43e18cb63e6a1e7c2092b610f16216901087870cbc82c40f381e635121d6d12100e10eae2969266874b0064743439da85a01c21c7d0af00e10e262728ad286fb00b42e1437388ba0f121b5c80d00e101ae366806a866f1bbc2998071064a47d4433908d0e120cdc12e886286b713741c74347a4620a521a2c4d9241d0cf621c922c867714bc1f043378a6657da001d68700050cce17d86da86470f8c38a432184ea584a18bc42725350bf63668aa685db10cc924416f8a66354202ac2f72a61011e5ac804700aa06bc0b74047808e2d6a02ac05516b10b56038830d069a1eec3ba95a30b9d0156023897d00aa2d6c0b7c16f145901560d98b5b00e2015445f42d3a3b231320f2c61503c9066e0be8a4080ff01c426e817d064a568c03f41758602537a0b8c4011015))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c40c961d10be048485a439d8d5257e48be4395897e06120f3c16303cd0e3e17d8a4286d70c1c79c40318d8200c21b3c3671156017c485436780b6016457b42f5884a137c233845512160bd4487435b85de3ce21a6c12102560d26ab68b50868714ec9b241e783ce2d4219bc12b03150cd63778c7a861710c426d86b906150c960018b608643000c47c430d88560d9a185c63506f61052184c4d1283d0c0672480231aad0bfe2448549071616ec0478f5885ef44d44e942dda26a283a16ac44507be310a169c4d90b762eca168c00318790abe0018b2484db000c5b2426b80062d220e1c003187106166c58b50824714cc83f407180062da2037c003145d012e4bf8003800601bc0b18341038609b40258123030a46fc0378071061a0d04af9418580de01c4186836b10361f0c9b78b55030a01bc038830d29de0c7c59b836b102643a40378e2326f22d420c2c06f00e20c341b5881b0f860d3413588bf26de2cdc5aa834106320dac0378071102643a44008811101e15047118743090e2d645a88be1169a434c2388b4b06b60e5c687412386d6206c3e188110eea149c14e806f00e20c341a0914b26de53bc1a6831f04c6048c0af8abb2be658341398185234a2d520c2c06f00e20c340b1800306820abc0bd8185031e090c04d8c62855f06a40e3940701ea318a139c6cb0a01048e0378b5b02462cda136c341062a01c4b3b806e83cf04fc0d1c12b1c9106063d88b2281f71a8442b8b5080df012c1b58815107a20443ba807101f625f40d1817d04e606040f38d79024236dc037831f1cce0c94a5c8b5b169609d437a87372a2618c45aa826d236101be025806f06d6206c3e1952f16a901be02581a306d620443ba817d101e333ca8b80b90a4e063c04d897d04e6079c037881b0f860d2413182ae83cf068c0be804b06d620443ba8527033753ac45f418184e6066c025836b10221dd407d897d00060d046bc812103ce060418c89a116a23d442488f60855f4bc413ad4fb169909ce038804b22962aea0f3c04b06d6203c667951f0345077ea1b85d90c761cda0cdcb230346066c025838f063e0c9473e8b5a834703ec516418189ca06020cdc04b06d6203c667819b1f222e8c02580fb1cce0e3a0cdc04b06d6206c3e1807101f6079c184417983a617642cc4157817e2df207dc97d009603ec038817905ee0c2c1b5881b0f8620443ba815715762cdc051915103121124090956482f30dac40d87c30356510445f411f81461682035c0b30a764e1a025c00316a5011e377955a807f04e429d953a800700fc00181b912f900fe023803f16a214b40be812b218e012a001c03f02fa011c035832502f22324296800304da509c8d79501017218c431a8f232abe23fa001c04702f22324296803f02fa065400183411206468c03f811f2d1a23ec79188fd11fe10941ac94e7031d05e601f806b008e2d442968e4c828f14b42988b74823f1184b46407f88da5a32035c003028e1bd40bc94a10c6200fc0ca83412d1a109408f807f00d6194c0238b510a5a05f4143923504da54bc76495010f7e095c9914179807e0e7408f88bc828f242408fc03f00062d6c0238b510a5a05f408f912f063e270208fc06b04ea00fcacd8b3680d701ac08f81790d92233401f819500060d040a34179920600fc0ca800306825a3421280471192468c7e6846d297a1abc0be817911e6183449341798a5a01c4267848502fa05e4a7d80a9077a1dcc3bc8ccf0fba3e441ed835911dd05e62a388f112323e440aa933c823f2424035c06b023e00fc0ca800306825a3421286f529421b240bc819b01660a1c13580a3108633cc0df855f16fe103c656419b884a00fc22a884316fd05e67068002823f2e6c01f819500060d04b46846108da2decb198c6080d700fc0ca800306825a34212826b1086566c5a1846117e900fe01f8a2d035e06cc0238b5112fa047c45f827500d505d62188134823f047c5aa41358b7604d208fc1b3023e000c8d1804716a205e40ba88fa82f3000c8d189ba82eb09ac035411f836601c408f8175061a02cc7918dc082eb000c8d1804716a214b403884cf10f626f4a4580a5087e04cc23089bf06f60ef48418fb10fae1f6c3f087e30fa61fdc3e19205296e538a099cf6f24fe378208fc003008e2d4429c862108da421425c897d023e0c7c8aa851b0a3a3ea41f981a9005a0fea076c12b06dd01568d28712807f38b401f813300aa011c5a880030dea01c443d889302560c3481e88eb0d66388c3b4877503123c8ca898fa70822240a02ac0ed000601c402a8539068244bc8df831f12a2567453c832114dd015603880552ace0d041438efe81db000c1a080ed0d9246fc0a3ce0d2d1903b600186f500e209ac05180ed00aa0d0c18f91190e6612dc6cb90850cf602cc6d240ed808e2d443dd877527c2173a01fc0ed11a600fc0238b51014601c44c7812b061a5332001c14700060cdc5ac414d899e1a8424b411f80e204ac18684a48007000c5ac404b80e2133c09594d48007012c001811f037222fa001cb59028e035402583411a0213ac5ad80032ace3f348428b4f2c662d32001c14d02fa0d0406a80711a0213ac0ac80030d422d34842814916a905361ce8b368293184469b816e800701c426786a120e60484296863323321d7c3bb877d0fee2184249800302f2) (ReplayFast.packedGroup 6 0x47c38a409d82c604a4724813f0742487c6e780a3013a0e541b5893c823f520c750825305fd02766e782e30605008e08f802300620a2c0f3809d037a2cb204ec163013a23840518dcf016607340e49046839b23840b18bcf00b6355c0d1c0212c3d027643282e31d4206141d0921f1b9e0274a0e418585c63a844329203013a373c15380b2813b028c054825f013a2372011c11f051600c40b18003178e008c09d813f03462f1209dc2e305b9008e0b1800311b2008c0518e491b9e04ac0598bc50a6e08fa08fc28b1a2a345c01881630252392409f82f7023e0734155813b1e1606147508edb04b643640148f5d0a763edc20383b682770e8413c831d0276075408e90bc855700c40b1828b0252392417a82ab18dd0c76014802f0606373a0e6c11f01aa0bdc0188163051604a4724813f0ca609fc78581851d423b6c0e6825b21b23d741e4853b08e20fbc1f28f551ea24e3c2288d56830b0e84a418f7d048e59d208fc03102c60a2c0948e4905ea0e8409f921f1b9e028c08f8941030a3edc7bd83039d42097c1298f5d05ff092c77042f78062058c14581291c920bd409f8d151a2e000c6528ca70a6646dc3778ca305ee3284308955b1eba217ca41862b0ef63a8429d8fb70c4e0edc2ff817b1dc2094c0c842f7800604a472482f702c604fc271965706b6302217bcaff06063ce217ac13f05c63a84156cf39055a3d8216ec4df0a6a21946b884790216044c2334023827e0b8c7508865084a137c1d08003243e373c051846b04be245c48a8fa7210a47dc7ae85330046242c488890f07ce570431a837b0a050b4e010925e855731b48db8c7085170c5403a831a83930e8490f4185927e46dc49e415ba71a0c6a09ac56d0ae500c60188b5280ff475cb114031883200c40ad807f039204d49c681bb0a7205f40de8fa710ee265c0518dcf047e2d448ce852d133e063c22587731eaa333c3f184551e2a266a09ac185026a07220c2c1bb084d04d60dd81851f4e06f40dd853909be0b8c84291f700ea3a8409a823f1b9e028c12c888710fe05d4441423f89be0a2a09ac88513e6028c05f8dcf2cc2380a03fc15b037601fc09a84e92cda3e9c81c8d7113c208fc1558889085627da155c17d0dde4394308955b149621e442e88830d8220f431a95490dd108fe2748d712cda221415592eb168501fe4bc807f047e06f4059961b05c6363c6e082ad1bd908fe0be823f05ba2d4211fc4df037a421411f8fa710ca47dc21282d3085627dc5d089f485a7221c444887f0d621bbc169423f941622145d08a08839306ec0de961b016601d46e7418580ea06120adc1bb19cd024e0498a0b0c2a27aa09ac1bd0166586c18d8dce8127184430989ee80ff2d4409f806b8262396c3549311141d00c620c846502b601ac837809323be00c40dc807e806300c41ed4093a0de10942748195000659b46b88455037e4a2c0498bc911b22f0c05f8e3c8127000c0498135119204c4208941311d904d600182ab0856504c6024093800624441558d8280d705f40358093026a051c5a8823f037205f4001846b05ea102c5e48bc104de184cb199199088a2f0c3bc87610fba20f498181c91d5a014ca528bbe85eb11ac0be8003026206443b987770ef21fdc3b087dd107a45746548913192209bc30981c9078a3ab42229303190e529c64b423f8006275c4ca823f139d04d609a82998372012a09ac09308d605f40018135121a244430994fb0ef21f74432842528660f7209ac46b0166070c1379214812705f40ca8003012604d40dc89d705ee265209ac0b300fd024e8c888650372477c03fc46b062a373a035c06b00060f7a035c06b09be35c2035c19502fa056c03f8003037e01ac2058bc9179609bc00184df1f4e47dc5df8bc3089604d2035c15b00d606540be807f0006244448984df037e0c5429c809302b23e9c17f40938006244c29c819501260bd4b46406b81460c5417184df0a92373c007806b0dee0a6485e42ab82fa4274207877309f253aa03fc0032346421403f81b9139a137c4eb899513a61a9c424415b82fa0654001831d02b60e241d6839d0c56129c15581b90006265409f83a71c890aae18e83ad037206540be831d075a0e743158003094e0b8c74e899513b2273c054833b26fa0aac79a439d800606e48c8899513b20e744e943ad80061294254438980060e240dc897e8713056c00188f905a259b40be80030dde292c61c415b809606e418e8493063a000c0ad804b09d64a2418e82e307120eb475080a31b9e0fb40578f5d0116573225dd5f902dd12ce2198dfc875b05f4001840b12260eb448a44a9816611ac3158dc9094f129c30886131925129e6558615191d1296b368493816611ac6e7446588ca012a235c003014602a44864467895e4cb4a878fe888cb06bc037443d8bf618a2218c6151bd110b630a87f8885705f405f88690eba1d7c88d877509ee53aa213c07507290cee30a833a88332e5403881bb139510568289200882305f4207909d0ee64592207c3272afd00c6837853902fa06540018995006256740df89d3074e2734237836f139d102e0dc88d88807000c0dc88f887bf2eb40be800307be2d4217fc2ff12150f7e89a8b6487b741bc0ca80032cde26a40df89d5108a118c31a89d087b342fc5d142dd873a0b721e0c915031632221d6c5350a66)) (q (ReplayFast.packedGroup 6 0x3cc06a850d1c0508d60b881e3046a01ea167c17103c608ec03d41e39eba01ec1678dcf03c608ac2c041e3859e373c75d81711eb23d7403d837d03c63d647ae86611eaa194c089828683c73ce46ab81f5014602a40f18f55075a044c2d343ad84fa0c821bec587059f05c47ae807b059e041411580211f8e573a167cf590af23aec0fa82cf005640bc70182dd07d619543308f5f1eaa00dc37542dd9aae57041cb96251ea90b3e7ac8ebb1d420b3c32a84111ebd0b3e0e1857903ea09f405983c9006e3d7c2fa840682e33d740b88f0b0b3e3d740b88f0b059e19641d68f5e859f01ec16785e103850b3e7ae81711e16167c0b88f0b1eba01ec0fa84190ca619643328f5f1eaa168c1be8f51059e08bc6ab8fd50716160c70182dd2ce9160e00c85831d821d3c3e4861306b910667858ebb1eba0ab470182cf2cea0e9607a8558855b000c0fa825b1d4208bc6ab825101ba3b8413b87a30e7a54648218f5e82e33d7403d822d1d4205c40fdc25f1b9d05c675d807b02e2194c0fd80f7050d07ee1168ea10462355c00b8f5d0b0a07d470182551dc2410c1568f5e82e3026c75d807b0462355c01d8263000605c470180f7074a07ec2d380b30a4e1064ac18c83086e114c64a43a5810e03dc1188d57045a3d740fa86832526487ca03802d074905c603d8ebb1eba07d40e186830cf23d540b88f5e8b7b067444645ab9fe254622acc08b25bd14261ac890a8927124c78144c38146233225fc7570e990e9628484bf098615641c983a5276200522d3c003122101ee03d82cf1e163d74b3a85a184ba373c95993fa8b3f09746e7459984b63a8203dc07b0b32373c7ae825727fe3b822ccc07b0b0f373c7ae858184be3a82280c0970c9a40fc908850088d3144438e40af8a2248ea03dc07b015e410c7ae8f5f050a03dc0868e031eaa025c2008657083e2dfa057c0af01ee04340828f5d1d763b847018f551aae0954750940f0f1e3d642bc82090cc257041f541fb80063282057c28500f701ec8218ebb1ebe000c05780f7021a09fc7018f55012e100420f8b5e815f410c7af8f5d011602cc96f80af07923a8401680210b0a3d446ab81fb06023d6434183df1ea901eeae8940f1d763d64001807b020a09fc6ab835b157901ee3c78f51281e3d647ae80b325be0f2401b8f070d0a355c234807a8afb013481545738b223fe22b3d54b20c1157e2d693bb27c607bc19786c9009e1cc428d8601223d156e30086488ab3386c70782551c8914267678f3504aa3a2a280c5ab083913f69d1829483f307e469e8eb483f307e40fd8e611d1507e669a81f91a9d13e68c095fc89ef2afc16a88748987130c7a744bf897e3d4a27ac751106513be7fa94430ad207620f5c1ed03d615a400281d889b3181c39744d38c0e1cca263d4f9147d130e74b82551dad12fe76c82551d3112a637b92dd2809124e06f8df487b7124c1ed44a7a7fa1b8a252d2351fc9124e07480e31b89119e2d185910bd9081e1038d5501c2349a169c2d30479114672884b523ed112e25e85190e5d11160098062825b04b45a8442786ee0ea443243db9a3a039c6af41718bea05c21e7c05b16150b266898d0d092233da103c0e901ba37f201bc03706b6355c9e68206806f10447508579006e355c08293cd04563aec3c78f51050a194c33d8f5507220fac1ed403788223a841e480371d760b247aa81e31e710b261e483e905733c1c7a841e3807616741e78397104e20a441688250f921d4c0f19505002a0b247a88e491e520ae48eb403780a616b410f93bb03de1e3c70180371ea25704a8280190f9a1d5403180d501be229c14244199eba503c7508411a0865732207c59b1aae0f241f683ef1eaa3d44ae0865b0afa1714a82440b803a1e5410293ce803b1f2400e8f6087bf162c00f81fb00760e4cad693c486bf00e406f80c2807b00f42c285f507924f143ca835f1ea20f7c1f486571ea90d7e3e4859f003e0d7c401878b0d3a3d82203c30107bf0fa41ef8f5502e2380a156c2ad0f150f7e016902e8603355c1808f5087b703cc70143ada08659d21cec0e907920fbc9c18f5103ea0e4c1ce8f590cce54143e5882d0b8e0e9e8d38f38873b00640fa82231d7600ec031874f0f920d742c38f6086035704a82955506010e5680e837687131654b138f5f273a00ac9c1940f0dd63b8481781f5043e3d647aa85f71c063aec32d817086d73f3c10542079d76081c79c435b843a3ce2102c2051e71085e10b8f388677199c286431d9aae3d44ae080190afa3b049a793ca860715a40f743018caa4f2217ac5952835020e041808105ea3b8217fc59324a50bde816938305b10bd67e78e0285bb104c7e242d59186017c45242ab9cde29d211fc897113e16ec44e41e784a6373a0eac52f2ae5073605180a9125d064615d953c830b000c2988533192505d6a888c9282774fa4541411f8a5a44b43fe87f70efa216c0c885070f510276299860f014a0b52018cc3518761a8461e402380460274145803103ce04ec5964023813a008c145803102c6047c090813f0742487c6e780a301521c5447088e911ba520c31088651f4e3a8447183e708aa0c0446d8259275e237c0ba8fdc823f079c0c288e10146373c059904703990276011828b0062058c0948e49027e0e8429e809d023e00a42d382670393042416c411f9b9e) (ReplayFast.packedGroup 6 0x2cc90f83ef07da39247a88f5507260052065c58d2c4e40042d182190a7e43ac37a8efb226e032c8de40d3807a07d46ab8ebb00060084785935b01a63d54167c1db039e3d7a0edc0e9020d073e78580212422498416c839d0415034e01e8ebb1aae08ec78581f5007600840668f5f2a321e643a980ff01a60fb41b540d389060e2c1d48f510032018c07191df1b9d03362fc841324a900f66ab80211c06033413c80d3007a3d5406f81cf03b63d64156c397046e232c46688c3086a3eb446342379eaa355c01096270166164c6e78f510766152a0e7cf551c063d7c20088cb119a231c2238fab118500f606980cd04f23aec6ab8021007a3d640e781ed009b013431541cf9aae3aec066827901a600f47ac802103da589c2ca8238807b380c0fa803b004216341168f391d42005c0ed8f5f007a4f3c1f683e70f2a1e646e78f510f1a1d4c06b858b039e327403041db8b1a589c2d195571df5034e06682791c06355c0ed8f5501be034c7ac84f923020e5c48f891d196a10d487a891a81a709e413180210c1616d42f280d283b703347018d5703b61b8a0f6c3c907ce0ae20edc27904c6008430585b50bca07b46e780d701a7232c46688c30a4e5092066ce0303ea3aec6ab800300423c2c9ad80dd01a63d540838f5f0bf20cec7ac85a30c9603342f38fad0c5103360018d571d7607d478580dd020e3d7c01085f904660334105839d273d041e32f85aa81a7380c75d8f0b1aae0374010935b03ea034c08381db1ebe54643cc875303d6527481a83ed2052082a0f5c38b07523b0400c8f5083b710942fc82190b46179c3258fad08be189446788cb239a36d426a88bd063e398c2de41079e16034c01085e504660334105810b03d903f61f6939e81a73aec7858d5701ba07d40108f59046e04346e7820b0f264e941f395c0819b17fc0ed92d68093087c7fa85b10ade16540ec80072776012406986270c5a09fc34091e90199034e10f81d703d63fd42d7859503b2034c01780070f1e409c024810701fa09fc340862109de03341d991e102be06b432084f30a2e393a07ec0fd05090a062fc85ad0c920cbc80540b78bf202da0f9d2db21ce42aa0f8c5a9206616342f584ed0bf23c049e190e703e107b61f68482808b112c2a6954b0ace01140f685110a3a15a41db4107a5521b8a022c10723a100362d685f90c924f8c77d91cd0abe116431540058a9a19d433985ad03624b14a2b872d008a07cc2ca8221000a002c006863b022a061c245901a84fb1654191857483b70c8c0ed425ba766541212ac00f030d08d676b8e1b09223b7a0fdc2cb12f507be72184911ead03660f780d903f507be0f78d6883f737d406d8f0283df369c0708dc4834f002c97741718b1a1784a4340d981ce03646fe410d84764e0a045cd771b8612446e6404f87b6351c6d380e51e0501365ed847e807b18a42fe847e806f186c0594021807a3d7401b80210f563c2c02690430b3d01367ae8021007a01341118f59006e1eac78586630442355c343808b06aa013c70180f30b3d013e18f80dd171e23340ce81b7009e28ea045c021007a01341118f591eba00dc3d586871e16198c0e1404d804200dc01e804d1eb9013e8bc8988809b1eac2d08f0a80433a847ae802104b63c2a010cea1009a3d7401b8021208607ea010c03d044e3d640fa80371eba008413c8170804300f41138f591eba07d401b804f03f63d7c32a80030042025c07b810d1c063d5420f84011929013e0fa827d02e1013601e8037282e00dc7508f5d1ebe0134027808b1eb21954563827f02e300840fd408b807a00dc7ae8d171a2a4fdc0458fe703c5022e04581fa809b000c0278abc806f3d7468b8d15007a013432995d1006e3c2c3318f59044608d201bd5d1009a194c7708f5d1a2e345401e821f02e23d7c2d6823503de00dc7ac4171843e194c68b8d150caa08d47ac404f9d42013c01e404d807a05c402640f381ea069a026c04d2ce900de12b8dcf006e142a026c03d009a03ccae842358b2208760f193f681e73d7477080f304ae373ca0784a71e7208468d38b9681e709fc0798254809f3ce41088213009d013601e804d02e3574410f9674809b0134b3a404f9eb24f746ab404daba200f411a85ad279a07bc0f6804f009a3ce46ab80031a2e345410e8b0102e20a0210ecd57000619e433d8f591eaa08741cb917515ed08d6ae88ee1000608d45b14281843a3d6211acf5d04aa503c342810d0501069e02481a72901081e10384931a8d078e2d493db009e15f20b8c5912055041e364963a81e74b7c9fd800b0605022e113827f27b601ee00293f4807b01ec7ae803d1e1605c42cf8ebb1eba022c0fa8ebb1e163d6433181071c0603cc11d41078006143406e80e11aae041c7aa408b81163c2c7ae81e30cb2193c7af41e39e160ab470183a50b3105c6b3a803d82e23d7403d803d1eb2078c77082350caa4e2c7af423583ea09e40108dcf04f6130a010c579208602cc7e38f5f079200b4010830083c73aec13c81e30caa3d7c11a825584ae373a11ac0370165078e2bc827903ea095412b8ea11b9e08ac01582dd25260fac701403d82e201ec13c8ebb1eba07d41168ea104aa3b840fd8f5d208602cc7af9407007a380a0b8cf5d03c63c2c2cf81711eb23d740f18f0b0cc6000c75d807b03ea0b3c11a96750ab2))) (q (q (ReplayFast.packedGroup 6 0x487ca26404f8002008401d8fcf1dc2005410f8ea1044e3d6413c81f5009e3d7c1be81e6809f00ec00a80011e72089c7ac82791aae00842fc90dd201602dc7aa91cd072e189c37191a70b260ecc490403b8002355c0108e03007600f606f80d71eaa03e46e7403b9aae0054000821f1d42005c1138f5904f207d401d8f5f007a01366ab8e030072008402683c907ce3d44ae0825a807b0e74466403b800200541138f59043e3a8413c8d57004202dc2528ee100320ab47aa40198042001607c81e6800300546ab80211e1600640008005041a086c7508f59270616a4339867d1b9e3d7c7aa804f00760dac701403ba7061654329803901021004061875b0fe2082c0548171089e0e2c2f640058002006478580151aae00840028e0300664eecae2868d01fe2292002c0010032194c7858d570006008406e80051ebe09dc3d187a10ea21d5c01d8f59063a56243c78ea1002e3b04058803c807700e4010858d0cfa3d5420080cb01860e2c1c980811ea2373c1f79252800b037401c86530006008433a86731eaa3d641cb8005019500ce06a80e301d2373c79b8f548003000400c8f0b002a008407992c4800307d400c86531e1600546ab80030042380c06e803b1eb200047af868d063a0f9c13b81010f461d440198ea1002e09647608dcf01630e2c17f40338bfe164c1f3803306ee3fb41aa931f0c5a127423b819d038100067018f0b01ba00ec7ac81f50ca6000c01086751eaa0e5c0008ee1205a373cad980058ea61e9413b40019c063c2c06e803b1eb2008433a8f55072e00e40fa86530006021413b87a30f4220ac3a887570b8e56cc76080010186030426e812707fe3ef432880051195006678580151aae008400c8f59043602c407e80b927763d7c32e8b1903b622cc07180e91b9e04347aa41db836206dc51289710296135c8ff41cf9fd20082058cf0b1aae00647ac8015004203f40e78f5f01623d541cb80e90cba166c10d800304ee2e3c5b687a30f420ecc4158751100e4f2c00085650af618e48fc842916a20d845bb40b18042005407e81cf1ebe3c2c6ab80191eb2086c0ed80d501c6373c043840f016200ac11e41db9e1600840e78f5f0cba03fc46641cf85020d5207ecf0b1aae00647ac821b0006380c06e80fd1ebe166c32e831d04ee1e8c3d0882b100e073c7aa839708020b6c9e541cf8042164c1f38fe902033c2c8ef820a81fb3c2c6ab8e0301ba00647ac8015004217e42d680d30c963d543338397119a2db408a85150765034e2d680210bf219242528f0b0042082c07e82d880333c2c6ab8217002a006406981011e160054010835501e703cc1b541019e163d7c7aa865f004216342d48e03080200ec58b8fab0bd5034e010858d0076034c1f693830c5217fc16c403b8042088c16c902d1db5006668b8d1500420064111835504320cbc7f282d8803316340f181f0802b355c0108ebb002a006413f86770d0209ec33f8f5f1eaa3d64104803b1c063f3c7708101040a373a01dc0df1149006600a86531d76355c00180211e16080400c8f5900763d7c3469519104a1e8413b80e31b9e043620791de80773aec6ab80151e1600647ac82010ca6000c01086751eaa03a4286810d1c0500661008003004219cc33e8f5f03b63d5200acebb002a00640e7803b1eb104061298ea101521e3c15c403b9aae00ec0808f5504120b745638ac508822b0201dcd57041200ec70180831eaa037c1cb80cb277a1d32041c02101f2373c0418d5701ae082401d80210f8a1e4c3cc838b2b821d641f381e181860ffc23d41cf803200546ab8ebb004216340e78fcf1dc207847af81011eaa08146e782531d4207643c7802f1ea239241e9840a840b008407b9383205e02cc750802d07920f7c7a8410182020a120f0c0210b1a4e2410c87212571073e010858d0032005475d8d571c06073c7af81e11eaa081420080df007600849e787990ea61d6406580c3072602140418f511dc238cc6e741e1840a008407c8dcf01ae020c01d93cf0f321d4c3ac95b301860e2c1ff81130901073e010858d0032005480781cf1f5a589a0e7c5a31df503e61f686ea819b00843a6874f104a1f240f0856306ba0f24b134019802a3aec6ab800300423c2c1008019019a3d7ca8c81db0f363d5440481cf1eb203e42bb85932b824f2a0e7c0210b1a03e601080f901a7034c01040cd9d76005400c8d571e160084066810da4220b64086820a819b00842c680cd039e3d52065c0212a0e018c6e7801727063a8200ccd571e16080400180211c06032c7ac858d00323d7ca8c81db0f323d543a981eb0bd640d41f680d3859a521c76d40cb9e16355c100802128f61e643a982f7007b355c6e78edb2b661e3cae04019804217e47018f0b1aae163480785a30032192c7d6837f083a2f6c31240198716080401083a903d63d443a6874f003220943e48fdf0ac60d741e49030802b3aec6ab81f5007a034c13c80151eb2032c7af837d1b9e028c2618237073b196c7aa437d80420c0620780b2846f355c0108793015257041f388c48197355c01e80d3002a3d64010827903ea3aec0658f55046e0b761e48397007600843e28f070f323d443a983ef2a0e373a065d51d224e104c87588e71df500560108fcf1dc209e40fa8ebb007634541168f391d42032c7af93cf04a61e646e78753010e) (ReplayFast.packedGroup 6 0x5c2030c26b00ea031c135806119c6338449a86ef01ee219423681b519ba2a840be8a4a81ef031c03089351f4e32fc02d826b16a2038c0da8aa081c705f40a580f680c3031c1358fa701c621942368905036a05346d88061156e05bc827946480c30184639414d999a2ad46778cf102fa052c19e40e3818e241413580c716a206d46d88f8d0ee6333ca328a3c818f09ac03a80e311fe038c135814d036a219423684251f4e317c6208c5b14e616ec063414d96a2317c095852d029a3182071c8bf04d63e9c0d281c5033210cc0da8b551a12317455c87d10fa61dd441d80e2838b06947d381c5188e21942128c4b189a18d43778ad4838b06947d38b51189a312c3818c46834b3e9c84284df16a204ac0d2805b086607143bb85ce838b04ac26e87d321d21fdc8c381690da618f20d2cb510256028c0c487770fee44ac625419986f610cc2a184dd029602fc92682ed10a61b44b2741718e621cd428d86fb0c7e1864576411fac9a59c4ade8d9e821b053c080404591422aa454a8a9b1546133c0538044820f04ac4bf410189a204aca008188816f1a8405b40ff8a660484095902316ea0a3c46440fd98060be457c40f98a6608a207bc4d11f1a04aca0040f380062a12073c003112903360018a80811f000c485407997520332021cfc3091201f403c925f0086023a072c13f20ad038e0b781992aa10186482804710ba20f442f877b02de018455040dd8c2251f2069c9db13b2273c4e8830d13b627644e789cd13a613fc4e840cd93460bc44da40cb8ee61df493495a6818f05bca649550818b21fc061c9e709762552042cb39010903063188502816f422c89540b1a83a08f411983a90b5232ca043c14b02fa14b409590c7222902169db8a5a810704ac9cc911480c731248238c6480c318d421c870c80b3183c0ea404f8ade15c437f404d96ce0126095803c808b14a4b1f403d899e1a842958496807703840738d18807303946b340338256047a010c52b0f5100765508433152500662198c96802f1a844184015802a016402e89e2802b248402f888680272c244b9400d800a00340008282800b00340008d570006008400980d5002a380c00280171eaa320c07283b31b9e0fbc9ba4017801a008400980f912ed00166ab800d0026005470180d50002000c0028f55190603946e781c7038a0694043921f1f7d00161168ea11aae005470180211f9e00147704015807a0082009c013001a0004a9f4013801a00046ab80031c06004c75d82271eb200547af80171eaa196c1cb8401190a3eac64a4017802a00340098ebb044e3d6410f8ea11aae005c0fa81130099005600680131d76089c7ac821f1d42355c00b8e03007207d401085f90b5a02dc32583ff094a3b8404280151eaa0e5c03193ed0e99005600c800c802707d40098f591c0600346ab80151eaa0e5c2ce803900423f7c3c982dd0f32373c1c487531d42005c03140159c06020c00640139aae380c01c81f5001a00041168ea1002e00547aa80131ebe10049e387990ea61d6403080c502c6172a009ce030042004c00a8f551aae00341168ea1002e00842c6803903ea094c6e7962707de3d441c980cd00c50056006822d1d42008407c8dcf04a6004e8148ee0801b003478580011aae000c0098f5904362af2009c00d004216340098d151a2e0872009cd571e163aec100800100062af4006cf0b1aae0084019800d00423f3c00a80131eaa3c2c7ac86670002000c6ab8397190a0ecc4888ca1001a008400e8c950852323c1f7820a803b3d547858f590cce000c1cb8c85018e3dc49398a86802b0034010801504463f3c16c4015804216340098f55001a07d47858d5700060b3c75d4013801a000407f8320801b3c2c0008d570006008470180dd001a3d640098f550cce0e5c6508911190a04541d983ef1a76323c1bf9452802700347ac8f0b1aae380c06e81f5000600840098f5f0cba0c7413b859307ce1e843ce81cf1dc217dc04282408027034c0068f591e16355c70180dd03ea000c0108ebb26b6143419d865d1eaa3d7c0f69260801b07d47858001000600347af8013044600547aa865f16c5005601082d90bfe163476d83ed0c51004e7858e031ebe00846ab80dd0072000c75d93c7020e1e647aa87530eb207ac81480211dc2082c04283ed03c1003601085f9048a168c01085f905b209f480040019aae008400a8001001a09fc33b868104f619fc7af8f551eb20e5c00e80131f9e01247708ea104a60c046e740139ebe380c06f8401002500760008021001a19fc7ac835b1aad004e4569147116100360008015004200ec8148ee1001a0124750828501ee079a006c0011aae0084701803d004240a4770800d1aae004c1ad8f58802700ec00a8d171a2a00842c6821c801b355c00a80010076380c0068f5f003a3d6401c80131eaa0e5c1f084f50195004e01d80011aae0054701800d1ebe00747ac802101f2373c009804d015201145668ac715821164561401d807200842c6910b071640a47708085003a3d5420080cb097e0d7a00ec38b0042163407c83a91b9e3d44ad9874f04a602a4750801d03b200bc724400d8076000400a8021001a0a1201dc001002a355c0fa8279044e3d6401d804f01623d7c1be8976816309e401085f921ba402c05b82811eaa473436480e50c4e1cc46e780ef010e)) (q (ReplayFast.packedGroup 6 0x1344ec89531352273c4e689d30dde05f47c484cd090a4f643c080d10c6201b41bc841b13a10136001804d01e63204603814b1f12136c93b878315fa43a417c9490809b000c09581cf009a053c97480cd21da0be493b8a1c809b000c52d804d1801073e0018c0325d22a0a07cc00301e623245ba9641180d017602e81b30107000c4dc8061030a000c01e808301f2073c0b4c4e900c214d44b2911281f3020c09580f7034a000c0b484ab01f2023a041c061030a000c01e80830386073e5ba8c9f11920a3c64d41c390ca50741d486e28107066401e80f7034a04ac001808303121df437188610bca070c02c8c0a83872c0c17c8c0e834b000c05288f8810704ac001818901061df40a78861181e03f602c8b4280bb06640308185000600f40d98929022203f443e89cf014a49dc4e689cf10fa10fc4e984cd06b201f44b5805d210627442308d1f24fe356a07ec92903660c94030927700060d9c09580fd034a062c90e88ab05f223b20d2c003011e3004052810c82d3000c1e040fd8256000c07e81690ed21dd4235818883334bac01e417fa97e0ddc1b88d9a829b029c2184111aaf600f2060c0a9085900f606081bd007a05fc48240c1807a09b2026c17d06dd00f62a88023007a0c4c0bf8061018202fc054811116a22194085804c822314e495e81b9000625fc054812b0006034e2558c2e81830c4c190404d80c2053201ec1a5037a01c40d281bd034a1544011804d007a000c0308b5110ca14d40c884790222044c17380b115cd02fe0018b5c807b00f40958298809b1ac40d2800300c2324c0268c9f10ca11d423c8463036606e46448cab01a603040cc80be809b06940dc8003009a27620d2c17f12120184059817f0386232479181a4838705fc0e181cf007a04ac0ea41db8c5602cc049961b1bd107560dd887a839f05fc46841c3800605fc460419982960b7a0bfc19904d605fc03a81b500c236c463c81e518a50666135817f036a035403080b30332070c0e3c0a5034b01846e081a51bd9070e06a80b3038637040d28c57097629c20e1c0d51e450666030826b02fe01d40518c5500c203540598dc10332069643286d3283a408cb288de482ff0694135806102fe314c19a81b51b6254220d2c26b037609ac0bf8061034a01d45a88147141e336c09584d1014a06243bb87f70c7a12541ab81c3036a0bf20e1c12b03163334b1980e3295a33820d2c26b062631e20bfc26b037605fa0ccc0d5016606620bfc26b00ea018406a80b302fe02945a881a504d6154401189c900c20354059812b1afe0aec1a98ded1b1e37046d986d3049a47c46f28da10b1a4b020d2c6a10333029c6f6417f84d601d40308b7500c2315400b89bc829b21948118139283a37b46e091db25d903e6297828f190903de0018b5d00c301840dd81b90642000c03084eb23ee06ec6198061037614dc27590850ac210940e1842b000601840d781bb145d031eb258a6c80c3031c03040cb8bb628ba063c1bd04d503060018c98817f000c54540618a6e0184274966d0ac209ac1a98075017e030443a40bf80c209ac97380bf1f4e59b429b84e9036a01d447d84db0ac210948fb8903018e4414a3685db26822d443c187d3069a1b8ca0e88350b6a0d5c299839906f624da063c8a31136228431a86ef06f614cc308830b0a0642ec44840bf80c209ac97380c7017e016c26d853709d201d41a981b50ac210948fb966d019603dc0a580e316a250741a686e306ae43ec2da83a281ef071453e40cb80b6136c5a1814f14f205f41a6924f260214cc66f40c7a5d6018205fc53709d201d41a981b50ac247dcb368fa725d6031c21280cb029602fc6098cc1217e330a05fc17d017e4abc7ed88688197071454a40c7952233246658b43064e14cc1a6883480c309ac03091f7096a3f2429b8455036a21941df8fa700f3510c1fd927480c301844e3807900c221d203cc06104d601e403a835310ca11b4060c98d038a271203cc06104d62d4406080c701de04fc8ee80790d4205fc72d4079834a268ca2c8079026238fa063c26b018206d45a880610626272435080c712a205244e240c786a60d3c06340c1851609ac5a88061062606d44e486a1018203164ac84bb13f103067d3852d13921a8406089e112a202fc065816e81833e9c2368353018a10cc4a880bf02de1dcc3be926524d22184a08406180c2233c030826b036a01d45ce8db114f6052cac585332bdd01861358061029a03dc0cc88c7036a2194236834f29b6233429984251f4e03040be80f910ca109426e8fa70fa2230c1bd85bb28660e62060c897047e0dec9bb86110181066603a88d081ef09ac0a680f7033201d41a9886508da07145bf419981ee09ac0a6807506a6219423681b51f4e06640e2c0a304de18446d995f523cd066651d8199188d03de1358075170609ac0a681b500ea21942368fa72b4603da0a6c26b00c206d45a8814d038a36d418f85db112507161358061029a2d440da8fa7002e121426e8937124622842a1837b02fa592c043814b1f1a1b3c998414d96a205340d2d221271905360a68b51002e317a07bc0a303121ddc3bc87d30ec203da0a6cb51036a3e9c1a9834f018e05320b8ca551752021a0a6c12b014606243bb87790fa61fdc3b0912b01ef31d421c8c5d10d202fc54a40c78a6e3e9c842846d096e) (ReplayFast.packedGroup 6 0x11618a8041819a01040258045019600f47e689c703722e04b198904808303340228041036a29ea025c0450082012c5a880cb007a030403692e700aa3122060c0cd008a01040258b51036a032c6d8805501da2a4a022c04100962d4418980cb007a018402a8045037602a47e6898d13020c5c4c240678152272435080671106277c21f80c080cf0c5cb19887e808b01140be806d22522dc2025c0410626019c01e4045836a3f340de848f02c61b3405480330089010601e806106321bd48d1804116a20c6401e91a301a2032c05485311f9a000c232819502fa012c27581b91b2e10940c787790fba30ccb1985091f6103460658003007a01840b183190dea468c025804103662d4447c8003066e30ba065c0cb007a01849738c528197032c07b80d316a2034403081bb1379034e07b803d01961c04033c06110ca137c29a819123be0d4c1a7806681a306d403086a12c9629c2066d2e70079032e07b806106262de2047d07d14bd02161378f1c808b25844508a95156a016c0224071a372552a037d38b09a5019e033873309a63f8c37e862d0119019e33a938b01190176350933880ab4474288803d08e6139c1a9834f0e621fec26085d72951012e37a8539232612dc8e894bd0c7e583402a404189be0baa01ec28b00ce012c0de81bb008200f4030805d16a246840378e65095501be033804b037a06ec020806113e2032c498406780de012c1a78353037a01040388067007a13a403080b323420214315808f18ee51dc3098dd3220a51b2047c8a31572185499d8ab2810b55ec626406f80de0106020828a80db05f40764041809600f402e8b5100820214036806709d206ec0de80a9011e05f4a7d8773199e3e2406680ed10f5033688288ee811f225c2518870810b0184036804b037a23f2036c28b011e03340be91990ef21f74036843f014a0214038803d0096018402e8b5106b20cdc1ee81bb01250336047806d010a0a2c0258353037603540388067007a018402e80b30c562d44a3b833712bd023e0368041007a03345a88169051501b6042804100e200f427480d1014a01b40688085008201c4033808e81a30214020807100ce018465b8a8f197605f43778a4a80db05f4b1591050a6201b460a408f8a622a441478a94810b03440428041007a012c0dd80d302fa58ccb15808f087e0354274910524ee26bc03e896708c252ea069c04b0376019c4a8808f81a2021401e8337011d0346145804b03760214052804100ce00f4274805d16a226ec268812b03121ddc874910524ee03449748bf081a329749048a1e810b021401e808f019b012c0dd8061137a032e033806100b6038c53840858082012c030808503762772042c04100c2019c547803d09d20214047c92916a102169749105182101c603a804a80830104088804b037a01840dd807503b50106020804b00ea01c40de8061010a241c02c80ff10be1deca0540858082044402581bd120501060258071022206f401e84e900c2029404794b11f5e583c1bf845b0a6a02e4042937316a204ac0c487770ef21fdc3b083ab06ae52ac1d7805300821794075938507a235ea047c0710a62023c1478071009601d40338a7d2c66317a05fc0b30c5651da047c071014a012c03a85310222019c01e84e9011e02fc882806c817f019c0888a78811f337cb198ab0810b4b6ca95408382fa1052038c03d00e2020c02e828a8107012c01e8b51022206f403384e900c223f409586ef220a38ec54c92e9168501c6025807500c23152037c06116f5019e0da804a809b024c6f4404b800630fc145803d009a41bc037810b0372019c025800300c24bac02e8339010a05fc03880a91ba204ec0be94fb0ee6333c7c491b3135101c600189cf039e2dd2037c04b007a01340df928b00de012c03380f7000601c407388d91192023c0be909a80e301bc03380f7000630d400182af0262062c617406f807a012c03380f700060184975805d0dc60ce404280f90166437c2358dd102760d640be808f2c563002033c04b009a14e495e91a3000600f403092eb0dc60ce404280b30bca11aca0682891b51012e01e80670516018402e81af03664bac235806f000630d4001804b0256034a037c003121a273c5ba8c7f1806016c0864067807a013414585392962468c0d981af00060184975805d028e11ac05f8c350642000c025812b09a206243bb877921d21fdc3ee83ab06ae019c602814f241204048f78afa80cf000c1de94a318710136026807080bb070c0b4404d851601340dc803d033201340d7805d00c206140ba81a500ce020c036c17d031e1dcc3be8ccf10c23e2407e406780062a2c44a828f150d0176a788061037255ec07c805d00de020c377817d090a151400180cb0d720554193962b1f12023c3c08783099a01b40338765121e0eec1bc819e8197000c4768c01014a58cc1ac843f180a1184099408382fa000c48a962b181d01762428545030a000c4868c7f1926300c54184cd0dde1ae47c4815502fa0c9c0688781080a0de43e78271191901360cc8003007a018402e804d010627644a989a9139e27548818058810700f40cc805d009a020c00180cb01e605a4066417580062a0c0be817481e7000c95e8535019b03cc64f90bf180d032e0cc805d00060214065404d800613a403091932322143c0df84792af6)))) (q (q (q (ReplayFast.packedGroup 6 0x4d0c866403d807a01144e3403d807a011463c88cf015200445c884431f0620443ba87d9233214147584045807a0114483801112020136a728be1102101165ac861500aa110c72f404389c20d9201ec04310f6010c01e89bd138e01140088353069e070403380611392149ca72880f10221f8c3ba94eb137626fc28295fb284202e40264043807a015c47e8353069e018402189050a4e241c47d87fb0c3e005c3b58b5111520da40bc4057807a01545a6801106a60d3c0e0806116ae149c051805718961124435805b1022204c40d877521d21d8c91b933f02be2ff2033c64317ba49aa030c7190ff5015e051803329ca2d44408853b0eea062409084a106d21fea02ac01116a5012e4fd88110eea423431740458022270a021c011119501066a48167220e1b5201ec01103820d3c0208045008600f44e489070c16028c137804b0a4e135c226966318f202e4782804d8c623672025c0111725010e0228c74807b2724483801103820d4c051826f007a149c26b844d2cc6155463c80b9102659c44008f1d00862ff201ec26f002207041a98ceb007a3bfc17d8c272a96047c81e8d9f2ce2191c20b851100ae0db4949403d802200f41cd82fb184d011602080450096240c5cb860b0a660134a7288110eea4234adc94ea80970d4c025887b04de0d4c00881c51e2e11344c3404b91ce012c482860b0022005c5a890d30a76232ca72881110261dd484687d321d2556c38288fb1a924592025c26f00960fb402a8061089a3c5a030c0111721015600b8eff16a2434ca4e95b4809709bc7484045808201144e28041008a00440e0834f06a6012c4818c73013614cc0198b5121a614ec02694e51022204c3ba87d321d253ac0c48c470a0e0484a27404d802231aa025c03d16862e5c17d806f18c501161a98045009621ea022c0450c220d4c38f804b1e3a09a44828f49069e3dac00881c1032a0d0414e80b705f62d4419590d30f6a068c3048d6102ce395c15d8f790b123a9a022c611069e0d4c78e8de9049e01bc775404198aa0104628404385f648e48cd4041802207041a9862b016600f430885b3125a2204a3888f0807b552c70592428023033413581bd04d601d413581bb007a09ac0da80610a920114244886509be14d41a7801101de1cccb2d83a100821034add851e80830e8424483c70a3e046c9b14011807a09ac022834f056e0154432835308b6010429a80610322152426f8043016201c400880b3009a2d0c054804110ca09ac1a9853500c20644058862b056e0d3c6dc85ef1b120b1c6de8dbf1b0a4ed4256405580220184135804106a606d402a8db1120a466405f8773155e0f1466e40558082011403080b3002201340e38902809b004405480110c26018405980410c5637a2008c06104d602cc020862b008a14d40c8835309be21940da8549009a004422d8043016217bc02a8cd719722c44b0c8de70b7e378a02ac04100c22c1c03389eb110201544f7406780c209ac05980410c5614d40c8835300ce24ac49788af061e0372033c061016601040338b0f01460c3c6de406780c209ac059835300aa07341378dac80ab09ac1a9886500820712026c62b11322a6c54c804b8c220212008c04100c209ac315804506a62194212804b002227ac44080930109012e4968cd708563342008c03d008209ac1a782b700c202cc29a886508fa00d4008862b03220d4c025892b125e23c417d80dc809701040308c5104d60d4c4328425008201840e2842b19a50046aa591dd0d920b94170851b0a3a00449c595bd0131011601e826b036a01040308b51008a03bc09f91dd009a012c02a806b12f1015606080ca809704fc17e804b129a25844af887102620272025c04b156a294c83e8a66809b01540478bd719b60f544f6404596a201840688045009a01b4033404d80c20104059804c80db051c036812b010602e47d78b71002e2dba022c0d100c209ac05980410c5606d4022806712c205344384067808209ac0da8b5114f2034403080b30c560d4ca3b80a9114200cc44f404581a20104030862b16a201140698067138d034e030804108fa05f40598b511f1a1ddc3fb8e47075501160688061016601043158045009b18ac054804c808b139c0be806101662d4401e85db0256038c7c6831f00a61dcc3bb87f707560d5c06987310e6612f426083b10aba09ac2a4939106a6023405482bb0089034e0be854716a2121403081470dda1edc1e583cd1bd103461358b5100c206d4538817d137a038c7c680530eee1fdc1d5835701a252ac07340d184d62d440308041036a034453889bd02fa3e343bb87f707560d5c0718053028e04ac04180e501a6109449980df076624b449788f10b6a0cca073c17d02563e343bb90e90fee0eac073893b225224b2073c14b21f62daa072c26b007a4774288832f00c201040da8b5101a229c4059862b01ca11f4499856106a651bc06982b51ae903962738561084a034c440842b13d1034e0be8f8d0eee1fdc069892d225624ba069c17d0856028c6698fbb19a103464f58cd9002e335a047ca4912ae023c54d40c1a32a0302025c12b00960e3c71f4055899e034402a89992c7227ba068ca490096255a065c0872c962e9c1778b30818305f48948170808b33ec6b74041808a01d4020831a80ab05f48ca912917b1012e0b1848f01c9) (ReplayFast.packedGroup 6 0x561c93b86e315760f8c0fb408f8a4a3e2c40887750b9242345f095730c1625f4aa080a714e101ae01e80210146027c63d803329ca023c0428b511026315c28387d321d214ec869906d00d6313204fc0a30a4a027c5ff814f24ee1b8c57a85df05f23e04626409fa5fe561c6268c69272e2072018c03100422d6a01fd27715e900c60018b49035a02fc01e80310a4a25f424c880f10224294846957316ae485c318860b0932204c40083530d0e16d48cd8b36806306c405f80310182149424c8811211a55cc30586ef09ae02c45f08353065a057c5ab88bf169a021401f805702f6027c94981a881830cb40af81b1017e00c4377852510f6271c047808520da01844de817b0c1600fc02b81a906a64a4c04f40bf806200f45a492770dc617542ef81b1004e412435784e307c6455c29280bf09ae12648538811063e1dd484688172ae606a43058353013e4a4c0148160817f21ec4dd80cb27022072018c031017e0c645a881ad09961bbc7c580b110221a841794031817e1bbc0d88c3b006241b205fc0bf035a2d2205fc0bf007a0c645a885251f16204440d87750b9242343b192770dc655cc2ef860b00fa0304065812b075606241ab809b1e46028c1fb88a911f623ac2128fd0819725a443d86b7137503063ba832d06a648bc5f082b505ce027c575896901360d340c440bf83620c62053c12b075606241ab83d6813f4e4c8f88ed523cd026602a902923e23b8c9c9405585260c14204403d807a0152038c0031961019e9e98bfc807b2d645aa803d00e202643779587017d00f60018099013e1bbc292803d00ce012c0db8904807b026404f8b6501321bbc292806120da183c018803d1861027e377852500ce02744e340998132008463b40998006008404f80a7011b026404640a780422da204fc09f16d2012c05b409f8a4a272c63d84990c222044409801700c21dd48468be10fa643a45a891650e0a315c869853b1a923132038c003004201c45a480a7011a027c5958a78813f1bbc04f8027017f03345a8409f813e02744d3409f808e215442f8ccf21963e240a9408d8a4a31dc53f817d0096027c4848c57011a06dc4e540a781322d540d6804710be432c24c897c8133149463b8611009624240d589cb093220443ba908d17c21c2462b834d22c902360be935710221dd47c6928502420d22038c5250042023405380bf0dde03040388067168501c601080bf0182135403893d314f101c601080bf018202649898951036e01c2060cbfb217e29ea05fcc770132012c4e580b7836e2422053c08d004230fc37780a717de13549e98a6c814f303454483271f3d0236010808d16aa149404c80a70dde019c5ab40a7835a272a04cc099013b12647d9804681332ffc63d86b305f6450424c91d516a220446268be121a6315a046cc39004214945b486ef0c2201845b2403d8a7603ea010c00316920084425803c80e329e4449804b14f900f65a4803d00e202344be904b16a2472c18f85db1459023619891ca80e302645a4803d013a1fcc19791dd0dfa146caa586e30b46400491a80710c960ad48bf87ad096a4eec046841c813b2d2401e904b16a2026405b80c112fa412c5a8809d15e62ff40538a7c813b412c5a88abb019618c404e80bf0c8a034430882691422479a068cb43014e29e2066c5210c2255747c540bf8d7a004405f834f0e61032e1a795c88183004457789c317f2029c53b40bf8ba21dba04ec521099615544088775017e0274aa08a7c813b2aec134809c817f550453c40b7969200f404c833100de02dc05f408d80220d4c0e0810b011902de1a981b10662572435e93450a3a146c288917f0dc6455c27690011ff215cc0d4808d0b1e104c05b40bf8662572435e93450dfa192c2d186e2816f0fcc05940b18a4a3662054c48909c6393a053c2f9010d027e30880a9088248ca04ed2bf1f2a19b204cc055063200f48258b5124ee1b8c2e985dd013225f45ac852126ae204484687752a8229e430b914481331af486d93448127431c0b640639f1621ac031408fa9ca20443ec85250c2a029c221928700c100865ac802116ad01760908137250a05145a8404b8a66012a010c03d00ba00840d88a2c804300440d6889314ee028c02694e5010a29c440885070eea42340c4802102421fd45a840858a663a94a72405d807a02140db865302fa14cc008805d011e203440887750335023e0be890117f205bc0aa8773199e453c0cb92af063e02e40ab87c718b101761e191dd2a9648d415a829106a6144431d885716a21a84738861f01660172042c03d036e05f4299803d010a20344088775211a2f84a75890311fa18440368704810b00f4008890118d62fdc0a48c4f00db03ec350853b16a100fe350803f16a101ae02d8449068900f601e897c80cf1844030d55d29c900f601e8b5880af0aec15a8192807b00f402a806116ae09fc00b8b5129ca20445f0834f0362015c5388471008b01143fd406196ae005c5a88353069e06c402b94e5102643a43e9881117c242343ba8a7914e21844aad90d30a761c148b28d4914dd015ea72881321d220044088be1211a1dd440787af002e2d4426b853302fa052c8ff9285031e0484093809f00ae1c243768731096e1b2486b811717e5015e04d860b04ba097c9c98eff2b6a059c9f98d4a808b14ec30f83691f46)) (q (ReplayFast.packedGroup 6 0x42c24c88110eea04a42e7410b9002057c196854f120a24244818c2b060e1ac4aa98b51221e22a4244853d11f609cc86984e11fe646b49b1871b030610f2054c2d904ce3b6a04dc15f065a1b041748075163a4b3c38a86e30b72441202ccb5912fa001402c8b230f622d5a02cc05912fa126440990e909ae0014086809b177a4b34184810b17fd026e4be8499102643a4408908d0eea135c07c852701f604a496683092ae6594c0c48b510c16026c0548bf30a761d04869845706ae2fc4a2e924717e9043607c8005117625f424c881321d2135c07c92cd061223ac085c0a916a101664be8499102643a426b8005021a03ec09492cd00b231d45a187b106120cb40af965318e62d440858c5080b325f424c881321d2135c07d92cd021a001402c8bff18fa0cb40af87b106122fdc63d8b510216315a02ccb5912fa067407d87b116ae03ec4be830916a21264408908d00b2204c87484d7259a00142718b37169a057c1a195e48223126440885c922562ee2086c97d0932204c8748811211a135c07c800511764b344818909120e23ac89e830900b20cb40af890516a223f4085d5e509c60d0a07fd61b1b9d02a60af832d0a9e138c360965701520ba207ec5272c8e26f407e88110eea58040c640fd89c6563c4358437137605444df40fb800a2c8a07cc1b104d503ce079897c81ef126440990e909ae4b345fd87b117f903ce002965d166d0016002826a80bb1bd4938871721921b8a01ed3ff059900160188005007a09ec5ef404385221b1201ec005007a0174021803116b21c5402bc67f074d012e6f28dc10da637b2021c19d000a00f4066827f008600c42a880a30d260002021c27f119e0344468403d800a00f40ce827b019900f600280310aa2010c0d8833106aa00f40258499102643a402b80f301ee1db42e68ad881ef2fecab58af081e7572433c86e280af22a4af688ea80973ce40008f4d27be07ec75d4043808625f424c881321d2460c55d956b166d010e002897d0aa2012c0d888bf0932204c8748801102217240af82c509ae153c0ca852700062d5c55d8b5b0ed644ac358830f25f2578c5a58b510db21b74090832909c2122434f86990b6e1ed41c080a70086208414885f30ae9012e01892ff036203ca002c00516a900f61988d9f2ad259c2002c005230611341988db513f6204c40d90e90ec6015c01e804b014609bc078805b01ee028c06a8bfd18960bec92b8b5121a6490207bc81b0ec621a405c9670807b00148c1803d066236d463c804b2305015e1988db500ad00f619880310d7a412c9a2835516a2147413184cb007a02e441140698932135c359806881e701f400040699026200417d919b0b6a01a2002c551000903b6044825481d700c49d140e7806245ea072c03102b503762138fec81a700c4a2b40d180624b3a066c03106a9032e24e81ca81831aec82440bf80224672058c0310581029e01882be813f00c415e409d80620c6a04cc0310629023e0188bd080db004494b406b8062345a034c0312559018e0189008802f005c15f406180620b0a01ac0170585008624c881321d21f4c40088110b92203c26b8541088e16ec8878165004100165aa800512fa06c40308b5b00c61b3401a4061833a126440a883d006201845cf88d30dc650c4226874706a901860ce8499102a20f40188b570dc650c41aa85b50432182c131866b0ce218d403040638932204c87488bf166e40dc0b69257169604843d38b50806b067424c881b0ec620443ba852702be2d5c3589553117e2aec051826f089a3e1407880b900b606a45a5851302f601a4aff83b9006a2d42030c441089a111c46288c708a6230a02ec03117bd0016002805d036226241318031001a1264029881321d2018c5a1848700c231ca031c0311639017613781b111a621d404e88d0800b00c40d8805d00c62d0c78580050509018e0d8805d00c600c458e8285001a3ce4118821080bb06c402e4005800a3ce4526822505963aea031c1b100c301744c48c75093220443ba8be1119a028c0c4834d18a1017602e8b5909322044846804b008e242202ec87500af012c4e4403d8a4e028c22696628063000c00b831316910086242812b07561ffc1c6816a802f2d640088b530006008402e8b69004200c402e8a7f002e05f401e8c7b010a02da01ec0210062017453f817d002e00f40138c6900ae24241a980a3282a10dc212844918c231341b981f32145015e0db8016807f000c546401780ba00c401089cb14fe005c1a09272802f0174010803114fe00fc63d94e5102643a440887750296149401e8c3f00d6242413f817d002e56dc8bc8be1031e2d4405c831f18ae026c238811500a6121c5ff8057013100fe02e8021006229fc29284d7007a008401f8bff24ee1b8c57a85df05f23134b35843b069a315a01fd58725fe31a462680e300be00fa02ec08f0062018418c809f0dde05f402e9509036e01b403184bb20da2412036c8fd010a314a031c06d120a05bc7da8062813f009c5a890a922b10186377806114f6009c5a884cb28262964994935280c31494030906d0c2a01b4538408f8062023c00881c0811f00c4047803d063225f424c88110eea2f8404f8a7102fa09d204fc27f08e2149424c8811211a55cc305880f214a1a2c318921716ad023e018803d063209fc0478b5109c6) (ReplayFast.packedGroup 6 0x865aa8021008f434c5a540218a4e154c408908d008e2d6200dc01b16a2008408c401b96a2132c00d805900ba00c406a810d02fa46745a68443014a55345a780b3169a378422e94891cee2d2a02ecb510042046400d8b51099604343878b5516a2006c02c810d02fa017c089802100ba2d6a02fd1cd1b6a0c7c040405d824a048426585270aae20443ba817d0142206c3b188131002203c14e871f213a017c5ab81590d6211340b185270006028c13780f901e202f405d80530e763efc3d98b4b01e60c44886402196a20084979805916a2006c0109131053a044c8c2922b0dc61afc35d80f7016a29c42c88e6c8043008402c805d1645008604e805916a203dc08980630996504c010406380621b8ca099185014e4b7419f86bb06aa4e8403141138aa203dc00d811181aa0702053d413067e029a04ec01b01aa03dc2a8809d02c6070204ec059013a03dc425805d1299027604e80590036035407b833f0aa207040b1918502221aec52293a10dc600c41aa92dd00c5044619f894b148a029e27880310dc61b94053835525ba1aec1a3409d8036035407b809d02c6009204ed413129501665ac80590219020685b8b3680bf39ac5ad405996a2006c26585270aae20443ba816e804b15440e04021966a4f4c590401b96a2132c00d805f00b2020407791dd013a046c0128db5120a235c475831f0041027602c8081117e3a3418f80ef23ba06dc089405980362d44040811700be016401289051f3a235a02ccf8b102205f42658059013a1c1c0888bbc822f006c0408b5100be03dc2a88117121204dc0e0411781022d4400d805f004a07fc00d8b5100be3e2c4088775010205f43838bbd026e55044c94111a11a149c35090548103006c5a8805f117e09fc0db80cd063e45e44be405f81ee224c0128a7d00be29fc0888a4501de04c435491dd19ca29643fe874b2c7a0202088c0f700be29fc0128a7d04fe034c52c811114f61a847c78080822303dc02f8a7f04fe034c52c884b12a204ac93b91231435017e07b802514fa017c53d86a123f202060db895080bf03dc0128a7d09964b64522827f036e03344a8831f29b24d4c0959277214e204c52c8a1b096243a497f816b00be29ba010c1550d4e41d200dc08116a2006c08b8021025205f408881331b6a0c7c85b8ba31f3a2fea099cb510036045c04080210252046e0be80590e0e2c8a088cb51022e006c0408021025205f48e680590e0e06dc46b402181ee04448e68db5063e0084522895124c629ea088c11b02fa044402cc0591775044638381111325046e07b8d32822f020400d80ef1d1a477418f884b02272d4409f811b004305f4010401b822e02045a8813302fa006c8e68db5063e00868bc90b7134d006e089813316a23e2c40885c90036271463a912b18e5006e5a8829d02763e2c4098c791392008400d413b96a23e2c40885c912fa44ac5ab4113826600c404080f70aa201740e08b511f16204484687750276044c69f413b96a205f42a890650002269c08792c3216d044e19791dd06aa1444376851b0dfa044c084950b2ab60fe47aa844118a904ce5a880f71f16204c874808112a204ac0998a7b2c0605b453e91cd14b104ce5a880f712a204ac53c8f8b102242343ba805d14fa03ee8b2955a80bb00c402e408196a203ec040811996ae3e74591408181022d6a00dcf8b102643a440885c90eea203c667817d099604ac8fc814b240257fc1d5816d0846006a010c5bb23f20084367918a81032d5408b8b5101f604345ab829d02660e2c08c401b8d3605acb028081003656ca08ccf8b101e132c9e9881321d220442e48775199e05f4293897d025647e40a5920110a257fc1d5869b02d6581404084450037006c3a687710e720a3408c413396a203ec5ab86b112fa00845a5411f81ee290207dcb5101f6047c099813725e62ef209bcb5109964f4c1324133823e04a607b8127836e224a08fc0fb16a204fc08d8f8b10221dd4aa0897c823703dc7c588110b922544522812b248a29f403a8e4881f703ec08bc1b7117d043607b8a2c81f700c45a880f701f61b8c96e8f8b101e333c0868a7f139645e418f9561015a018c08ac323068d04365a880f71f16205441e88110b9200c45ed94310c161b8c2da897d07560454449810d022e169429f8459096a1c5c254841a822f0d5c0188bdb055613b41bf845f2d0a482a08ac0f722f20c7c056932a821b29e45398435222103ee5ac808d16a23e2c408908d0eea03dc0238d4081f311343f740f7800600145a440f38a4e11241a5881c813b31e45dc83350fa9026e4fd8cc680b304c484086a718f100160d6826b000a01641988e8d21d603bc4be809b23ba03da04dc97d0932204c874800500b20cc407780f901e6477445d809d258a026a04ec05921d60272079c005176e00144be805906623a3424c80f3021a048487580f911ae03ec5a880ef0aa2113408a8331268a1ccc9b384c50216144c0d4934b1e5a3d9c9558f42822b00144be805906623a34086812101de14ec0859344821b204c8748bb902da2e8a085c4b721a903ee24c881321d247e4088930f24ae2fb2079c0051df2016602c80f281372b3cab58ba280b3016404d80fb12fa0cb407c8005093220443ba8075258a04a4b1b85cf28b622a204dc0f912fa03ec02c809b0a4e001424c881300ea))) (q (q (ReplayFast.packedGroup 6 0x2fc021806f01aa033c29b846d17064474702843316e101be06a84c6808714dcb36846d002221942b08fa709d6010cac08b510a56262c0378a930256020a037d58101aa033c02d84b31542028c0a581008087035429b846d0ac213ac7d380cf003a010c0198ef30d42381406284330185010e2368865019a2d4200ec003003900cea5a894a803b4214275966d0066262c01980432cda233c0198043210a13ac29b911d1f9a59b42368011003a321c64b805b0866028c6e281a31aa900760218537223a3f34b36846d00223bcc0da80cf2b0214b40958083003a37f2019c46d10ca14dc88e8fcd017e2d44037812b012600cc0da80c7019b1a8406640c796e22e0c9278a3e8067024c051806f08da21945a880bf00662d9a049c06f08da21945a88043017e23e4095852d1f9a06d404988a129f2020a049c6a12c96224a037c043210a13ac43a908509d625fc84284eb036a252c84284eb1f9a02fca5a898d1f9a010c0da80cf08da21945a880110d423802021c0bf0a6e447484284b709d606f40d9801108da2194001966d16a2039c06389d9151646545e6817d025614b425c85db010e024c18f91a7181e1cd4037804303be400423395d0818f25fc35080c681cf59b400181bd16c903967bf92de81a3004471c403b9e0e07ba01cc0391abe00ec0688d24817b34ac69184911a5100e605e803881bf108420f84b525a500ee01d92131abd036e6d082511bd100ee909803a81a71a5437f40d181c2036c68d40bd81be02f201ccdf701d200e2066c12b0c7a3ee42e740cb81ca00c415740bda42637dc06b8daa801b0034a0d8f0a8177165480640b78cce3d6205acdb91afe0aa46f640ad9a0634141268cfc814f34846ec8d911e0e379203ac0a70f1e02d42ca81d9005e0984003938300ea2d4412580a4814f02d42ca81d90f1e00bc13080a701ce4fc49c1807516a202b405b8511017606ec0de80bd223a02fc33f80ca8027005400940cb811658648d384f71a9d02f605d81bd050902ee05a859527e201d400040b780ea02d42ca93f1004a0002056c35101a21b8c0568114816b01d438a40a780ea58da052c7110dbe022c1278e1b09223b5a04dc6df011609747228f4f09223d6a011c29d004501fe69c807f049e37b4b448dd880ff3bb471084911dcd007e2c5801f04260e443c8857e80bb079c750403d80ea0172012c0112185008607580e72bce076200dc3ed251100160108025000a006c13c81b700ea0d5418f897d22f228b200dc551000a070401080750042006c065849d16460b5c24e8b88804b001405280250042006c2a8853d0002043c081803d0151009601280a500361394010849d0a7a01fc0ac84890aa2026c55d40a580ea0082050d581119d027612b8ec88137000468b903b2bd502362c88cbc810b442414a408193fa2c8a031c06311a501a688480ea80c751ac446405f80c2047404f405d802200845a94059810e228a026c01b0045011e6b28d5d092234c2022c3cf116d010614b90bc804f2b4456b8be70b7e2f4a010cb59004e00845a6804d16ad009e00d904b16b2006c271802101ee018c0138041008a29c42918126808b008403180270082006c271804518ae148c05b404582fa03dc29386ef265641da020c05f02fa01a402c8044804f006c013801b00c6138c010804124ee030437180eb0baa177c7f6849f02720762020c063004203dc293804114e229fc52c895114f21bbc35c84d708824cac990404180c605f402290ef16b603dc995402196b2006c29d805d008e03bc010810d008202048ee8b2316ae2034351913b24de203c408910129ea2fd4090810b25050206086817d008e2c8c02c8021021a010400d853b12fa5874090928521a61dd4408809b2b2901765ac8021021a010402e808102fa021463d4081804244f45ab402181022d64010801b021a05f4023804100c601a402c80fd231a1d0493b8797016901a61ec8bbc80bb2c8c023c047003614ec42b40478aa203dc0888040808b272c85f89a68083017426a80452b2a20443ba804100361394942812121ad0116094804196b225f402e80410f62011c591810d22f20c7c406881321d2006c018804511d6434c24392c505a901168bc831f003611c4022827f22f2006c07b8527011a1dac55d806926562ffa046ca352626434c5f84067861e2aea023c05d12fa06044be805d0082043445f8031101a203c66792010172006c13f90d301a62d2c5ad817d101a20448468775101e429490b8631259211c42938b4f085e019a020c08d12fa017400d8047101a204c87487d310221dd4942801b0a76149c0208b54811b017407b895114fa006c86980f714f2203440990e90fa6006c29d852714de01044068811211a1dd407d4041888e16ec8e984d50081017602e8b570103412c00d405f81ee254452292e314b1017602e805f16ad019e0c7957304ba3c0a02fc05f016e017c08f817d18fa24244e5827f22f2016418f80cd1779017e00d84e301ee017c0db8907112642fc88288ea80bf006c02f80811392135cac38066810305f429386ef21ca41dc18f808104fe22fa040c0cd00c62e8c02c89a680c7561c00d405f8036138c07b889314fa254413f84d70932204c874805f148a58f48828a5880bf561c066952d14b101765ab80218042023463e40218042006a02cd1c90931) (ReplayFast.packedGroup 6 0x6ec0de80b3036a4b9c2ae804b050a00d47e6911d2c32033c050807d00263462025c011037a02cc973822d074e58646e7403b96463f8417189c7027e04b46b9402780220076075801d1645002e0de8011001615ac12281b525ce009c02581bb0e6203bc02c85910b2e074c03780b3074e586401d8fcd019e02846b4403b8096002c2b58245004e1cc401d80ef00b2074c142406f80223e9c05781a31aae0e9c009405980225742025c3510077009c008800b0ad609142b6854d06aa39e41508083065e06ec96f8597001e0a6c059806d283a005c29b80ef1efd009e814800b0042536c7d38015037616342ca859325ce004401d82cd1d3601ec00783ed05a6009a01dc00b0b2a0084a6d8537037606d401d80210a9a003c1f2804b01da543428f806101dd00ee0108537002a002c311856b0ad20d4439a864b08aa01ba005c1bd0016005405981b51f9a033c97380350142005400896191ad1002e01d911906a2002a019c03310e9002e01d853925ce0044a2f80211f4e3ffc0de91d1205247340dd86f5036a1534005805925be0b3202cd337015a01ca005c00b034e479411d8075015a57a4166403b80221534047803b037a0d5419781bb00b24e2c39682a1010601e405985371efd0166008872f09b2144437d80ef054201e4059800f0536029c00bd395002d00ee04a808b283601647d38537037606d49738011011a028c37d90db01324a942d681bd1afa4b7c01d80a789be21941f490cc80770f247f58b51272a0e9c05080bd1bf600ec6f940a386a21cc204cc059011e0044234846f1b9e130c04c80a311a102660089558812b0d4439a408ba40e023c008808b1d95023e313900d0dfa1cba045c0591f4e06ec1a887310e6a1bec86d9405037a16b414281a30471021e9528d7d126602846b54059802206f40598f231b9d00e62ae803880ab015468a803123ad015e67a95351a09015602a803d091a12241648b50807b00f404c405580623452025cd150196023c15840218042021c81480bf06a600940de8f22804b000417a8f46804300f4010808700ad00860438055004a0d4c13d809500ea4b1c09a867f0f1e1a0403381d7009600840028b9101163bca012c0550c5601d401280bf045a1b8a012c03d2052021c01283510599009604a862b206a46b4012862b1b6a2d5404a86290bfa015481a91ad00ea498401e80870162030c05f82f5043e09e41ca8deb1bca2d5432d8dd71b8236446f082cb08fe0ed4053805901720ff4a398b408187371c32e8dca817f021c814803d059902c681a80550bd2018e01e835480b3232c00280f700c50156814808700b2021c8148054812b1654814808700aa1654814808700b30d4c02c409380e2017c08e8a02810f021c08180b2810f00f405981bd000101ce0769018804f01cca8691c300c20ecc013407180c201c2039c29d217a405c71c40719c722c8a037c8e70bf23bec1df950a80a312d425c805080cf16548b640658a92122429a804280bb161c80995d080b7004429c8072809317fc2ca862c806b00d40248011037a00540598057a0520b32024c011037a005405982a102ba06ec0de80150166004425780dd283a2d44150809b272a090a01ac1bd002a02cc0dd86cd002209ec02d86830cfe2194779871500ae012471390df006a16440ec81fd005e022c12b8234806b1b3471380111d96091c9ca803501a22c8a02dc011074d016602e8da080af0e9c33f8f5c8093004402b8473037a0054059801100b201247ae4059854212bc345868f0c0a178c2eb81fc809306f400a80b3002209ec0248dbb04ae097c76793ff1d1501260de8015016606ec00880ff04f6019a021c0970c0e025201fc38708c2033a016c2d92cea4adc166401d853a2e2200cc20306750056001802d02c6006429b966d08da004401f801d1226447477981b5113e176c071831f002a4b1445a401d88da00b400e804300923bca021c03f003202fc483403f837a02fc0018b6701ce0074016963500922d4200ec00300320074b368043007e25140de8cae8087006400e80bf128e06f4038403f800600b400e803f008606f4582853300b206cc5464059861e137429b966b010e04845a8904709be0e7c6454043807e000c0168019003a11b448b88b91de606d41878058807f000c0168019003a11b4008803f122e3bcc0da827b0d420194451403f805a00740de81b3007e05f4894963516a100b602180030059010e00c801d0a6e59b423680bf002206f40dd9085223a3bcc4458889110e132443f852b0d421bbc35891b50246170418f92c510e500b600c840312fd006602180bf036a0b442368865005a024c05882631f4e010cb3681b5035e01bc0018b5112fe028c02d812b019a0064564406f80de000c5a880cd139902c67e484b52109024e2368043035e00b47d3801101aa03640d182068107340c68282511a2100b60218083034258d401681b5035e004406a92932b7e000c09e80a316a2041c6bb40838086068401680d51b0d01e615092df1cf100b623688650086032423683bf0c8206d406a8537002201e404192df243e00b4097848b226e1a5405882a5055d020e1df853708da00448e283f504960d8c7f5932d0cee114203cc3bf0a6e11b49498fa724e9010e06a853708da010c1df8fa7210a219425a80791f9101be0018c868087)) (q (ReplayFast.packedGroup 6 0x12006c003050a002e0008015006a58640598018800b091c00b40038002002c001802b000a00440e981bb036a4a4c96f80b3001e3e9c00a939516a2068c1ba8b55001a0fb400d8451005a00cc709838302ce011a006c0030016156402c4003801a0d44001400b86a20032001c0050002000c8148024800b002c0004003802e025c002854900b6010c2ae81b500062d54280804127e6007c01c803111a1007e04883868007005c3478003007e4fcc01c400f853e5072006c0010a92004403181d303a20154116822b04f6087c5aa800f001a501c9c5902900ca010c038805b0a6e15740e6837701be01bc1d98932801b003c00081b5001a033ca1d801f0042013200fc53723ee11541df84df24e90036007800d0106006406b88be803702ec3269007070a186a007c055000206d40dd800b002215241fd800f01da02cc29b806d006e1be48d6813d003e0fb400d803b011d007e00080110df22d447d3800b16aa06d40dd8e550c9a009c045801f1ac638240b38032803f2d540958033003e19547034037800214dc0058b550a920edc038804f0ab6114426382b31c1100c60388b54805b00f40254029807a026a012c03d0599007e01e8dfe803300f46e7400d807a380a002c03d00ad000601e8005000259d4809807c8003001400c800d007a0134015902f281e02340008e031eb20414115857900f60a1403c86531e720e9c0a18eba801b00f400c8cf904c64ffc0e9827b0019006601e805d000b40a401e80191a2a345c000829d004200b4012810522ce0bd41f8800501123dfc2fd80ef01a642f200cc029003240a401e80210792000468b8d15004a04148b382f507de0fb41f880891d423d4402985fb1e72007c7ac867f219d0066814803d0062008416682d9270600ac1f683fb00023c2c7018f591eaa088400c4031807a00dc01882d8806f00f48168edb00634fcc0004019807a0d0400c4029807a00a4010853f015201d4311803120520b341f68b55007a00040068f55045e02da014c03d04c600843118031001a0084011d029007a3d1c01e80230a7e01a401e81c9010a011431080232c1a00dc014806b010e01ca01bc03d065a06c458e815f006e09cc142402980465834042804501320fbc311806b0a7e146428e805f00c239b4014809d2a1a433402884b92526070419681a880a302ac07a810303d2014204ec03d0d9605cc0bb904105b20d441744099837606f437c8095801e5434030408f8c9a13ea042c03d05b200f404281091e8d021601e8085050e0b62042c03d0c42574201dc3bf2add008e01e800503923d1a002c03d00760014ae88621050d0016591803d011e14fc0118005010a42f2049c03d1e8d023e01e8e9280333aec07080188007024c001808e8127005404983210042007401e80b3125a250cb0c95e08127000c049408f802a023c049c0351181023e460803d0022577cb0c8c36811b00f47ae40498092005496b408b807a3ce2043c03d1a29014e01e8f54807700f416c4013816600f401d80151f4e2d5402980130bde59fa029c03d00a600ec25381f900f6085497593ea807706ec00880b3002a3e9c5aa80870026577c274803b003601c2043c03d1f4e005436685ef1eb2512c13782851e1501c601e9558802702cc0dd8fa70025016601e9674807f025c0489211007d007600e86e2808b00f4ae8403b808a25d200ec03d00b217849fe803b20920304360801c807700f42f0805927fa01c40148087011600f40498071007653040a0408b807a027c04591850d7613f2045c03d012654340384087807a01c404994132a19020e01e8d5680b30164040c03d0b0d016602685d50bc207640038242809b00f41074017802e3c7404e8db2808301047ba8f730cb23c62020cf771e3a19543318f1e804f395c72c86551ca500460dd80810a6a137c02080271b2e020c01083e709360e8402c82e30022092c7a3404181020b8c008801500b20132013c08105c601040088059004e020e04082e30106016604081bb037a003c02c80b2810306ec09f80110101009e0138626809b00842c3404180160104171804c8083002c020802129b60132020c56b00220104041c0110b0d01f600b8f0a80f30c0c9fd406f9bba376c32a8dde80db015407240318c42008200bd1f1002e036c6e78031019637b403781dd0ada3c6c036401784ba093c7ae8eeb01963de403c802f19aa005a03cc25d1eba00c47bc80cb049e3bac0ee856d1e363cbc1518f4880df032c0178cd5016901b66e082a31b71016680a82a6809738046fd84911be1010612495d08077024c0208b22804f17fc7a340179e5e0aa472b400b802e002c25b802123ee1b1c00a8ed1205214dc94483e70376006c36486c3097a06d4008854d00da50745a8801d0b2a0edc9bb8351014a4e54add4017802e002c36486c3004d005e00580170a6e06f425e80110a9a010c01d83510e560a847bf80788077005c00581b5037a12dc8fb80cf002a1b1c973801106aa17a41d380a11c05005e00581bd016601b400881bb00760d54150824319f2019440f8016807706ec00584b7037a1b2436386c309824b9c0088351009621942b083770a221ccc01d80350bd20e9a01dc011016606d4973961900760164962822d03a60ebc0434059836a4b9c00882851f9a19e406780a1075e01f40098d268097) (ReplayFast.packedGroup 3 0x1358001037a001c001804520260014003c0030042002400080110376005400580070bfe55d4123806129b64e52005c0210006008a004c0010042000c1f680110376219404a40078006024a002c0810007001400193fe800b00140038001002a008400e40078002002c002800300ea16540ec8009000e40140108549036a13a429b86e5097a061c2fd400b800a000c253804c800b000c00081bb000a01dc0098082800b0004001878f283a2d44002800d0f1e005c033807e800b00040dd80030f1e5074005807500920a145a8878f005200bc9ca81d90ad6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29888 : (runProg 6 (evenMask 217) (s29888,get4 s29888 0) p29888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h80 h86 h87 h92 h93 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have u22 := (R (R (R (R (R Z5420 u23 23) u29 29) u86 86) u87 87) u93 93)
  have good : Claims4 f s29888 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z5046,Z995,Z995⟩,⟨Z2006,Z5663,Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R Z7143 u30 30) u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4743,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1248 u86 86) u87 87),Z5268,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2100,Z5755,Z2100,Z2100⟩,⟨Z2882,(R Z7432 u122 122),Z2882,Z2882⟩⟩,⟨⟨Z389,(R (R Z4854 u29 29) u93 93),Z389,Z389⟩,⟨Z1426,Z5378,Z1426,Z1426⟩,⟨(R u45 Z2308 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,(R Z7653 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4970 u23 23) u87 87),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u107 Z1818 107),(R (R Z5569 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),Z6933,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,Z5200,Z1018,Z1018⟩,⟨Z2047,Z5691,Z2047,Z2047⟩,⟨Z2774,(R (R Z7226 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u14 Z258 14),Z4782,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1310,Z5295,Z1310,Z1310⟩,⟨(R Z2206 u122 122),Z5779,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z2958,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨Z459,Z4873,Z459,Z459⟩,⟨Z1578,(R (R Z5509 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7687 u64 64) u122 122) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z752 80),Z4988,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1862,(R (R Z5586 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2591 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R Z5234 u23 23) u87 87),(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z2063,(R (R Z5718 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2819,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4816 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1358 u122 122),(R (R Z5332 u23 23) u87 87),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u107 Z2238 107),Z5800,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),(R Z7569 u30 30),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z509,Z4897,Z509,Z509⟩,⟨Z1625,(R (R Z5527 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6801,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3324,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R (R Z5006 u29 29) u93 93),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R u109 Z1924 109),Z5609,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2648,Z2648⟩,Z3618⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨(R (R u22 Z1116 22) u30 30),Z5251,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2083,(R (R Z5737 u29 29) u93 93),Z2083,Z2083⟩,⟨Z2852,(R Z7402 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z363,Z4833,Z363,Z363⟩,⟨(R Z1407 u92 92),Z5358,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2270 107),Z5850,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3099 u122 122) u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4935,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1768,(R (R Z5545 u23 23) u87 87),Z1768,Z1768⟩,⟨(R Z2482 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3395,(R (R (R (R Z7796 u30 30) u64 64) u122 122) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5025,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1968,Z5642,Z1968,Z1968⟩,⟨Z2672,(R (R Z7026 u64 64) u128 128),Z2672,Z2672⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,Z5051,Z999,Z999⟩,⟨Z2021,Z5667,Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4749,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1253 u86 86),Z5274,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5759,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2889,(R (R Z7443 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u80 Z393 80),(R (R Z4858 u29 29) u93 93),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1430,Z5387,Z1430,Z1430⟩,⟨(R u45 Z2312 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7658 u30 30) u122 122),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4975 u23 23) u87 87),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R Z1833 u97 97),(R (R Z5574 u23 23) u87 87),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2531 49),Z6938,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5222 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2051,Z5701,Z2051,Z2051⟩,⟨(R Z2783 u86 86),Z7230,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z4788 u29 29) u93 93),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1317,Z5301,Z1317,Z1317⟩,⟨(R u43 Z2218 43),Z5783,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2965,(R (R (R Z7488 u64 64) u122 122) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z471 14),Z4878,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5513 u23 23) u87 87),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2334 45),Z6741,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z776,Z4992,Z776,Z776⟩,⟨Z1875,Z5596,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z6974,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),Z5239,(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2067,(R (R Z5722 u29 29) u93 93),Z2067,Z2067⟩,⟨(R Z2835 u87 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z341,(R (R Z4820 u23 23) u87 87),Z341,Z341⟩,⟨Z1362,(R (R Z5337 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨(R u107 Z3044 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z516 43),Z4921,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6824,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3337,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z883,(R (R Z5010 u29 29) u93 93),Z883,Z883⟩,⟨Z1943,Z5613,Z1943,Z1943⟩,⟨Z2654,(R Z7005 u30 30),Z2654,Z2654⟩,Z3633⟩⟩,⟨⟨⟨Z167,Z3883,Z167,Z167⟩,⟨(R u22 Z1214 22),Z5256,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2087,(R (R Z5742 u29 29) u93 93),Z2087,Z2087⟩,⟨(R Z2861 u64 64),(R Z7413 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z372,Z4837,Z372,Z372⟩,⟨(R Z1411 u92 92),(R (R Z5364 u29 29) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2274 107),Z5858,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7628 u122 122),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4941 u29 29) u93 93),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1774,(R (R Z5550 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R Z6892 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,(R Z7813 u122 122),Z3433,Z3433⟩⟩,⟨⟨Z982,Z5029,Z982,Z982⟩,⟨Z1982,Z5648,Z1982,Z1982⟩,⟨Z2676,(R (R Z7033 u64 64) u128 128),Z2676,Z2676⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3759,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1003,Z5055,Z1003,Z1003⟩,⟨Z2029,Z5672,Z2029,Z2029⟩,⟨(R u22 Z2749 22),(R (R Z7201 u64 64) u128 128),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z232 65),Z4772,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1284,Z5281,Z1284,Z1284⟩,⟨Z2175,Z5765,Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R Z7450 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z397 80),Z4864,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1434,Z5394,Z1434,Z1434⟩,⟨(R u109 Z2316 109),(R Z6586 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3204,(R Z7665 u122 122),Z3204,Z3204⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4979,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1849,(R (R Z5578 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1034,(R (R Z5226 u23 23) u87 87),Z1034,Z1034⟩,⟨Z2055,(R (R Z5709 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2787,(R Z7238 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),Z4792,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1327,Z5308,Z1327,Z1327⟩,⟨(R u43 Z2224 43),Z5788,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),Z7507,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u14 Z478 14),Z4882,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1608,(R (R Z5518 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6763 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7732 u64 64) u122 122) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z811 80),Z4996,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1885,(R (R Z5600 u29 29) u93 93),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R Z6980 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u22 Z1099 22),Z5243,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2075,(R (R Z5728 u29 29) u93 93),Z2075,Z2075⟩,⟨(R Z2839 u87 87),(R (R Z7282 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4824 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1383,Z5343,Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z5820,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3061,(R Z7593 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4926 u29 29) u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u80 Z1659 80),(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2435,(R Z6843 u92 92),Z2435,Z2435⟩,⟨Z3353,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z923,Z5014,Z923,Z923⟩,⟨Z1955,Z5621,Z1955,Z1955⟩,⟨Z2662,Z7009,Z2662,Z2662⟩,Z3653⟩⟩,⟨⟨⟨Z185,Z4734,Z185,Z185⟩,⟨Z1218,(R (R Z5260 u29 29) u93 93),Z1218,Z1218⟩,⟨Z2091,(R (R Z5746 u29 29) u93 93),Z2091,Z2091⟩,⟨(R Z2866 u64 64),(R Z7421 u122 122),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4841,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1417,(R (R Z5370 u29 29) u93 93),Z1417,Z1417⟩,⟨(R u107 Z2278 107),Z5872,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3117 45),Z7635,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4948,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1779 u97 97),(R (R Z5557 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2512 113),Z6905,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R (R Z7839 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R Z986 u81 81),Z5035,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1989,(R (R Z5654 u29 29) u93 93),Z1989,Z1989⟩,⟨Z2680,(R Z7044 u30 30),Z2680,Z2680⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,Z5196,Z1007,Z1007⟩,⟨Z2041,Z5682,Z2041,Z2041⟩,⟨Z2763,(R Z7217 u92 92),Z2763,Z2763⟩⟩,⟨⟨Z244,Z4776,Z244,Z244⟩,⟨(R (R Z1305 u81 81) u93 93),Z5288,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z2202 u122 122),Z5772,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z2947,(R Z7455 u30 30),Z2947,Z2947⟩⟩,⟨⟨Z429,Z4868,Z429,Z429⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5408,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2323 109),Z6713,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4983,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,(R (R Z5582 u23 23) u87 87),Z1858,Z1858⟩,⟨(R Z2574 u122 122),(R Z6962 u30 30),(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),(R (R Z5230 u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2059,(R (R Z5713 u29 29) u93 93),Z2059,Z2059⟩,⟨(R Z2810 u23 23),(R (R Z7248 u30 30) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z300,Z4798,Z300,Z300⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z5793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3018 43),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z505,Z4891,Z505,Z505⟩,⟨(R Z1621 u93 93),(R (R Z5522 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2358 109),Z6794,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z821 80),(R (R Z5002 u29 29) u93 93),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1889,(R (R Z5605 u29 29) u93 93),Z1889,Z1889⟩,⟨Z2640,(R (R Z6991 u64 64) u128 128),Z2640,Z2640⟩,Z3614⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨(R u22 Z1107 22),(R (R Z5247 u29 29) u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2079,(R (R Z5733 u29 29) u93 93),Z2079,Z2079⟩,⟨Z2844,(R (R Z7291 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z356,Z4828,Z356,Z356⟩,⟨Z1398,(R (R Z5352 u29 29) u93 93),Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z5833,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3075 u64 64),(R Z7599 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),Z4930,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1742,(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6862 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3388,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z5019,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1964,Z5630,Z1964,Z1964⟩,⟨Z2667,(R (R Z7021 u64 64) u128 128),Z2667,Z2667⟩,Z3672⟩⟩,⟨⟨⟨Z189,Z4739,Z189,Z189⟩,⟨Z1244,(R (R Z5264 u29 29) u93 93),Z1244,Z1244⟩,⟨Z2095,(R (R Z5750 u29 29) u93 93),Z2095,Z2095⟩,⟨Z2873,(R Z7425 u30 30),Z2873,Z2873⟩⟩,⟨⟨Z383,(R (R Z4849 u29 29) u93 93),Z383,Z383⟩,⟨Z1421,Z5374,Z1421,Z1421⟩,⟨(R u45 Z2300 45),Z6304,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3139 109),(R Z7647 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4966 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1784,(R (R Z5564 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z6909,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R (R Z7851 u64 64) u122 122) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z991,Z5041,Z991,Z991⟩,⟨Z1993,(R (R Z5658 u29 29) u93 93),Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3722,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z996,Z5048,Z996,Z996⟩,⟨Z2017,Z5664,Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4744,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5269,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2101,Z5756,Z2101,Z2101⟩,⟨Z2885,(R (R Z7433 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4855 u29 29) u93 93),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1427,Z5380,Z1427,Z1427⟩,⟨(R u45 Z2309 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),(R Z7654 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4971 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),(R (R Z5570 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6934,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1019,Z5201,Z1019,Z1019⟩,⟨Z2048,Z5692,Z2048,Z2048⟩,⟨Z2777,Z7227,Z2777,Z2777⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4783,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1311,Z5296,Z1311,Z1311⟩,⟨(R u43 Z2212 43),Z5780,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2959,Z7464,Z2959,Z2959⟩⟩,⟨⟨(R u14 Z460 14),Z4874,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1579,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6731,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z7693 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z753 80),Z4989,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1863,(R (R Z5587 u29 29) u93 93),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6971,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),Z5235,(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,⟨Z2064,(R (R Z5719 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2821,(R Z7260 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4817 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5333 u23 23) u87 87),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u107 Z2239 107),Z5801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),Z7570,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4901,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5528 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6809 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3325,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z5007 u29 29) u93 93),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u109 Z1925 109),Z5610,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,(R Z7002 u30 30),Z2650,Z2650⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨Z1201,Z5252,Z1201,Z1201⟩,⟨Z2084,(R (R Z5738 u29 29) u93 93),Z2084,Z2084⟩,⟨Z2853,Z7406,Z2853,Z2853⟩⟩,⟨⟨Z365,Z4834,Z365,Z365⟩,⟨(R Z1408 u92 92),Z5361,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2271 107),Z5851,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),Z7608,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z565,Z4936,Z565,Z565⟩,⟨Z1770,(R (R Z5547 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R (R Z6882 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3399,Z7797,Z3399,Z3399⟩⟩,⟨⟨(R Z960 u17 17),Z5026,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2673,Z7027,Z2673,Z2673⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,Z5052,Z1000,Z1000⟩,⟨Z2022,Z5668,Z2022,Z2022⟩,⟨Z2734,Z7190,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),Z4750,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5275,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5760,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2890 u128 128),(R (R Z7444 u30 30) u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 Z394 80),Z4859,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1431,Z5388,Z1431,Z1431⟩,⟨(R u109 Z2313 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3183 u30 30),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4976 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1837,(R (R Z5575 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6940,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R (R Z5223 u23 23) u87 87),Z1027,Z1027⟩,⟨Z2052,Z5705,Z2052,Z2052⟩,⟨(R Z2784 u86 86),Z7234,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z277,Z4789,Z277,Z277⟩,⟨Z1321,Z5305,Z1321,Z1321⟩,⟨(R u43 Z2221 43),Z5784,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2968,(R Z7492 u30 30),Z2968,Z2968⟩⟩,⟨⟨(R u14 Z472 14),Z4879,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1597 u23 23),(R (R Z5515 u23 23) u87 87),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 Z2335 45),(R Z6746 u122 122),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3250,Z7708,Z3250,Z3250⟩⟩,⟨⟨(R u80 Z808 80),Z4993,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1877,Z5597,Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z6976,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5240,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2068,(R (R Z5723 u29 29) u93 93),Z2068,Z2068⟩,⟨(R Z2836 u87 87),Z7268,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4821 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1365,(R (R Z5338 u23 23) u87 87),Z1365,Z1365⟩,⟨(R u43 Z2243 43),Z5813,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),(R Z7578 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4923 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u22 Z894 22),(R (R Z5011 u29 29) u93 93),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1949,Z5614,Z1949,Z1949⟩,⟨Z2659,(R Z7006 u30 30),Z2659,Z2659⟩,Z3639⟩⟩,⟨⟨⟨Z177,Z3884,Z177,Z177⟩,⟨(R u22 Z1215 22),Z5257,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2088,(R (R Z5743 u29 29) u93 93),Z2088,Z2088⟩,⟨(R Z2862 u64 64),(R Z7414 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4838 u29 29) u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1412,(R (R Z5365 u29 29) u93 93),Z1412,Z1412⟩,⟨(R u107 Z2275 107),Z5866,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R Z7629 u64 64) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4942,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1775,(R (R Z5551 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z6895,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R (R Z7814 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5032,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1984,Z5649,Z1984,Z1984⟩,⟨Z2677,(R (R Z7035 u64 64) u128 128),Z2677,Z2677⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,Z5056,Z1004,Z1004⟩,⟨Z2032,Z5673,Z2032,Z2032⟩,⟨(R u22 Z2750 22),(R Z7205 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4773 u29 29) u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5282,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2176,Z5766,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R (R Z7451 u92 92) u122 122),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z399 80),Z4865,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1558,Z5395,Z1558,Z1558⟩,⟨(R u109 Z2317 109),(R (R Z6594 u30 30) u122 122),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7666 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4980 u29 29) u93 93),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1850,(R (R Z5579 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z6959,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),(R (R Z5227 u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2056,(R (R Z5710 u29 29) u93 93),Z2056,Z2056⟩,⟨Z2792,(R Z7239 u30 30),Z2792,Z2792⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4795,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1333 u30 30),Z5309,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2225 43),Z5789,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z489,Z4885,Z489,Z489⟩,⟨Z1617,(R (R Z5519 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6781,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7733 u30 30) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4997,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1886,(R (R Z5602 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2626,(R (R Z6981 u64 64) u128 128),Z2626,Z2626⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u22 Z1101 22),Z5244,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2076,(R (R Z5729 u29 29) u93 93),Z2076,Z2076⟩,⟨Z2840,(R (R Z7286 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4825 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1384,Z5347,Z1384,Z1384⟩,⟨(R u43 Z2247 43),Z5821,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3067,(R (R Z7595 u92 92) u122 122),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z530 43),Z4927,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u80 Z1665 80),(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R Z2456 u64 64),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3357,(R Z7783 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z924,Z5015,Z924,Z924⟩,⟨Z1956,Z5622,Z1956,Z1956⟩,⟨Z2663,Z7012,Z2663,Z2663⟩,Z3654⟩⟩,⟨⟨⟨Z186,Z4735,Z186,Z186⟩,⟨Z1219,(R (R Z5261 u29 29) u93 93),Z1219,Z1219⟩,⟨Z2092,(R (R Z5747 u29 29) u93 93),Z2092,Z2092⟩,⟨Z2867,(R (R Z7422 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z380,Z4842,Z380,Z380⟩,⟨Z1418,(R (R Z5371 u29 29) u93 93),Z1418,Z1418⟩,⟨Z2294,Z6054,Z2294,Z2294⟩,⟨(R u45 Z3119 45),(R Z7641 u122 122),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u80 Z592 80),Z4949,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1780 u97 97),(R (R Z5558 u23 23) u87 87),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2515 113),Z6906,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R (R Z7845 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5038,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1990,(R (R Z5655 u29 29) u93 93),Z1990,Z1990⟩,⟨Z2681,(R Z7086 u30 30),Z2681,Z2681⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,(R (R Z5197 u29 29) u93 93),Z1008,Z1008⟩,⟨Z2043,Z5685,Z2043,Z2043⟩,⟨Z2768,(R Z7218 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z247,Z4777,Z247,Z247⟩,⟨(R (R Z1306 u81 81) u93 93),Z5290,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2203,Z5775,Z2203,Z2203⟩,⟨Z2949,(R Z7456 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R u65 Z437 65),Z4869,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5411,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2325 109),Z6719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3209 u122 122),(R Z7683 u122 122),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z748 u16 16),Z4984,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R (R Z5583 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6963,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u92 92),(R (R Z5231 u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2060,(R (R Z5714 u29 29) u93 93),Z2060,Z2060⟩,⟨Z2815,(R Z7249 u92 92),Z2815,Z2815⟩⟩,⟨⟨Z302,(R (R Z4813 u23 23) u87 87),Z302,Z302⟩,⟨Z1350,(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2232 107),Z5794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z506 u78 78),Z4892,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5524 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2360 109),(R Z6796 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R Z7741 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z5003 u29 29) u93 93),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1890,(R (R Z5606 u29 29) u93 93),Z1890,Z1890⟩,⟨Z2645,(R (R Z6992 u30 30) u92 92),Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R u22 Z1108 22),Z5248,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2080,(R (R Z5734 u29 29) u93 93),Z2080,Z2080⟩,⟨Z2846,(R (R (R Z7292 u64 64) u122 122) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z357,Z4829,Z357,Z357⟩,⟨Z1399,Z5354,Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z5835,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3076,(R Z7600 u30 30),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z551 107),Z4931,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1749,(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),Z6863,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3390,(R (R Z7792 u30 30) u122 122),Z3390,Z3390⟩⟩,⟨⟨(R Z933 u81 81),Z5020,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1965,Z5631,Z1965,Z1965⟩,⟨Z2668,Z7022,Z2668,Z2668⟩,Z3674⟩⟩,⟨⟨⟨Z190,(R (R Z4740 u29 29) u93 93),Z190,Z190⟩,⟨Z1245,(R (R Z5265 u29 29) u93 93),Z1245,Z1245⟩,⟨Z2096,(R (R Z5751 u29 29) u93 93),Z2096,Z2096⟩,⟨Z2876,Z7426,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4850 u29 29) u93 93),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1423,Z5375,Z1423,Z1423⟩,⟨(R u45 Z2301 45),(R Z6312 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3143 109),(R Z7648 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z618,(R (R Z4967 u23 23) u87 87),Z618,Z618⟩,⟨(R u43 Z1789 43),(R (R Z5565 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6913,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨Z992,Z5042,Z992,Z992⟩,⟨Z1994,(R (R Z5660 u29 29) u93 93),Z1994,Z1994⟩,⟨(R u113 Z2712 113),(R Z7138 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z5049,Z997,Z997⟩,⟨Z2018,Z5665,Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4747,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1250 u86 86) u87 87),Z5271,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5757,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),(R Z7434 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z391,(R (R Z4856 u29 29) u93 93),Z391,Z391⟩,⟨Z1428,Z5381,Z1428,Z1428⟩,⟨(R u45 Z2310 45),(R Z6458 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7655 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4972 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1827 107),(R (R Z5571 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z6936 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1021,Z5204,Z1021,Z1021⟩,⟨Z2049,Z5697,Z2049,Z2049⟩,⟨Z2781,(R Z7228 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4785 u23 23) u87 87),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1315,Z5297,Z1315,Z1315⟩,⟨(R u43 Z2213 43),Z5781,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2960,(R Z7484 u122 122),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z466 14),Z4875,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1582,(R (R Z5511 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z6736,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4990,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1866,Z5593,Z1866,Z1866⟩,⟨(R u113 Z2603 113),(R Z6972 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R Z5236 u29 29) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,⟨Z2065,(R (R Z5720 u29 29) u93 93),Z2065,Z2065⟩,⟨Z2827,(R Z7261 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4818 u23 23) u87 87),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1360,(R (R Z5335 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2240 107),Z5804,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7574,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4902,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5530 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6819 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3327,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5008 u29 29) u93 93),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u109 Z1930 109),Z5611,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z7003 u30 30),Z2651,Z2651⟩,Z3620⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨(R u22 Z1212 22),Z5253,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2085,(R (R Z5740 u29 29) u93 93),Z2085,Z2085⟩,⟨Z2856,(R (R Z7410 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z366,Z4835,Z366,Z366⟩,⟨(R Z1409 u92 92),Z5362,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2272 107),Z5854,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z7610 u122 122),(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z573,(R (R Z4938 u23 23) u87 87),Z573,Z573⟩,⟨Z1771,(R (R Z5548 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2491 49),(R (R (R Z6883 u64 64) u122 122) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3403,(R (R Z7802 u64 64) u128 128),Z3403,Z3403⟩⟩,⟨⟨Z970,Z5027,Z970,Z970⟩,⟨Z1979,Z5646,Z1979,Z1979⟩,⟨Z2674,(R (R Z7030 u64 64) u128 128),Z2674,Z2674⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z5053,Z1001,Z1001⟩,⟨Z2025,Z5669,Z2025,Z2025⟩,⟨(R u22 Z2743 22),(R Z7192 u92 92),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4770 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1276 u17 17) u29 29),Z5276,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5761,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2891 u128 128),(R Z7448 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z395,Z4860,Z395,Z395⟩,⟨Z1432,Z5389,Z1432,Z1432⟩,⟨(R u109 Z2314 109),(R Z6574 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7660,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4977 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1841,(R (R Z5576 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z6942,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93),Z1028,Z1028⟩,⟨Z2053,Z5707,Z2053,Z2053⟩,⟨(R Z2785 u86 86),(R Z7236 u122 122),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z286,Z4790,Z286,Z286⟩,⟨Z1322,Z5306,Z1322,Z1322⟩,⟨(R u43 Z2222 43),Z5786,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2970,(R Z7502 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z475,Z4880,Z475,Z475⟩,⟨Z1604,(R (R Z5516 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6749,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3252,(R (R Z7722 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u80 Z809 80),Z4994,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1879,(R (R Z5598 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z6977,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3862,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1096 22),Z5241,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2069,(R (R Z5724 u29 29) u93 93),Z2069,Z2069⟩,⟨(R Z2837 u87 87),(R Z7270 u122 122),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4822 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1371,(R (R Z5339 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z5814,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,Z7580,Z3052,Z3052⟩⟩,⟨⟨(R u43 Z521 43),Z4924,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6831,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3351,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u22 Z901 22),Z5012,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1950,Z5615,Z1950,Z1950⟩,⟨Z2660,(R (R Z7007 u30 30) u122 122),Z2660,Z2660⟩,Z3641⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,⟨(R u22 Z1216 22),(R (R Z5258 u29 29) u93 93),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2089,(R (R Z5744 u29 29) u93 93),Z2089,Z2089⟩,⟨(R Z2864 u64 64),Z7415,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4839,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1414,(R (R Z5367 u29 29) u93 93),Z1414,Z1414⟩,⟨(R u107 Z2276 107),Z5868,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3105,(R (R (R Z7632 u64 64) u122 122) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z588 u16 16),Z4944,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1776,(R (R Z5555 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u113 Z2508 113),Z6902,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3436,(R (R (R Z7817 u64 64) u122 122) u128 128),Z3436,Z3436⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5033,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1985,Z5650,Z1985,Z1985⟩,⟨Z2678,(R (R (R Z7036 u64 64) u122 122) u128 128),Z2678,Z2678⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5194 u23 23) u87 87),Z1005,Z1005⟩,⟨Z2035,Z5678,Z2035,Z2035⟩,⟨(R u22 Z2754 22),Z7207,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z237 65),Z4774,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5283,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2177,Z5770,Z2177,Z2177⟩,⟨(R u113 Z2937 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z402,Z4866,Z402,Z402⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5396,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7672 u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z724,Z4981,Z724,Z724⟩,⟨Z1853,(R (R Z5580 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6960,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R Z1037 u92 92),(R (R Z5228 u23 23) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2057,(R (R Z5711 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2795,Z7240,Z2795,Z2795⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4796,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1338,Z5310,Z1338,Z1338⟩,⟨(R u107 Z2228 107),Z5791,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3011 43),(R (R Z7522 u30 30) u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z500,Z4886,Z500,Z500⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5520 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2356 109),(R Z6784 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3262 u128 128),(R (R Z7737 u30 30) u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z5000,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1887,(R (R Z5603 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2628,(R Z6982 u92 92),Z2628,Z2628⟩,Z3609⟩⟩,⟨⟨⟨Z146,Z3873,Z146,Z146⟩,⟨(R u22 Z1102 22),Z5245,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2077,(R (R Z5730 u29 29) u93 93),Z2077,Z2077⟩,⟨Z2841,(R Z7288 u122 122),Z2841,Z2841⟩⟩,⟨⟨Z353,Z4826,Z353,Z353⟩,⟨Z1385,Z5348,Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z5830,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3073 u64 64),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4928,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2457 u16 16),(R Z6850 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3359,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z5017,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1959,Z5624,Z1959,Z1959⟩,⟨Z2665,(R Z7014 u122 122),Z2665,Z2665⟩,Z3656⟩⟩,⟨⟨⟨Z187,(R (R Z4737 u23 23) u87 87),Z187,Z187⟩,⟨Z1221,(R (R Z5262 u29 29) u93 93),Z1221,Z1221⟩,⟨Z2093,(R (R Z5748 u29 29) u93 93),Z2093,Z2093⟩,⟨Z2869,Z7423,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z381 80),Z4847,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1419,(R (R Z5372 u29 29) u93 93),Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R Z6066 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3134 109),(R (R Z7643 u30 30) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u80 Z602 80),Z4950,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1781 u97 97),(R (R Z5560 u23 23) u87 87),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6907 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3452,(R (R Z7847 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z989,Z5039,Z989,Z989⟩,⟨Z1991,(R (R Z5656 u29 29) u93 93),Z1991,Z1991⟩,⟨(R u49 Z2682 49),(R Z7109 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,Z5198,Z1009,Z1009⟩,⟨Z2044,Z5686,Z2044,Z2044⟩,⟨Z2771,Z7219,Z2771,Z2771⟩⟩,⟨⟨(R u14 Z249 14),Z4780,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R Z2204 u122 122),Z5776,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z2956,(R Z7457 u30 30),Z2956,Z2956⟩⟩,⟨⟨(R u65 Z440 65),Z4871,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5413,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2327 109),(R Z6722 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3210 u122 122) u128 128),(R (R Z7684 u64 64) u128 128),(R (R Z3210 u122 122) u128 128),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4986,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1860,(R (R Z5584 u23 23) u87 87),Z1860,Z1860⟩,⟨(R u49 Z2579 49),Z6967,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1041 u92 92),(R (R Z5232 u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2061,(R (R Z5715 u29 29) u93 93),Z2061,Z2061⟩,⟨Z2816,(R Z7253 u92 92),Z2816,Z2816⟩⟩,⟨⟨Z305,(R (R Z4814 u23 23) u87 87),Z305,Z305⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5330 u23 23) u87 87),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u107 Z2233 107),Z5798,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3031 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4895,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1623 u87 87),(R (R Z5525 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2361 109),(R Z6797 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3322,(R Z7744 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z5004 u29 29) u93 93),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u45 Z1892 45),(R (R Z5607 u29 29) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,(R Z6996 u92 92),Z2646,Z2646⟩,Z3616⟩⟩,⟨⟨⟨Z160,Z3877,Z160,Z160⟩,⟨(R u22 Z1111 22),Z5249,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2081,(R (R Z5735 u29 29) u93 93),Z2081,Z2081⟩,⟨Z2847,Z7399,Z2847,Z2847⟩⟩,⟨⟨Z359,Z4830,Z359,Z359⟩,⟨Z1403,Z5355,Z1403,Z1403⟩,⟨(R u43 Z2252 43),Z5847,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3077 u64 64),(R Z7601 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4932,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1754 u33 33),(R (R Z5543 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u80 Z2476 80),(R (R Z6868 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3392,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z5021,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1966,Z5639,Z1966,Z1966⟩,⟨Z2669,Z7023,Z2669,Z2669⟩,Z3675⟩⟩,⟨⟨⟨Z192,Z4741,Z192,Z192⟩,⟨Z1246,(R (R Z5266 u29 29) u93 93),Z1246,Z1246⟩,⟨Z2098,(R (R Z5752 u29 29) u93 93),Z2098,Z2098⟩,⟨Z2878,Z7429,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4851 u29 29) u93 93),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1424,Z5376,Z1424,Z1424⟩,⟨(R u45 Z2306 45),(R Z6314 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3145 109),(R (R Z7650 u92 92) u122 122),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1807 u33 33),(R (R Z5567 u23 23) u87 87),(R Z1807 u33 33),(R Z1807 u33 33)⟩,⟨(R u49 Z2525 49),(R Z6915 u122 122),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩,⟨⟨Z993,Z5044,Z993,Z993⟩,⟨Z1995,(R (R Z5661 u29 29) u93 93),Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R Z7139 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,Z5050,Z998,Z998⟩,⟨Z2020,Z5666,Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4748,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u86 86) u87 87),Z5273,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5758,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2888 u128 128),(R Z7435 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z392,(R (R Z4857 u29 29) u93 93),Z392,Z392⟩,⟨Z1429,Z5382,Z1429,Z1429⟩,⟨(R u45 Z2311 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7656 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4974 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1828 107),(R (R Z5572 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z6937 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1022,Z5206,Z1022,Z1022⟩,⟨Z2050,Z5700,Z2050,Z2050⟩,⟨(R Z2782 u86 86),(R Z7229 u30 30),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u22 Z263 22),Z4787,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1316,Z5300,Z1316,Z1316⟩,⟨(R u43 Z2214 43),Z5782,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2962,(R (R Z7485 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u14 Z470 14),Z4876,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1591,(R (R Z5512 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6739 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3236 u64 64),(R (R Z7703 u30 30) u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4991 u29 29) u93 93),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1870,Z5595,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z6973 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z5238,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z2066,(R (R Z5721 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2830,(R (R Z7263 u30 30) u122 122),Z2830,Z2830⟩⟩,⟨⟨Z335,(R (R Z4819 u23 23) u87 87),Z335,Z335⟩,⟨Z1361,(R (R Z5336 u23 23) u87 87),Z1361,Z1361⟩,⟨(R u107 Z2241 107),Z5811,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3042 107),(R Z7576 u122 122),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4903,Z512,Z512⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5531 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6820 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3328,(R (R Z7764 u92 92) u122 122),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R (R Z5009 u29 29) u93 93),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨(R Z1939 u97 97),Z5612,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2653,(R Z7004 u30 30),Z2653,Z2653⟩,Z3632⟩⟩,⟨⟨⟨Z166,Z3882,Z166,Z166⟩,⟨(R u22 Z1213 22),Z5255,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2086,(R (R Z5741 u29 29) u93 93),Z2086,Z2086⟩,⟨Z2859,Z7411,Z2859,Z2859⟩⟩,⟨⟨Z369,Z4836,Z369,Z369⟩,⟨(R Z1410 u92 92),(R (R Z5363 u29 29) u93 93),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2273 107),Z5857,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3102 u92 92) u122 122),(R (R Z7617 u64 64) u128 128),(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨Z579,Z4940,Z579,Z579⟩,⟨Z1772,(R (R Z5549 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6889,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3432,(R (R Z7807 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z971,Z5028,Z971,Z971⟩,⟨Z1981,Z5647,Z1981,Z1981⟩,⟨Z2675,(R Z7032 u122 122),Z2675,Z2675⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z5054,Z1002,Z1002⟩,⟨Z2028,Z5670,Z2028,Z2028⟩,⟨Z2748,(R Z7193 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z231 65),Z4771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1279 u17 17) u29 29),Z5277,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨Z2155,Z5764,Z2155,Z2155⟩,⟨(R Z2892 u128 128),(R Z7449 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z396 80),Z4861,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1433,Z5393,Z1433,Z1433⟩,⟨(R u109 Z2315 109),(R Z6577 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3193,Z7663,Z3193,Z3193⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4978 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1847,(R (R Z5577 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1031,(R (R Z5225 u23 23) u87 87),Z1031,Z1031⟩,⟨Z2054,(R (R Z5708 u29 29) u93 93),Z2054,Z2054⟩,⟨(R Z2786 u86 86),(R (R Z7237 u64 64) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4791,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1323,Z5307,Z1323,Z1323⟩,⟨(R u43 Z2223 43),Z5787,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z7503 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z477 14),Z4881,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1605,(R (R Z5517 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u45 Z2337 45),Z6751,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3258 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 Z810 80),Z4995,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1884,(R (R Z5599 u29 29) u93 93),Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z6978,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1098 22),Z5242,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2072,(R (R Z5727 u29 29) u93 93),Z2072,Z2072⟩,⟨(R Z2838 u87 87),(R (R Z7271 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4823 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1372,(R (R Z5341 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u43 Z2245 43),Z5819,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3056,(R (R Z7588 u30 30) u92 92),Z3056,Z3056⟩⟩,⟨⟨(R u43 Z522 43),Z4925,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u80 Z1654 80),(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6839 u30 30) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3352,(R Z7778 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z907 u17 17),Z5013,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1953,Z5620,Z1953,Z1953⟩,⟨Z2661,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2661,Z2661⟩,Z3651⟩⟩,⟨⟨⟨Z184,Z3886,Z184,Z184⟩,⟨(R u22 Z1217 22),(R (R Z5259 u29 29) u93 93),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2090,(R (R Z5745 u29 29) u93 93),Z2090,Z2090⟩,⟨(R Z2865 u64 64),Z7419,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4840,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1416,(R (R Z5368 u29 29) u93 93),Z1416,Z1416⟩,⟨(R u107 Z2277 107),Z5869,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3108 45),(R Z7633 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z590 u16 16),Z4947,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1778 u97 97),(R (R Z5556 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2511 113),Z6904,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3437,(R (R Z7822 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5034,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1988,(R (R Z5653 u29 29) u93 93),Z1988,Z1988⟩,⟨Z2679,Z7040,Z2679,Z2679⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z5195,Z1006,Z1006⟩,⟨Z2038,Z5679,Z2038,Z2038⟩,⟨Z2762,Z7215,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),Z4775,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1304 u81 81),Z5284,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,Z5771,Z2178,Z2178⟩,⟨(R Z2942 u122 122),(R Z7454 u30 30),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4867,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5399,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7677 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4982,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1856,(R (R Z5581 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6961 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z1038,(R (R Z5229 u23 23) u87 87),Z1038,Z1038⟩,⟨Z2058,(R (R Z5712 u29 29) u93 93),Z2058,Z2058⟩,⟨Z2801,Z7244,Z2801,Z2801⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4797,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1339,Z5311,Z1339,Z1339⟩,⟨(R u107 Z2229 107),Z5792,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3016 43),(R Z7526 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z501,Z4887,Z501,Z501⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2357 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,(R (R (R Z7739 u30 30) u92 92) u122 122),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z820 80),Z5001,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1888,(R (R Z5604 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2637,Z6988,Z2637,Z2637⟩,Z3613⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨(R u22 Z1105 22),Z5246,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2078,(R (R Z5731 u29 29) u93 93),Z2078,Z2078⟩,⟨Z2843,(R (R Z7289 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z354,(R (R Z4827 u29 29) u93 93),Z354,Z354⟩,⟨Z1397,Z5349,Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z5832,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3074 u64 64),(R Z7598 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4929,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1731,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6855 u30 30) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3382,(R (R Z7789 u30 30) u122 122),Z3382,Z3382⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z5018,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1962,Z5629,Z1962,Z1962⟩,⟨Z2666,(R (R Z7015 u64 64) u128 128),Z2666,Z2666⟩,Z3671⟩⟩,⟨⟨⟨Z188,Z4738,Z188,Z188⟩,⟨(R Z1226 u23 23),(R (R Z5263 u29 29) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2094,(R (R Z5749 u29 29) u93 93),Z2094,Z2094⟩,⟨Z2870,(R Z7424 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z382,Z4848,Z382,Z382⟩,⟨Z1420,Z5373,Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R Z6198 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3137 109),(R Z7644 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u80 Z604 80),Z4951,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1782 u97 97),(R (R Z5562 u23 23) u87 87),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨Z2522,(R Z6908 u30 30),Z2522,Z2522⟩,⟨Z3454,(R (R Z7850 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z990,Z5040,Z990,Z990⟩,⟨Z1992,(R (R Z5657 u29 29) u93 93),Z1992,Z1992⟩,⟨(R u49 Z2694 49),Z7112,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5199,Z1016,Z1016⟩,⟨Z2046,Z5687,Z2046,Z2046⟩,⟨Z2772,Z7223,Z2772,Z2772⟩⟩,⟨⟨(R u22 (R u14 Z255 14) 22),Z4781,(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨Z1309,Z5294,Z1309,Z1309⟩,⟨(R Z2205 u122 122),Z5777,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z2957,(R (R Z7459 u30 30) u122 122),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z443 65),Z4872,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1572,Z5417,Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6725,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R Z7686 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z750,Z4987,Z750,Z750⟩,⟨Z1861,(R (R Z5585 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z6969 u122 122),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1042,(R (R Z5233 u23 23) u87 87),Z1042,Z1042⟩,⟨Z2062,(R (R Z5716 u29 29) u93 93),Z2062,Z2062⟩,⟨Z2818,(R (R Z7255 u92 92) u122 122),Z2818,Z2818⟩⟩,⟨⟨Z309,(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93),Z309,Z309⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z5331 u23 23) u87 87),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u107 Z2236 107),Z5799,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R Z7568 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4896,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5526 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2363 109),Z6798,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R (R Z5005 u29 29) u93 93),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u109 Z1918 109),Z5608,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R Z6997 u92 92),Z2647,Z2647⟩,Z3617⟩⟩,⟨⟨⟨Z161,Z3878,Z161,Z161⟩,⟨(R u22 Z1114 22),Z5250,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2082,(R (R Z5736 u29 29) u93 93),Z2082,Z2082⟩,⟨Z2850,(R Z7401 u92 92),Z2850,Z2850⟩⟩,⟨⟨Z360,Z4831,Z360,Z360⟩,⟨Z1404,Z5357,Z1404,Z1404⟩,⟨(R u107 Z2269 107),Z5848,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3078 u64 64),(R (R Z7603 u30 30) u122 122),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4933,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1756 u33 33),(R (R Z5544 u23 23) u87 87),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u80 Z2479 80),(R (R Z6873 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3393,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z936,Z5022,Z936,Z936⟩,⟨Z1967,Z5640,Z1967,Z1967⟩,⟨Z2671,Z7024,Z2671,Z2671⟩,Z3677⟩⟩,⟨⟨⟨Z193,Z4742,Z193,Z193⟩,⟨Z1247,(R (R Z5267 u29 29) u93 93),Z1247,Z1247⟩,⟨Z2099,Z5753,Z2099,Z2099⟩,⟨Z2879,Z7430,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4852 u29 29) u93 93),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1425,Z5377,Z1425,Z1425⟩,⟨(R u45 Z2307 45),(R (R Z6346 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z4969 u23 23) u87 87),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u107 Z1815 107),(R (R Z5568 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R (R Z6916 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩,⟨⟨Z994,Z5045,Z994,Z994⟩,⟨Z1996,(R (R Z5662 u29 29) u93 93),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R Z7140 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29888 ok29888)
