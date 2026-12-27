import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 16040583311) (lf 8265006123018195828766) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434569) (lf 1004396184921784334) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 9003056021156922195982) (lf 16175194319) (lf 16175194319))) (node (node (lf 909820593553129611) (lf 13087260712) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953558553) (lf 1117004865827602472) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 1098994321514725456) (lf 2023635) (lf 2023635)) (node (lf 2039929) (lf 8707628904894762926116) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988180) (lf 112161125810252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222010417) (lf 9150449853951027707962) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 828737102253850632) (lf 1040479) (lf 1040479)) (node (lf 3326229) (lf 8560118009296671146032) (lf 3326229) (lf 3326229))) (node (node (lf 1035927981061849222) (lf 954868679756480536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 954873080621727816) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1098971775351734284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 102265520603160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 927828393113272350) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595533) (lf 130856850292846) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 855774099891798052) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5435940877) (lf 107214598553654) (lf 5435940877) (lf 5435940877)) (node (lf 16711688377) (lf 7084387493895012302902) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 720654014831771656) (lf 8120901705) (lf 8120901705)) (node (lf 9187586568371679461560) (lf 1062939679261163556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627475) (lf 1117024662070427760) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 8855364999165921312826) (lf 581699) (lf 581699)) (node (lf 843877) (lf 9002947931467330224136) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 8707746005082144538672) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 112158642372632) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 8855446073854818779212) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1062950674377408524) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391835))) (node (node (node (lf 882795696851320965) (lf 13087260696) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 12416606357) (lf 954863182198259752) (lf 12416606357) (lf 12416606357)) (node (lf 1728707) (lf 1004399485335765034) (lf 1728707) (lf 1728707)) (node (lf 111830139851395719213236274) (lf 855781796473192498) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7748434236364146507923) (lf 102265521160250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 864791192469504054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 936836692550746120) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88521357582479) (lf 86869874556952) (lf 88521357582479) (lf 88521357582479)) (node (lf 125908377247941) (lf 8265042170506912530496) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 96767761055756) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 882809985133166652) (lf 3424567) (lf 3424567))) (node (node (lf 2885984269) (lf 837756396002148382) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323595) (lf 1008922873220038740) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 1099008059235991564) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 1677795333) (lf 107212987940894) (lf 1677795333) (lf 1677795333)) (node (lf 31339772796967) (lf 927847081589604392) (lf 31339772796967) (lf 31339772796967)) (node (lf 729159) (lf 950373882396278832) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 1062963872007028816) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 927851487487967304) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 8265096208204882935862) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 9002803834970951778346) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1008906378532012056) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 8855392024062220468288) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062939679260966924) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 8781695118660283990078) (lf 3195205) (lf 3195205))) (node (node (lf 11879669927) (lf 8855256897381701435422) (lf 11879669927) (lf 11879669927)) (node (lf 100948774286038799349235726) (lf 14966587404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302051020) (lf 765690006005432334) (lf 131957302051020) (lf 131957302051020)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1071961176731369614) (lf 7527172388865490616350) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 7583965263) (lf 1071979316391034894) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 765693304540315668) (lf 1974385) (lf 1974385))) (node (node (lf 2080497671) (lf 918841538581725238) (lf 2080497671) (lf 2080497671)) (node (lf 66524279136281) (lf 1117005965339246632) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023623) (lf 1071986467847127148) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466164280) (lf 8560081973902582349860) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 1080977173353726030) (lf 1269787) (lf 1269787)) (node (lf 1441187618913452080) (lf 8265042167208377647162) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1826975) (lf 8707691939896383438856) (lf 1826975) (lf 1826975)) (node (lf 3473689) (lf 936845484885508144) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241189) (lf 105561572507672) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 9150666034429723279432) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 855780690384781324) (lf 66528037642281) (lf 66528037642281)) (lf 3457359))) (node (node (node (lf 2483101701) (lf 107215269134360) (lf 2483101701) (lf 2483101701)) (node (lf 11289668611578869858322) (lf 954849990877544478) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123709085556937) (lf 1004399484933111844) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194321) (lf 1071946882005975076) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288440841) (lf 900827140340645946) (lf 3288440841) (lf 3288440841)) (node (lf 34638710399019) (lf 7822257256844736544822) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 639585917903945736) (lf 14564368585) (lf 14564368585)) (node (lf 1007675) (lf 8560226089090658467876) (lf 1007675) (lf 1007675))) (node (node (lf 10738679956) (lf 131954482593904) (lf 10738679956) (lf 10738679956)) (node (lf 1663171) (lf 8855392020763685584954) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 792711602964119564) (lf 1892581) (lf 1892581)) (node (lf 3260711) (lf 8707908134668730171440) (lf 3260711) (lf 3260711))) (node (node (lf 57728185999369) (lf 113258154016792) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 1080976069211586636) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 114354578489356) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375457))) (node (node (node (lf 4765048839) (lf 837759151492251678) (lf 4765048839) (lf 4765048839)) (node (lf 16443138197) (lf 100064014286888) (lf 16443138197) (lf 16443138197)) (node (lf 64327403610181) (lf 122606955495466) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1062950677867495480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243006692703223812) (lf 900827140743299136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4362575931) (lf 8855337975369133785142) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 1044926379994873894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140077751713934) (lf 109955994943512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 7600977398250670227520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 107762877497356) (lf 7315726437) (lf 7315726437)) (node (lf 3277113) (lf 1098982770468175932) (lf 3277113) (lf 3277113))) (node (node (lf 7315218445) (lf 927828389891735582) (lf 7315218445) (lf 7315218445)) (node (lf 130306960629957) (lf 9150666047623862812768) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 855771899660582926) (lf 1941613) (lf 1941613)) (lf 3211631))) (node (node (node (lf 4899151881) (lf 107214597963816) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407757334) (lf 1116998268757737512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679959) (lf 1062965522482430002) (lf 679959) (lf 679959)) (node (lf 8523817079) (lf 1099009161700474990) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080563207) (lf 1080973872671359048) (lf 2080563207) (lf 2080563207)) (node (lf 106115691405471) (lf 8855446061760190873654) (lf 106115691405471) (lf 106115691405471)) (node (lf 794717) (lf 765686707470549000) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 855777391849996330) (lf 3318163) (lf 3318163))) (node (node (lf 15369281669) (lf 864793387331960856) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 9150666030031676768320) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 828753594659684364) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 8781713142954398154832) (lf 3342661) (lf 3342661))) (node (node (lf 12819243175) (lf 7379535385880762466334) (lf 12819243175) (lf 12819243175)) (node (lf 131405666967751) (lf 116009885581324) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856929871) (lf 8707655914397899292686) (lf 62129856929871) (lf 62129856929871)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 113262784528419) (lf 1138823) (lf 1138823)) (node (lf 4362477609) (lf 8855337962174994251806) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 116009886548010) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 855765297222090772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13892706443) (lf 1080963973643681827) (lf 13892706443) (lf 13892706443)) (node (lf 66524279021593) (lf 1117009263874179112) (lf 66524279021593) (lf 66524279021593)) (node (lf 1777753) (lf 738665108095467528) (lf 1777753) (lf 1777753)) (node (lf 16712130805) (lf 828752495416639524) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644171) (lf 1080980471888609364) (lf 3959644171) (lf 3959644171)) (node (lf 12953575585) (lf 7600977394952135344186) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348696) (lf 1044909887320457224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 1098975073886765104) (lf 3408159) (lf 3408159))) (node (node (lf 31338833174537) (lf 1008916274136809496) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 8265069198701746569292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 1062946276330831884) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 116561319460888) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 9150666011339979096094) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322191048) (lf 1044957720103157796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175177937) (lf 1062940782262845478) (lf 16175177937) (lf 16175177937))) (node (node (lf 1225023080049508360) (lf 927848738104918074) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 105015911276715) (lf 837769594705231926) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 7674512142180183867400) (lf 16711885001) (lf 16711885001)) (node (lf 138004951548090) (lf 9003074047650059616292) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 14765260948) (lf 837756396002066456) (lf 14765260948) (lf 14765260948)) (node (lf 97926681079912863791333380) (lf 9150593969139103825978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 87970862497804) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 8707691962986127622194) (lf 3244331) (lf 3244331))) (node (node (lf 15772115115) (lf 116556688949272) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 954876379156611150) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960523) (lf 134148203708428) (lf 7449960523) (lf 7449960523)) (lf 3490145))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 16443023509) (lf 927843783054671912) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 1004417077522071594) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131109) (lf 114359947362364) (lf 8121131109) (lf 8121131109))) (node (node (lf 1220755) (lf 954870336271843392) (lf 1220755) (lf 1220755)) (node (lf 35738356244535) (lf 8265060179407863906358) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 738665109706276872) (lf 2056415) (lf 2056415)) (node (lf 16175079617) (lf 6567833617236861780010) (lf 16175079617) (lf 16175079617))) (node (node (lf 15101075617) (lf 136347495235608) (lf 15101075617) (lf 15101075617)) (node (lf 5302198343) (lf 9150503900445091135552) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 747687700647411724) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 1044949469739221052) (lf 3375425) (lf 3375425))) (node (node (lf 4094042125) (lf 1116979577059868702) (lf 4094042125) (lf 4094042125)) (node (lf 1062970472298815690) (lf 87970057707528) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7315693645) (lf 1098966279539032078) (lf 7315693645) (lf 7315693645)) (lf 3375473))) (node (node (node (lf 109960357789828) (lf 109964249595944) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 954873077803057192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 116012436029500) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 747687702123823140) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671546503) (lf 109959619084323) (lf 10671546503) (lf 10671546503)) (node (lf 12819325111) (lf 1080963974583681078) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 7010555456314998652936) (lf 15101305045) (lf 15101305045)) (node (lf 3408145) (lf 1062942977796046890) (lf 3408145) (lf 3408145))) (node (node (lf 10847144912192706764834) (lf 954865381221548056) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135164195684672269221896) (lf 9150503904843137646664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 801734195516096524) (lf 7449944167) (lf 7449944167)) (lf 3424585)) (node (node (lf 16040583345) (lf 8264979101420431556638) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125265038) (lf 116010422517772) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 882783596854083598) (lf 69826438291535) (lf 69826438291535)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 100066497314840) (lf 1204363) (lf 1204363)) (node (lf 7583834161) (lf 7822338308443889827870) (lf 7583834161) (lf 7583834161)) (node (lf 7583965257) (lf 122607895838776) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695729) (lf 765702107344224292) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892837519) (lf 1116992771199516707) (lf 13892837519) (lf 13892837519)) (node (lf 11511308769138242289688) (lf 123153758814248) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973385241) (lf 74770817318920) (lf 5973385241) (lf 5973385241)) (node (lf 16712114393) (lf 855774093315112996) (lf 16712114393) (lf 16712114393))) (node (node (lf 1532059) (lf 1080987068958376032) (lf 1532059) (lf 1532059)) (node (lf 12953460897) (lf 9150503897146556252218) (lf 12953460897) (lf 12953460897)) (node (lf 15101272273) (lf 7674728314962298044424) (lf 15101272273) (lf 15101272273)) (node (lf 3522847) (lf 8781505959779352690736) (lf 3522847) (lf 3522847))) (node (node (lf 26940786647049) (lf 954875276826345496) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 8265096220299510841420) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 101159096745996) (lf 136904835915977) (lf 136904835915977)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 136352529055768) (lf 13221568645) (lf 13221568645)) (node (lf 102816619585683) (lf 864791188308672552) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898653896) (lf 116009617293350) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175145137) (lf 96767761154096) (lf 16175145137) (lf 16175145137))) (node (node (lf 3422724115) (lf 1080966176089964602) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 7822284278442500816950) (lf 138001260109995) (lf 138001260109995)) (node (lf 680011) (lf 828750301493657608) (lf 680011) (lf 680011)) (node (lf 1711434936395595836) (lf 8560081975002093977638) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10551960982613777399830) (lf 954849988058529816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1116994970625966138) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1062930883167813644) (lf 1990891) (lf 1990891)) (node (lf 3227955) (lf 1044936275599523896) (lf 3227955) (lf 3227955))) (node (node (lf 4094042155) (lf 1117024657037197336) (lf 4094042155) (lf 4094042155)) (node (lf 100344827885064449117683724) (lf 1080977168723214414) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 1044949469739221004) (lf 15906726091) (lf 15906726091)) (lf 3195235))) (node (node (node (lf 11208417415) (lf 1008913529518686238) (lf 11208417415) (lf 11208417415)) (node (lf 134152365310100) (lf 1116994970222805032) (lf 134152365310100) (lf 134152365310100)) (node (lf 8117540287063797563540) (lf 1071979318270083114) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 1062953976402378814) (lf 16443662549) (lf 16443662549))) (node (node (lf 1745045) (lf 1080971125838446656) (lf 1745045) (lf 1745045)) (node (lf 69823350956087) (lf 7822347328837284118582) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 9002749773083725561864) (lf 1728667) (lf 1728667)) (node (lf 16107962560) (lf 7231916403891613597738) (lf 16107962560) (lf 16107962560))) (node (node (lf 352291) (lf 900819985864507416) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 8855365002464456196160) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 90163980304396) (lf 6778560549) (lf 6778560549)) (node (lf 3506497) (lf 1062977062656868412) (lf 3506497) (lf 3506497))) (node (node (lf 7315365925) (lf 7379517371482252951582) (lf 7315365925) (lf 7315365925)) (node (lf 61028331806795) (lf 950352988990685192) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057823949) (lf 738668408241160206) (lf 132507057823949) (lf 132507057823949)) (lf 3506545))) (node (node (node (lf 5033287691) (lf 123158389325864) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 109959619084328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 130856849883196) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 6494019616045590200356) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 954875284275494988) (lf 31337759301641) (lf 31337759301641)) (node (lf 864796144299327646) (lf 7600923351756606799930) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810645) (lf 8707655911099364409352) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 8707908131370195288106) (lf 3178773) (lf 3178773))) (node (node (lf 12282290311) (lf 102263037575192) (lf 12282290311) (lf 12282290311)) (node (lf 110514274869385) (lf 8855365006862502707272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 882798990016725004) (lf 7449927719) (lf 7449927719)) (lf 3375437)) (node (node (lf 16040419495) (lf 7379562407478526738462) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 129756532932620) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090831) (lf 8707800029585975410702) (lf 132507192090831) (lf 132507192090831)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 855780697633505422) (lf 8855301933377975222302) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 5436465225) (lf 122605076447246) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 87970862825492) (lf 16040943823) (lf 16040943823))) (node (node (lf 630797) (lf 878304194132918326) (lf 630797) (lf 630797)) (node (lf 66524816023607) (lf 112158642372648) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 6789194542823244169252) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84628054252196339615170568) (lf 112163273293900) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1441187619047702584) (lf 864793391492759610) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778271) (lf 7010591485112017682440) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 8707691961886615994416) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 1008911876090232856) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 8855446071655795523656) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 801737494051029004) (lf 1908841) (lf 1908841)) (lf 3359055))) (node (node (node (lf 1089541) (lf 102259078152216) (lf 1089541) (lf 1089541)) (node (lf 16174817457) (lf 8265096195010743402526) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 1004393987374891044) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312604388730732592) (lf 936838893184614436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288457225) (lf 878307492936286266) (lf 3288457225) (lf 3288457225)) (node (lf 136352328261814) (lf 7379535399074901999670) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973286937) (lf 6051171642093026263048) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 1071946878650122276) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 131949851967523) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 9150512904345811009594) (lf 614467) (lf 614467)) (node (lf 876647) (lf 8707908112678497615880) (lf 876647) (lf 876647)) (node (lf 3326245) (lf 8560226095687728234544) (lf 3326245) (lf 3326245))) (node (node (lf 31339370061833) (lf 1008919572671741976) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 9150593979034708475980) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 1098979471933243404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440987))) (node (node (node (lf 1006706695) (lf 107212987236382) (lf 1006706695) (lf 1006706695)) (node (lf 16443187379) (lf 1008906378532012072) (lf 16443187379) (lf 16443187379)) (node (lf 1990867) (lf 950357389318963242) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 1062947379332612146) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 102263037648954) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 7527172402059630149686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1044923083607834632) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 8707691956389057855526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191075032088930599054) (lf 100059182333976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747289221) (lf 8855337980866691924032) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 101165807632396) (lf 1597603) (lf 1597603)) (node (lf 3506487) (lf 936853181466918972) (lf 3506487) (lf 3506487))) (node (node (lf 7315218469) (lf 864777994169024542) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871749) (lf 9150666041026793046100) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 738678309348737038) (lf 16846250155) (lf 16846250155)) (lf 3309929))) (node (node (node (lf 4899020805) (lf 100059182333987) (lf 4899020805) (lf 4899020805)) (node (lf 34638441930791) (lf 954868679756480552) (lf 34638441930791) (lf 34638441930791)) (node (lf 974937) (lf 1004417077924724784) (lf 974937) (lf 974937)) (node (lf 1117027414004498644) (lf 1062977066146562152) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677910023) (lf 954873085252239432) (lf 1677910023) (lf 1677910023)) (node (lf 69823216672799) (lf 8855392018564662329398) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 801734196187250730) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1080963973643681816) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 954868682575216704) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1071946878649925644) (lf 16443613413) (lf 16443613413)) (node (lf 3227973) (lf 8781713133058793504830) (lf 3227973) (lf 3227973))) (node (node (lf 12819243179) (lf 9150404802561591132190) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465358) (lf 116009482878988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 8707628892800135020558) (lf 130307833233612) (lf 130307833233612)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 1071961176731336846) (lf 7600959365160463040542) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750395977) (lf 950352989795991572) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 792714902304587796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301854223) (lf 927848737836482614) (lf 5301854223) (lf 5301854223)) (node (lf 35737953443865) (lf 113258154016808) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 1099008065611399276) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466033208) (lf 8707655926492527198244) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080595987) (lf 1117005970372755534) (lf 2080595987) (lf 2080595987)) (node (lf 106115691389089) (lf 8855337977568157040698) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 855758700152324104) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 1044931877553012784) (lf 3490073) (lf 3490073))) (node (node (lf 31339370061863) (lf 918844280247222296) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 1080973870188331080) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 882802288551657484) (lf 62129453998121) (lf 62129453998121)) (lf 3539279))) (node (node (node (lf 4630585349) (lf 109964249595928) (lf 4630585349) (lf 4630585349)) (node (lf 11289920815357227327522) (lf 8855446048566051340318) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 132505178579145) (lf 950360687451242532) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194289) (lf 828753601639153702) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435924489) (lf 918841538850160698) (lf 5435924489) (lf 5435924489)) (node (lf 33539064487979) (lf 8264979114614571089974) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 8707502788712033533960) (lf 16711885013) (lf 16711885013)) (node (lf 8523833403) (lf 8707800041680603316260) (lf 8523833403) (lf 8523833403))) (node (node (lf 120957017735316) (lf 136352529105016) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 78069352218636) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 8781695110963702595632) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 1008922871206674456) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 1117004866230616140) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664621449416) (lf 127550328635404) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 878304192522305566) (lf 9597689991) (lf 9597689991)) (node (lf 12416491669) (lf 864793387331960872) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 950363986388828202) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1098979474886524984) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678253408274) (lf 918841539252813888) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 499771) (lf 9150485880549023481910) (lf 499771) (lf 499771)) (node (lf 1810635) (lf 6272631650169745866760) (lf 1810635) (lf 1810635)) (node (lf 16712081633) (lf 1062940778772791334) (lf 16712081633) (lf 16712081633))) (node (node (lf 12953329823) (lf 112155286634520) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 7822338327135587500096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 114359947362316) (lf 7852597349) (lf 7852597349)) (node (lf 3309881) (lf 936856480001851452) (lf 3309881) (lf 3309881))) (node (node (lf 4094042149) (lf 954849988058611742) (lf 4094042149) (lf 4094042149)) (node (lf 8707854109071898132676) (lf 1080987064327864416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 936836692953399310) (lf 7584194637) (lf 7584194637)) (lf 3244399))) (node (node (node (lf 4899282953) (lf 102265520603176) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730988573316399126) (lf 105561572507688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778263) (lf 116010825252920) (lf 778263) (lf 778263)) (node (lf 8121147495) (lf 6272640672762163413028) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 1080973869248479299) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 9150593966940080570422) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 7674611221371986198536) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 882798990016872490) (lf 3326211) (lf 3326211))) (node (node (lf 125355399856260) (lf 900822184887795736) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259970569) (lf 1080969472141819968) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 91263491948556) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 8781713156148537688168) (lf 3293511) (lf 3293511))) (node (node (lf 11879637135) (lf 7527109338470707314718) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 122606955347980) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856897103) (lf 828740400788733966) (lf 62129856897103) (lf 62129856897103)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 107212987154456) (lf 1204359) (lf 1204359)) (node (lf 401449) (lf 9150485867354883948574) (lf 401449) (lf 401449)) (node (lf 7583965261) (lf 122606956314666) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 936830091722719252) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671480967) (lf 1080963977066709046) (lf 10671480967) (lf 10671480967)) (node (lf 11511056563710617518104) (lf 116556688949288) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288981) (lf 765686706262343688) (lf 6510288981) (lf 6510288981)) (node (lf 16712130793) (lf 7674674287159932289060) (lf 16712130793) (lf 16712130793))) (node (node (lf 1302683) (lf 1117009268907638868) (lf 1302683) (lf 1302683)) (node (lf 106115288670369) (lf 7822338323837052616762) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348688) (lf 1062924286098374664) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 7231979457584931782704) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999399) (lf 1117002666804314136) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 8855365009061525962828) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1071953475719790604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 123158389325848) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 1080950780444147742) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118984) (lf 1062965521542905892) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175177905) (lf 792727003643379754) (lf 16175177905) (lf 16175177905))) (node (node (lf 1225023082331226124) (lf 954865381221548067) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 105015911211163) (lf 7379562420672666271798) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 738678308946083848) (lf 761931) (lf 761931)) (node (lf 7852630077) (lf 6789194543922755797030) (lf 7852630077) (lf 7852630077))) (node (node (lf 1302559) (lf 864777994168942616) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 1008908579568877626) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 765693303332175884) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 855785088431390776) (lf 3457325) (lf 3457325))) (node (node (lf 15771984011) (lf 1080987063388209176) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 8855446074954330406990) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 1062953972912341004) (lf 7449960491) (lf 7449960491)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 918841536971112478) (lf 10134610055) (lf 10134610055)) (node (lf 101167016476820) (lf 954865381221548072) (lf 101167016476820) (lf 101167016476820)) (node (lf 134705007206549) (lf 1044951123436044330) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131093) (lf 129753110380604) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295408787) (lf 1008911880586788928) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 8855355989767643299894) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 7674584199774221926408) (lf 1826971) (lf 1826971)) (node (lf 16644964576) (lf 6789194546121779052586) (lf 16644964576) (lf 16644964576))) (node (node (lf 123158188531870) (lf 8456044568) (lf 123158188531870) (lf 123158188531870)) (node (lf 5302181895) (lf 918839885556187200) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 765702099425329164) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 1062963868517138492) (lf 3408193) (lf 3408193))) (node (node (lf 7315365937) (lf 86869874638878) (lf 7315365937) (lf 7315365937)) (node (lf 1062970472097464516) (lf 122606285029384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 893029) (lf 6125057700878335901710) (lf 893029) (lf 893029)) (lf 3408241))) (node (node (node (lf 13422895238) (lf 112163272884264) (lf 13422895238) (lf 13422895238)) (node (lf 9076653869361651925158) (lf 1008916274136809512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 122609505796156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 7674593222366639472676) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 109964250038344) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 1116992771602710582) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 7231916385199915925512) (lf 15101305037) (lf 15101305037)) (node (lf 3457297) (lf 1098971775351881770) (lf 3457297) (lf 3457297))) (node (node (lf 10847144904496058220550) (lf 1008908577555300376) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527523827993837576) (lf 918844283602698312) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274567) (lf 828755793682972684) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 16040468623) (lf 8855274911780210950174) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092016033906830) (lf 116010825220108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 936826793187835918) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 100060054863896) (lf 1335435) (lf 1335435)) (node (lf 925745) (lf 8265060166213724373022) (lf 925745) (lf 925745)) (node (lf 7584096337) (lf 14966587452) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 792723705108496420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927828394254614662) (lf 1116992771199623222) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 6510288969) (lf 936823494652559368) (lf 6510288969) (lf 6510288969)) (node (lf 16712114361) (lf 882795691481989156) (lf 16712114361) (lf 16712114361))) (node (node (lf 10671579283) (lf 1117015865977405536) (lf 10671579283) (lf 10671579283)) (node (lf 869299194036617376) (lf 918836587021303866) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101272225) (lf 8560226073697495678984) (lf 15101272225) (lf 15101272225)) (node (lf 3178789) (lf 9002866888664269963312) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128485) (lf 1008918473160097816) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 8855392030659290234956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 882806686598234124) (lf 136905372803301) (lf 136905372803301)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 8456003608) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 900819985864507432) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 1044957720237375526) (lf 696403) (lf 696403)) (node (lf 16174948529) (lf 855780696961564720) (lf 16174948529) (lf 16174948529))) (node (node (lf 10134659219) (lf 1080971125435793466) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 8265006136212335362102) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 87970057519112) (lf 1007699) (lf 1007699)) (node (lf 1711434936395464764) (lf 8707655927592038826022) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 10551960982613777399822) (lf 1008893184392282136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 7527172407557188288576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 90170691190796) (lf 1925315) (lf 1925315)) (node (lf 3309875) (lf 1062950674377441336) (lf 3309875) (lf 3309875))) (node (node (lf 3288686605) (lf 131949851967512) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947084) (lf 1117005965742243918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 1062963868517138444) (lf 15906726059) (lf 15906726059)) (lf 3260771))) (node (node (node (lf 13356032135) (lf 1080971123556745246) (lf 13356032135) (lf 13356032135)) (node (lf 134152767963284) (lf 102263037575208) (lf 134152767963284) (lf 134152767963284)) (node (lf 9003002018649834406036) (lf 1098994318964588586) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 1098982773421408318) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295408773) (lf 1116999922857476160) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956063) (lf 8855364996966898057270) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 6494001586253917896712) (lf 2056395) (lf 2056395)) (node (lf 136355549806784) (lf 7674638261661448142890) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 417827) (lf 918834384642424856) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 9150512907644345892928) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 855774093314916364) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 1071986461069115452) (lf 3522881) (lf 3522881))) (node (node (lf 7315169293) (lf 7600878300367170224158) (lf 7315169293) (lf 7315169293)) (node (lf 61028331806791) (lf 116007604027400) (lf 61028331806791) (lf 61028331806791)) (node (lf 1080994218402152652) (lf 8560027918612425900046) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539313))) (node (node (node (lf 11476787339) (lf 131954482479144) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 954875276826345512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 134154579509308) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 765702100633337892) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1008918479804039244) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 8781442887394336833544) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 801737494722134064) (lf 3195157) (lf 3195157))) (node (node (lf 15503646887) (lf 900825483422728216) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 9150512912042392404040) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 936842186350477324) (lf 6912794663) (lf 6912794663)) (lf 3391821)) (node (node (lf 12819193999) (lf 7527136360068471586846) (lf 12819193999) (lf 12819193999)) (node (lf 62127843434573) (lf 134154579509260) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194347) (lf 8781587005880947834894) (lf 16175194347) (lf 16175194347)) (lf 3473789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176731369638) (lf 9150449838557864919070) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192783) (lf 1004417075643023374) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 878307492667850806) (lf 1171471) (lf 1171471)) (node (lf 31339772715033) (lf 1008919572671741992) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023647) (lf 1062977070374420584) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 792723698397610020) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988168) (lf 954876383787122766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702576) (lf 7600959380553625829434) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843423) (lf 7674674271766769500168) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 855780690384879664) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174565) (lf 1080969471201902616) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 9150593976835685220424) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500738601) (lf 828759092217905164) (lf 66527500738601) (lf 66527500738601)) (lf 3408207))) (node (node (node (lf 872488965) (lf 107214866432024) (lf 872488965) (lf 872488965)) (node (lf 16107700401) (lf 8855392005370522796062) (lf 16107700401) (lf 16107700401)) (node (lf 132505178595529) (lf 950352990869733412) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194349) (lf 1044925284241702948) (lf 16175194349) (lf 16175194349))) (node (node (lf 5435940873) (lf 900822184887795747) (lf 5435940873) (lf 5435940873)) (node (lf 1531963) (lf 7527109351664846848054) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 6272532570977943535624) (lf 8120901657) (lf 8120901657)) (node (lf 1040507) (lf 1098968476816998436) (lf 1040507) (lf 1040507))) (node (node (lf 10805797013) (lf 131952335110256) (lf 10805797013) (lf 10805797013)) (node (lf 1614019) (lf 927843786276061242) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 87970459795468) (lf 942183) (lf 942183)) (node (lf 3162407) (lf 8707800048277673082928) (lf 3162407) (lf 3162407))) (node (node (lf 57728186064937) (lf 1080977167783411736) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 1008918475173527628) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 104457765879820) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 2617319431) (lf 2617319431)) (node (lf 12013838485) (lf 1080963973643681832) (lf 12013838485) (lf 12013838485)) (node (lf 1728659) (lf 950360687853895722) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 101165807665208) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 107214866989114) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 7822320307239519846454) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608356753915930) (lf 1062937482117349384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 855775192826740774) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843104918) (lf 102258474024984) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167502018) (lf 9150485886046581620800) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 10737909772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178809) (lf 1044939574134423612) (lf 3178809) (lf 3178809))) (node (node (lf 4093992973) (lf 900806791724859422) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323589) (lf 1080980467258097748) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 792721504877281294) (lf 15772246187) (lf 15772246187)) (lf 3342697))) (node (node (node (lf 40133852209157) (lf 100066497314856) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638307680295) (lf 1008911876090232872) (lf 34638307680295) (lf 34638307680295)) (node (lf 729111) (lf 1062965522348212272) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1071986464424575084) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 1008916280780783688) (lf 3691192343) (lf 3691192343)) (node (lf 106115691405495) (lf 9150539923744552026166) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 8707610875103090622472) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 828755793951522858) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1116992771199516696) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 9150593972437638709312) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1098968476816801804) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 8707908152260916215888) (lf 3260741) (lf 3260741))) (node (node (lf 11879669903) (lf 819742002056183838) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929432590) (lf 122606552645644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302001868) (lf 792711603769704462) (lf 131957302001868) (lf 131957302001868)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1071961176328683662) (lf 7822320294045380313118) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436448841) (lf 122606553661476) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946257) (lf 7010555462912068419604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671480971) (lf 954870335600754742) (lf 10671480971) (lf 10671480971)) (node (lf 66524816023593) (lf 1008922871206674472) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 639585914816921608) (lf 2023575) (lf 2023575)) (node (lf 13872496543862660726840) (lf 8781442902787499622436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2080595979) (lf 113262784921678) (lf 2080595979) (lf 2080595979)) (node (lf 12953575609) (lf 9150485882748046737466) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 882780298319200264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 1062946276330930224) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663433) (lf 927851479636181016) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 1117002667207360584) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 936845484885409804) (lf 66527500509225) (lf 66527500509225)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 112163272884248) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 9150593953745941037086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132506252353741) (lf 116009483075620) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177961) (lf 91270203015206) (lf 16175177961) (lf 16175177961))) (node (node (lf 5436219405) (lf 927843783054671907) (lf 5436219405) (lf 5436219405)) (node (lf 34638576115755) (lf 8855274924974350483510) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 9002650693891923230728) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707))) (node (node (lf 14765260954) (lf 86864103194648) (lf 14765260954) (lf 14765260954)) (node (lf 46734412161093) (lf 954865384040333370) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 936826793187459084) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 8781713125362212110384) (lf 3326247) (lf 3326247))) (node (node (lf 10994736881380117200906) (lf 1080980466318344216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 8265096221399022469198) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 129749620326412) (lf 7449976939) (lf 7449976939)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 878307491057238046) (lf 10134560903) (lf 10134560903)) (node (lf 16443187365) (lf 900822184887795752) (lf 16443187365) (lf 16443187365)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159701) (lf 104464342564924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1243039678052057092) (lf 927847087293972544) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 532541) (lf 900819989488533558) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 6493992579054663139336) (lf 2056413) (lf 2056413)) (node (lf 16712081601) (lf 8560226090190170095654) (lf 16712081601) (lf 16712081601))) (node (node (lf 15100813471) (lf 116553870016536) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 8265060184905422045248) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 129753110380556) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 1044942872669356092) (lf 3359035) (lf 3359035))) (node (node (lf 3288637453) (lf 1008893184392364062) (lf 3288637453) (lf 3288637453)) (node (lf 990906280989769924) (lf 1117015861346893920) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 925805) (lf 1062937482520002574) (lf 925805) (lf 925805)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 107214866432040) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107859607) (lf 918844280247222312) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 1062965522885083192) (lf 974919) (lf 974919)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546515) (lf 1080973874818842696) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 1008906380545622070) (lf 106115691372703) (lf 106115691372703)) (node (lf 761941) (lf 6789194527430081380360) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 936842186350624810) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 918836583665713176) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 8265060189303468556360) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1062940778772611084) (lf 15369543845) (lf 15369543845)) (node (lf 3375433) (lf 9003074085033454960744) (lf 3375433) (lf 3375433))) (node (node (lf 16040468647) (lf 7600896314765679738910) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 116010288283660) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 8707691943194918322190) (lf 69826572574799) (lf 69826572574799)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 13086556184) (lf 1335431) (lf 1335431)) (node (lf 7583703081) (lf 900806795349000222) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 122607358967856) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 1062930883168141332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113810124955783) (lf 1080963973643788342) (lf 113810124955783) (lf 113810124955783)) (node (lf 11511308769138242404392) (lf 1080987063388209192) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973385289) (lf 792708304429219848) (lf 5973385289) (lf 5973385289)) (node (lf 16712130745) (lf 8560118002699601379364) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269907) (lf 116561319805012) (lf 1269907) (lf 1269907)) (node (lf 12953526449) (lf 8265060181606887161914) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 1098953083654209544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 8560145030894435418160) (lf 3473695) (lf 3473695))) (node (node (lf 57727112241161) (lf 109959619084312) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 9150512914241415659596) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 1098975073886666764) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 131952334995480) (lf 10000343173) (lf 10000343173)) (node (lf 12550824083) (lf 1116979577463177246) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670284) (lf 1098994318561935396) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 93469226270762) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1225023082331226120) (lf 954870335869190202) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 138001528610987) (lf 7527136373262611120182) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 765699906710355976) (lf 1007709) (lf 1007709)) (node (lf 7852499005) (lf 792724797909237798) (lf 7852499005) (lf 7852499005))) (node (node (lf 34636696870935) (lf 900806791724777496) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926681115943859833552900) (lf 9150666026733141884986) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 792714901499052044) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 882806686598266936) (lf 3162419) (lf 3162419))) (node (node (lf 1053944578863022218) (lf 1117015860944044056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 1008919574685155406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 936856480001851404) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 927848736225869854) (lf 11208351879) (lf 11208351879)) (node (lf 134152768077988) (lf 1008908577555300392) (lf 134152768077988) (lf 134152768077988)) (node (lf 134704470204565) (lf 1062965521945559082) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 130852622024764) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220741) (lf 1008913531800387648) (lf 1220741) (lf 1220741)) (node (lf 69823350956091) (lf 9150503894947532996662) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 8560027915313891016712) (lf 1728715) (lf 1728715)) (node (lf 16644964544) (lf 792726996932493354) (lf 16644964544) (lf 16644964544))) (node (node (lf 303139) (lf 837769590141796376) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 7822347334334842257472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 792723697592205324) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 1071971067906097212) (lf 3440961) (lf 3440961))) (node (node (lf 7315267597) (lf 6863008537417445982238) (lf 7315267597) (lf 7315267597)) (node (lf 1062970472298815684) (lf 1004392885984198664) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 893005) (lf 6272631653468280750094) (lf 893005) (lf 893005)) (lf 3457393))) (node (node (node (lf 13422895236) (lf 113262784528424) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651925142) (lf 1080973869248479272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 127557509644348) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 8560036937906308562980) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 927853686511222860) (lf 12282159239) (lf 12282159239)) (node (lf 12819325087) (lf 7379562422871689527354) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 7674638242969750470664) (lf 1843421) (lf 1843421)) (node (lf 3490065) (lf 8707718980185845383210) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 1080966172666970136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7822347338732888768584) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 93462515236876) (lf 7047274535) (lf 7047274535)) (lf 3244363)) (node (node (lf 12819194023) (lf 9150422816960100646942) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 14160461836) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 1044913185855340558) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 107214597963800) (lf 1597579) (lf 1597579)) (node (lf 4362477609) (lf 9150503881753393463326) (lf 4362477609) (lf 4362477609)) (node (lf 114912858317001) (lf 122608298491966) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129454063665) (lf 828752502127525924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739465) (lf 1116999922186387510) (lf 1006739465) (lf 1006739465)) (node (lf 16711622839) (lf 131949851967528) (lf 16711622839) (lf 16711622839)) (node (lf 8120967257) (lf 1062924286097981448) (lf 8120967257) (lf 8120967257)) (node (lf 16712016057) (lf 936838887815741476) (lf 16712016057) (lf 16712016057))) (node (node (lf 10671579275) (lf 123156242088032) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 7822347331036307374138) (lf 1597507) (lf 1597507)) (node (lf 15101206689) (lf 8707800026287440527368) (lf 15101206689) (lf 15101206689)) (node (lf 3195173) (lf 7674728336952530599984) (lf 3195173) (lf 3195173))) (node (node (lf 31338833158153) (lf 1080976068271767576) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 9150539935839179931724) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 936849882931986444) (lf 136904835899593) (lf 136904835899593)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 10939777048) (lf 13221666949) (lf 13221666949)) (node (lf 8929061901273685835922) (lf 918834384642424872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942163) (lf 1062965521677123622) (lf 942163) (lf 942163)) (node (lf 8892402629997261095088) (lf 936845490254381104) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013707411) (lf 1116999922454822970) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 8855301946572114755638) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 855771899257929736) (lf 679963) (lf 679963)) (node (lf 1711434935858593852) (lf 828753594928267302) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 10551960982613777367054) (lf 1080950779503951896) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125908377215173) (lf 7600959383852160712768) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 91270202834956) (lf 1925283) (lf 1925283)) (node (lf 3326259) (lf 8707718987882426777656) (lf 3326259) (lf 3326259))) (node (node (lf 7315267627) (lf 136347898544152) (lf 7315267627) (lf 7315267627)) (node (lf 100344827939107644646129676) (lf 8855446078252865290324) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 1062977062656868364) (lf 16846282987) (lf 16846282987)) (lf 3309923))) (node (node (node (lf 1122313) (lf 1116999920575774750) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 900825483422728232) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 116010288382000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114405) (lf 1062957274937262148) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 107215269642304) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 9150512902146787754038) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 6789149491433807593480) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 8560081977201117233194) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 927841584031383576) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 927847084810944576) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 936838887815544844) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 1099008059235991612) (lf 3547567) (lf 3547567))) (node (node (lf 7315365901) (lf 7822239229252087496734) (lf 7315365901) (lf 7315365901)) (node (lf 61028331806735) (lf 1044957718224109576) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051044) (lf 8707601871202370748430) (lf 131957302051044) (lf 131957302051044)) (lf 3506547))) (node (node (node (lf 11476885643) (lf 136352529055784) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 1008918473160097832) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 1062965523287736382) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 7674611236765148987428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 1080976073842098252) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356260921) (lf 8265006138411358617658) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 9002803816279254106120) (lf 794719) (lf 794719)) (node (lf 3277077) (lf 8707664940288851722288) (lf 3277077) (lf 3277077))) (node (node (lf 15503515783) (lf 918839882200645656) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035269) (lf 927851482857455688) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1044928579017981964) (lf 16577781927) (lf 16577781927)) (lf 3440973)) (node (node (lf 16040419471) (lf 7600923336363444011038) (lf 16040419471) (lf 16040419471)) (node (lf 5436465229) (lf 122606285078542) (lf 5436465229) (lf 5436465229)) (node (lf 132507192058063) (lf 9002947934765865107470) (lf 132507192058063) (lf 132507192058063)) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 1071953479747289230) (lf 864777998329970718) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510223439) (lf 1062965520066510862) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796814) (lf 6494019607249497178132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080497675) (lf 900827140072210486) (lf 2080497675) (lf 2080497675)) (node (lf 66524279136297) (lf 1080977167783411752) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826967) (lf 1099005866588143720) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 7674638258362913259556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560971784) (lf 1008919579315667022) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 7822320309438543102010) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827023) (lf 8560117987306438590472) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 882802288551755824) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 1116998268757737496) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1008916276150272072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 96761050169356) (lf 66528037642313) (lf 66528037642313)) (lf 3440975))) (node (node (node (lf 1409359877) (lf 105564055535640) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 9150539910550412492830) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 950356289404665892) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194345) (lf 1062939682751217700) (lf 16175194345) (lf 16175194345))) (node (node (lf 5436219407) (lf 900822184887869498) (lf 5436219407) (lf 5436219407)) (node (lf 34638710399027) (lf 7600896327959819272246) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 6493893499862860808200) (lf 15101272277) (lf 15101272277)) (node (lf 1007723) (lf 8707718976887310499876) (lf 1007723) (lf 1007723))) (node (node (lf 14832378005) (lf 131949851967555) (lf 14832378005) (lf 14832378005)) (node (lf 1630403) (lf 8265096210403906191418) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 738668406630367244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211559) (lf 8781587024572645507120) (lf 3211559) (lf 3211559))) (node (node (lf 57727649128457) (lf 1117005965339246616) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 9150666036628746534988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129425608) (lf 107756703416332) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 878301993499017246) (lf 2617368583) (lf 2617368583)) (node (lf 16443138213) (lf 1116992771199516712) (lf 16443138213) (lf 16443138213)) (node (lf 1744981) (lf 116009885728810) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1044936279357980728) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074117) (lf 900825489529700416) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362575931) (lf 8265042165009354391606) (lf 4362575931) (lf 4362575931)) (node (lf 1827037) (lf 1071944681372106760) (lf 1827037) (lf 1827037)) (node (lf 14093884494345342271550) (lf 936839987327369254) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140627843104910) (lf 105557411561496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7822338331541218279556) (lf 900825487046672448) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 104464342564876) (lf 1876069) (lf 1876069)) (node (lf 3211577) (lf 1062953972912341052) (lf 3211577) (lf 3211577))) (node (node (lf 7315365931) (lf 918821190502776862) (lf 7315365931) (lf 7315365931)) (node (lf 130306960662733) (lf 1117009264277127252) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 87970460172302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162479))) (node (node (node (lf 2751668233) (lf 100060054863912) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123407855638) (lf 1080969471201902632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680007) (lf 116010422599730) (lf 680007) (lf 680007)) (node (lf 8121147507) (lf 1099008062188847212) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080563219) (lf 1080973869248479267) (lf 2080563219) (lf 2080563219)) (node (lf 12953575611) (lf 954863185017077814) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 6494019600652427411464) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 8707691958588081111082) (lf 3293443) (lf 3293443))) (node (node (lf 10773348921001831055364) (lf 100064014286872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 1008911878103760960) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 792724797103849484) (lf 15906676901) (lf 15906676901)) (node (lf 3293509) (lf 8781695128555888640080) (lf 3293509) (lf 3293509))) (node (node (lf 16040468651) (lf 7084387480700872769566) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 116009617113100) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7674638246268285353998) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 107215269134371) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 8265042151815214858270) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 122606687879206) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 8707655917696434176020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113810124955787) (lf 1008913531129298998) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023577) (lf 1080980466318344232) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798002143725928598) (lf 87970057125896) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496542763149099064) (lf 9002803831672416895012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3959676955) (lf 1008922877850550356) (lf 3959676955) (lf 3959676955)) (node (lf 12953575601) (lf 900822188511789114) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 936823494652952584) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 1071953475719888944) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128487) (lf 954873077803057176) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 7822347340931912024140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 1044931877552914444) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 113262784528408) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 1008893186406088734) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 122606552842276) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 1044926383753330726) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5436219401) (lf 927843783054745658) (lf 5436219401) (lf 5436219401)) (node (lf 94905178124558541550665754) (lf 9150422830154240180278) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 666607515668217864) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 8781713118765142343716) (lf 16846250171) (lf 16846250171))) (node (node (lf 14765211796) (lf 819741997224149016) (lf 14765211796) (lf 14765211796)) (node (lf 46734143692805) (lf 8855446063959214129210) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 1062927584632881164) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 9003074054247129382960) (lf 3162411) (lf 3162411))) (node (node (lf 12550758539) (lf 1117009263874179096) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 9150539936938691559502) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 130849266171916) (lf 7315742795) (lf 7315742795)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 900809546275553310) (lf 11208302727) (lf 11208302727)) (node (lf 16443187349) (lf 918836583665713192) (lf 16443187349) (lf 16443187349)) (node (lf 102762089264516544363790356) (lf 950373881993625642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 107762877497404) (lf 7852679253) (lf 7852679253))) (node (node (lf 1243039678253408260) (lf 927848738507571264) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1564735) (lf 7822338321638029361206) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 6789140484234552836104) (lf 1810587) (lf 1810587)) (node (lf 16711950529) (lf 8707800042780114944038) (lf 16711950529) (lf 16711950529))) (node (node (lf 123708011454623) (lf 123151745089560) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 134151156957196) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 1062957271447273532) (lf 3350935) (lf 3350935))) (node (node (lf 7315267621) (lf 1080950779504033822) (lf 7315267621) (lf 7315267621)) (node (lf 1062963875027697860) (lf 1117024657439916144) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194637) (lf 1071944681774759950) (lf 7584194637) (lf 7584194637)) (lf 3342703))) (node (node (node (lf 9195012228) (lf 107215269134376) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 927851479636181032) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 116011630624828) (lf 581655) (lf 581655)) (node (lf 8523800691) (lf 6789149506826970382372) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282159251) (lf 1117002671837872200) (lf 12282159251) (lf 12282159251)) (node (lf 12953575583) (lf 9150666024534118629430) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 792708305234821128) (lf 761933) (lf 761933)) (node (lf 3375377) (lf 1044928579018129450) (lf 3375377) (lf 3375377))) (node (node (lf 10846928731713944436742) (lf 927843783054671896) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135754527527676485877828) (lf 8855355999663247949896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 792726996127137804) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408201) (lf 9003083092232709718120) (lf 3408201) (lf 3408201))) (node (node (lf 12819243151) (lf 7822257243650597011486) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297806) (lf 122607358050316) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 9002839848374808018958) (lf 69826438324303) (lf 69826438324303)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 100059182293016) (lf 1597575) (lf 1597575)) (node (lf 532529) (lf 7600977379558972555294) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 116010826072120) (lf 6510223433) (lf 6510223433)) (node (lf 62129722695761) (lf 747687708834709540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 1080971125167358006) (lf 13892706439) (lf 13892706439)) (node (lf 11511308765289750265880) (lf 1117015860944044072) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901717) (lf 828737101985054728) (lf 8120901717) (lf 8120901717)) (node (lf 16712114409) (lf 8707691955289546227748) (lf 16712114409) (lf 16712114409))) (node (node (lf 1269899) (lf 1080987066810892384) (lf 1269899) (lf 1269899)) (node (lf 12953526433) (lf 8855355991966666555450) (lf 12953526433) (lf 12953526433)) (node (lf 15101304993) (lf 7674701293364533772296) (lf 15101304993) (lf 15101304993)) (node (lf 3490079) (lf 8707718983484380266544) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061861) (lf 927853678659469336) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181279307) (lf 927853681880711244) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803303) (lf 97860561813516) (lf 136905372803303) (lf 136905372803303)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 131954482479128) (lf 11074084997) (lf 11074084997)) (node (lf 16308986035) (lf 837769590141796392) (lf 16308986035) (lf 16308986035)) (node (lf 1080987069898670280) (lf 950352991003951142) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175145169) (lf 1062942981286101034) (lf 16175145169) (lf 16175145169))) (node (node (lf 1225023082331209736) (lf 1008913531397734458) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 102816351084699) (lf 7600923349557583544374) (lf 102816351084699) (lf 102816351084699)) (node (lf 761883) (lf 792721504474628104) (lf 761883) (lf 761883)) (node (lf 1711434936395595868) (lf 7674638259462424887334) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10551960965571011592206) (lf 918821190502694936) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747322053) (lf 1080966173606936634) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 81367887151116) (lf 1892547) (lf 1892547)) (node (lf 3195187) (lf 936849882932019256) (lf 3195187) (lf 3195187))) (node (node (lf 3288686629) (lf 123153758814232) (lf 3288686629) (lf 3288686629)) (node (lf 100344237589254090412032012) (lf 9150666037728258162766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1062957271447273484) (lf 16846266603) (lf 16846266603)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 954870333990141982) (lf 13355835527) (lf 13355835527)) (node (lf 134152768077972) (lf 1080966172666970152) (lf 134152768077972) (lf 134152768077972)) (node (lf 9003002018649834406084) (lf 1071972721200316458) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114419) (lf 134151156957244) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408773) (lf 1080969474624847936) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211743) (lf 918834387998048310) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 8707601867903835865096) (lf 2056403) (lf 2056403)) (node (lf 16644833472) (lf 7010555475006696325162) (lf 16644833472) (lf 16644833472))) (node (node (lf 319523) (lf 864791188308672536) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 8265069192104676802624) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 828752495148040204) (lf 7852564517) (lf 7852564517)) (node (lf 3473729) (lf 1098992666072973372) (lf 3473729) (lf 3473729))) (node (node (lf 4093943821) (lf 7084369466302363254814) (lf 4093943821) (lf 4093943821)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 6493992582353198022670) (lf 132507057873101) (lf 132507057873101)) (lf 3482023))) (node (node (node (lf 2885804043) (lf 116561319460904) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 1117002666804314152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 129756532932668) (lf 1827033) (lf 1827033)) (node (lf 16712130791) (lf 8707610890496253411364) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 954875282128011340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 7527136375461634375738) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 8560081958509419560968) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 8707800044979138199594) (lf 3522833) (lf 3522833))) (node (node (lf 10847144912192639614982) (lf 1116994970222805016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 8265069196502723313736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 855777391849848844) (lf 7449927751) (lf 7449927751)) (lf 3342667)) (node (node (lf 11476983951) (lf 837756400565698590) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 14965768204) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503584176538450182222) (lf 1062927584633257998) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 102258473984024) (lf 1597587) (lf 1597587)) (node (lf 7583703081) (lf 918821193858514974) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573325) (lf 127558315409512) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 90170691387428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288457229) (lf 100066497904694) (lf 3288457229) (lf 3288457229)) (node (lf 136902151184567) (lf 136347898544168) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 1098953083653816328) (lf 6510288921) (lf 6510288921)) (node (lf 16711884985) (lf 1044925280483246116) (lf 16711884985) (lf 16711884985))) (node (node (lf 12550660251) (lf 123158389571680) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 8265069188806141919290) (lf 565315) (lf 565315)) (node (lf 8302034753247350751392) (lf 8781587002582412951560) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260709) (lf 8560172052492199690288) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999397) (lf 1117004865827602456) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 954875279644983372) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803273) (lf 1044936275599491084) (lf 136905372803273) (lf 136905372803273)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 8456265752) (lf 13221798021) (lf 13221798021)) (node (lf 12416606373) (lf 927841584031383592) (lf 12416606373) (lf 12416606373)) (node (lf 1745107) (lf 950356289807319082) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1062946279820984368) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013756563) (lf 102263037575203) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 9150449851752004452406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 882793497022201864) (lf 1007691) (lf 1007691)) (node (lf 1711431637323710524) (lf 7674674288259443916838) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86441664369572064459407374) (lf 1116979577059786776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 93469226123276) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 8707800052675719594040) (lf 3359031) (lf 3359031))) (node (node (lf 4093992997) (lf 819741997224230942) (lf 4093992997) (lf 4093992997)) (node (lf 100344827939109294114897932) (lf 9150593983432754987092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1071986461069115404) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 1677795335) (lf 86869874597918) (lf 1677795335) (lf 1677795335)) (node (lf 34638441930803) (lf 918839882200645672) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 122607358148656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 1071964474192019524) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910035) (lf 918844288233209928) (lf 1677910035) (lf 1677910035)) (node (lf 69823216705591) (lf 927841587252805686) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 747672308961034248) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 8707655929791062081578) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 954863182198259736) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 8265096213702441074752) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1044925280483049484) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 8707908142365311565886) (lf 3178821) (lf 3178821))) (node (node (lf 11068532865974057385996) (lf 8264961087021922041886) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100949364644900102929465414) (lf 122605076070412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 747675607495917582) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3252619))) (node (node (node (lf 13624500363) (lf 8456044579) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 1080976068271767592) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 1062965524495695952) (lf 1728711) (lf 1728711)) (node (lf 1117028513516142774) (lf 8560054952304818077732) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10330573011789929414664) (lf 1117004870861127756) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356228145) (lf 8855301948771138011194) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 7674647250169005228040) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 828759092486406192) (lf 3293461) (lf 3293461))) (node (node (lf 127005875298439) (lf 927847081589604376) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455598217) (lf 8855392028460266979400) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1062942977795899404) (lf 15503777959) (lf 15503777959)) (lf 3457357)) (node (node (lf 16040386703) (lf 7822284265248361283614) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412361) (lf 950352989393338382) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 8781695092272004923406) (lf 16175194343) (lf 16175194343)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p29215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ca3c7c6a50cd210ec24b86530f1d421e82886869f073e0c09c5085899a133c15f50838876194c2284fff8a123ffa840c2c9060541fe08c812aa0fb19a416a8ff8a0f704e47e98306a0f33f44182478f88a21e3c3ca87f70f661f8c40287fd0d0e1b0430586b6a0ef3e743f150758cd23faa7efc4fd093a13a47ef4fb7887e3eda839c43b065a113239fc8030e7d41c63f1868aa0df403c3f0479990061e64239506da02e0c1a7dac43f1f6941ae2619002a0531a9481490068eb71d743ad50078e06401c080506990121e263eb8788a0cf01a408242bd8a060b8c15e50658d86404428850578a0a053482b500187224002831c22f04ad4186172831aa0bf044c80d450d89361054286505d88861382800c2f1057e0b0411d9000a0b7105c82cc0691f8d415e07982f71ef141560468020a0a7112c07f505188da0dd2827c6a52005413623780fea09701a407f4f7f8a123dfa15ec6a5057a3dda7bfc2e91efd40a6401880120111c3e3a8875910061ecc38787b1205204e2824cffb01c21ed409c87198eba1c623a0c7e70e81411e08090458f5a410e3f38706a08319dc33a8544a07f13d481a42bd857a400a81ec0d300413f567ea8138a0771fdc3fa86bca0731d443ac88030f661c3c3d88139096e14427fbc2d91fee40227e8cfd11001407680e870ea02b156c2d24cb1887e32c238bc717202a0c1281bc43f09ee116a81ac43f08b540ce19b8456a063156c2ee502f887e115a816c7b30f6140ae7c3810080eb03847f8407380e6001c03a502988ca1442813c06906e1409632b865d0a89408e11782baa0431aa416486baa03f08bc15f4fe18a023f8280ec8030f51406e28482ed01e605127f0c5110f52200c38788011fc13f9624c843b1fc940667bd8303202f1ec480ac7b30eb13f9e7f3878ea0271a947bd900320231ea4807c8031001403633c80f3201708bc14e8274a013140433982d90d85401e061812aa00b1ea47bd50038a0219cc17186c2a00306c42a24fff85e603cc7bf4ffd896e1aea7fdc49f0a213fe63618ff79002200c3a883029feb0d5c1c74ff38fee1fd27f8c50305a6043c09c4fef8f2a1ecc3fe86ba8edf1fdc3b747918fce1e427f6c43b092611447cf8f7a9fd714043528fcf0d863fa63fa8fe78fee20127f2c45102023f8e3c787f70e093f8609c84710d853f7e35d85111f333e643fa4fdd845e09d27edc7b30e2d3f6602e80b49faf1ec43d987ea9fab0c0c7e9c70f1fa3200c3a84fcf8d4a1aea2f2c5050bc93f3625484f908b13f2e27b833708b115fe14784a5020915f62bf857d091d016e0af857f00b51c963f581678f661c2a0aac15502cd1c7e03e84e082e305543a287490fde1f34392871f02e205bc290800102cd1d9e3d387669f9333ac38d4fc78ebe334c68781d719353f161ad802080b7016c0c045bf807a16fa091c5b50bb90486091812100411b7636e80049f87048415f4fbf82ae098411546e18dc20012690c5670bb934762dc85e287930f241e184e08ebf1d7c67a8c9b03a2343a39ac7ef0e691c3608286ed8dda1c3268bc4db07a1015e02b848e869b0c941a64ceb8fde1c922dcc5b70b7213820bfc545004205fc2a280210cfa03d413c46df8e6a1b7c37c80cc8ebf1d7c64d8d0f038a0784675475f8ebe343a670c0b904511d7e6708ceb0ebe34842b58c9b03ba34742dd86330bb933fe08c82be99c3071464d475f99c233fc682875f04c6345c6878c9b03c63f0a7dec325007e15b41a44fbb8a72177268cc325007e15b41a5475f8ebe3382658c4ab08b91d7e7dd8cb119fe34147d98d19063e1554018844b1f7a346c342857503263efc39286df0ebe1efc19a8591075218242e585e11a393efe68281930aea1bfe0ab81708dd31ba437f4fbd9a1e3efc7de8c9a9f7f158464d8d0f1f7e3f047e1c1c519d51cbe3f7872e9f8316ec2ee4fbf9a1e326c3178fbd83ba34727ddc15d00763eec68e856702d51cde3f887369f77326c0ee8d0e87ab11f413c43cf87aa132c1e74fb99f4204ba7dbc4a91f6b13e422d47638fbe1d8a67fcfb31a323edc011803b196208fc1268cff1a42343c0ad80b90c7e112c0668fb50df13ede0ae816b049a159c6908d0f0d6634727dac6df0e6a08b415582a719d6078c68b4fb382ba00fc2b6816a9f63171403f81b48bcb13c4253851e8bc3178429585e49f5f200c3874fad851a0a0c147894292af0a1c14889569f5701142ba817295372a6c3298a8e9f4f3e9c4e28a130b1228427d4c7d70ee53e9e7d389d10b0e273a7d3c58b0b1a28c22d5c6370b5316ac29485a89f4b063c0c18cd49f47141420f839d07d9050e08981429f23141c7c845bd8b7a181a1c8c6af0d5a151208ecf8102920474010438b872211e41c545bf864a11542b4834c8b7b16fc2de84e09f43045408b80209f3f1eac7cec7f70f1d3e6e08e80809f331fdc3d543b7872a0eda7cbc3a507e511ae238846b0d853e562838357073a10741f64f938a0a108c7c8c35707e13e3e1ab850508460fb27c6c39d07953e2e66d8ced032633da7c4c1051f0f1c3c40187029f0b140c08786ab02763e0e36182bd8e2e1ecc40542bb857a137c15d4f8181da046c0a44f7f823e05127bec4a505121a2a7bdc4fd092613942884f79822605127bbc0eb02713dd627e841b093e14527b9c4e709fa10447b8c49f0a19) (ReplayFast.packedGroup 6 0x19a436150d58c964352861c2892185451e1ab83eca28b0e841e6514381ca0a2408251418cd2419289fc35107c144f62c8879d0f8144ee01c8346a273161c84351378ac6177289ac39f09c11f7607a87dca267202c7ed813ca26318041f7512f89ca194c7bd8f9f9f3e1132896cfaf026d44ae8088510a2533e743d58510a24f1dfc3c95125889e3e743d5850ea2470364331512181da008288fc2cf223b19a488dc6a50d8544662e5861ea22f127c28a511588fa050a670cce10719444e11880c0a0ef41dc2265071873a0faa7f2c4990ca613b42288fe51f3a11c48385111895e443e27a851ea21b1aac16e8f82a2170e541f0510989820f82883c4e50ca643be2878f9f08a143b607680c0a18b117c7de825aa1431b9c3cf4fe39fc603fa37cc6dd0df140e62e081b49fdb194c7be4fab820a410c3d685149f4b0e541ef4f85845e09c2670c4890d41255e2e483d090070f0427047f786ae0e1a3f8c28521d91fbe32586b68fcf00d401c84588fcb014424747df868240ba3eec0ef00411f5e27f90ee8f9f13f481c470f89fa1c3a08ec50902391f3608790a08f8f043c86247c589ca3fb23dec2e11f091eee14689568f7306347d247b782b633823d9c1951f5504ee281813a82df055c0b7451589fa1452115c15b045508b60ad822c8453056c114417382ae05ca0bbc15702ed06b60ac81ac86630c7c1984333863e0cca19ac31f06690f8627f83e088a310ec228444d88761132289c4fd0a251b0e28086c2827f140c09f41378a0604da09ec50302791b1628086c48d83140436046c98a021b221f3c4ff07cd0f9627f83e487bf13fc1ef43e389fe0f8a3cdc7b30f351dae3d9876a8deb1ecc37a46e38fbe1b8a3cec7f10f391b863f886e08ec31fc43b046fb8fe21bea38ec7f10e391dfe3eb877e8e671f5c39946f38fae1bca239c7e708e51dee3f387e48eeb1fdc3ba47778fee1dea3a7c8030eed1d36401874c8dd71d3c37547a78e9e1f3a3d2c74f0f891da63a7876886ab1e9c1aa47498f9a1d2237ec7cd0df91e863f787a08dbb1fbc36e47a38fde1f1a320c7dd0c81149e3dd85268f431edc293479f8f7a149a3cec7b90a4d13163d184c48f371e9426247778f3e13123bac7a1098911ce3cd84728ed71e74239439b8eea0e6a375c77707350d563b58354800b1bac00246e58dca0012371c6e300094416334909d8d56043c84e51038aea05d60ab81748a1b13f4286510181d604e62818138a1ff127c287c4fd0a1d40ce25484f720651b1e28086c69efb19b47be4fcd887e3f320a1c50902853e5e2838f96868b0c941a2434b864a0d2a324c4430c91030622280c082d705740b5418182be060228fc5050a3d117e21f845e88b310fc22c445d887e11721d3c329074d0d1e192834686930c941a443ed8a0e0fb20dac16103690fbe28383ee87d7141c1f543f18a0e0fc21f9c50707e5334e3af8cd2847b058c11e4f798a123de20a2c5090289051e28481468f6312b43d8509585e6425282fc14b20bd3ec60b08fb09f0314247c050fd86760f32845c669211543ee01c83cca1f300e403750f78962167c35050f5822643ce07982f7029314240a443738b060dca22dc4ab09f210fc06c845aa1e30d6424750ef826e13041f0445b8cbe116a876c0e51ee3127c27e8105208a3dc2875c49f0e1a3dea874c39d07a11c3638687b4a1cf41bc345455d8aba198c29a85a288af163422b50e58a0e0d5c2474ffb832a39c23f4c2f301e609d23d8c50509e610a428f47818ffa1dce3d987808edf1d743fe470b86a20edc1b8876f0ef51c1e27e8ffb0f621eb43d987e70fd61c1c85f4457887e01b425282910fd211c423681050e121c2c3eb87b30ee61fac1b9868f0656192c22b50bf894a0a44036858d217d144627e8510a1c70a1c336868aa1c31fd435d50a181c242823f4c43f094a0a442c690df0d1a11bc3f487eb0fae1ecc3b9870b06e603f419580c308b1437e252829100da163486ec1050e4a1a3286dc4f3083e0f2a86cc50301c204e286bd04302093f467e88306a1ab030c81a50d38b1a1a32868c75106091dc63f38770a19f411407e50cd8946041285fd0bf020941f628086ab20f92006401850110021b0a39cc7df0e71432e7eb868ca1931aac28082df0ce61b0a7f0cfe108ca118c7c150c7888a123a862c49d0d560b847f050c38cda1a32860c1070ed9113e21d844ea0f7140c83d50bf88e21a3285ec7d10c4142ee1a88374a173057412a50b7865a0dba3c1c2550f06095a373c0050f4e1b9a824c503209142d60708100a167019c0824f778a060b8c7bb47958876030c2284783807605aa3aec7b30f291bde3ae86f6820f200c3c140fd820e119407e50b1a01e1f42857d0430ea940ce21f90329f9710fc7e550ad8b1a1284035835108060dd2855c7b521531d6c18447d58fae1f52853c751060d3e2e75c81a91f15429602e838ea14710947c850a18d5219a484e4fd58a063f52844c68b0feb42243fa4fd385a603841818fd31fe1427e7f98752a13b0b847c1c5011f054236252908ca13741dc3454ff98a023fe284cc1f904e1425e06a8020a07b036c81e50958a1203cc08f8148a127122c2448274a1230e74270508f89ba0f4a832c4fd09d21a94832478f89da1e3a846c10121171c9434550898fee1f8a139c22f05760784138c271091a)) (q (ReplayFast.packedGroup 6 0x3652958d2b11d3e36ac0e68f0aa5634ac46c781cb1abd4ac60eb81d11d114abe12d80bd04794a6e957929b1aea070c6ac529b83924a6a957cdad1d42070477852ada55a07140eb8e80a55b35fc0df8d60a55707247a94ef5a5564ab477a81c51b654ab60e381dd1aed4aae7a38ee903923692954c91b0b0e2392953c037254b159c0b552a3923223942008906a1df124c87752a18dee1ed294fcd3f037e34ea94ece9d1b520734784529b83b639ea94cc1951cd9432e24e85892196144294bc4110836267294ac11f057607940a3525d82964972949c4b30a1d4a3e24580ed01e24a3c1f6529189ce143a04ac095251f023c010528d80ba499a3e1c49f082e01a428a904522850d56190857306aa1f0c2c9528b8076117a944c03b007e1162919c4f9205d484e075866d093a0b8c91986f9a4261442066c119025d010e01390d9027a12f4086810b008611cc06683210df141563bd904320a94a1e3ea861ea47f48fc3d5528589f241fa941c7150f121c4c281808b06a211cc25c83e0a5031294080527f823204b282ac4a520aa3df286ac4bf07bd415686a81008263497c0988f790226051c06b80f120a949f626684cf058149ee7c0927b0292047426e835f07d949ee24580f107da49e61d28020a4ef0fc41f7848b09ba05227e5c4a91f954976089812c826313e492e41298252133c09852758d521aea90dc413243549ce35b808323a549c624f8510a4df044c936c4fb025549ae3559224a4d3047c0a3526788fa122c1c65265883625d2894c67320c943b627291288237046c876526385d2051a930c68b0fea1afa92fc0ed1ef14976089812aa4b70e541f1508d8c964232890c0f12241496624b84a1131d426e329909aa4af172c35e52558b961aa435e52538132051a84dd09b0899449e90b813ea20313ac1969126a05703ac8159100a3330d448cc52518baa1af2925d24b24a6494476a81d71add494e0db81cd039635d2928c1bf0382361a925d24b1d0a35540e28e78a497492c6a981d11cf5493e0db81cf03963bc2926c1bf03863c32925c1bb03723562770cf111b2a07147704383893a0e0a8ccc0692331492625a8510a02340442874383892e12944d5437b87060dec247524789ca1142922d2432482127425284a11321490e2498499092a2642920c9af093e2efa91fc777077548f63399225a44a143a823d0471ee548ee0728100a4730cb422750e78d4a439c3614fd78d163f5c28752378cd219b44b352358cd219b457651a38ca6468a919c4b7096a3e0a918c497245f194c27691a2a45b349465080a91b8948ae20d8512a4530b5c07587cf060547e68fc8510867f0cfc06b8fcca41f483c1c3522785ca08bc842522590021ea2911c6530d154886258859f070d1d1e3b08746a43f01ec010521d81320fca176c2ed05364254117827103ee0aea90dc5cb077534862dd8d20a43319e414f8fdd045e1a8412b8255007615840b55217a2e60f9290ac6a522b542ce14890b2a42741ac3d4521188420fba907c0390699483619484e0a41715ac33152099fda3f5c7bd520780d602d2902c7b50dee02d2901c4e50a1d48063299150a3ff06bc0bc80209fbb11f423d82e51fb91d0e3a187411fb647f64038f76a3f7043c17086ab1fc147e67eb8f7ca3ef019c1488f70a3eb1e7c3b38330a3e700248f8c4fb1f7146ae04591ab07c5444e8898104a3df04dc084812ea3db06c416051eb811602c28f4c08b026d467e087919ea3cf0e7c27d83cc8fe3019c3f8510d81d644328f2c08b227d449e2269127077d478e354874ea3c303ac8efd04f0ce611cc40351b3a36604da8eec35f012e3e8a75fc16f1d7d476e1d083d2a3b340b428851d78116372a8eac35707d5474e25f83baa3a340b428951cf872a1d3a8e6c4dd07a1472e2b4834aa393022c09d512589ca124c205832d224944a68948450a38f0d2c2b283d0a38b05248e1c08d012600828e0c6851c9146fe04291bd88420e74898517786a245da7c6c4211f191bee37d8746a10f01ac2c69086a3770f940518620a37308ec32451b78ada0d328dac7890f5d46ce23783e0a3630b740879100a35f17b48d6c3e507c611bc8d5c4c1026d46a61ab8434a34f403c08391a58d4a17b4360846d07c917ce3df87a30be5468e84d8450a343179c360519f85c243628cec44d23371dbc35b476b8a020394339876b10161b028ccc0e1011603fc8cbd04322a5465627a812ca32710948a35191885e463e27a84ad0a3d463608980f305ee05128c5c3510116462c8a94fe39fc611428c5c77106e946263b88370a09b0ddc1ba844b2099461e07d8450a29f128c325845f06560ddc8a78370a30b11bc082518389b60f4a8c0c03900e145fe254865b067a40ba8bec08502914436087910ca2f7012c038516d8d4a19a48b6517981c245de04587d6a2eb201c0728472a2e71e2438a47958c961e528b8c6a50d8145be238868aa2db17b4360516b8b060e328b4c039079d08ce33d82330c91459e25f86c0a2cb130c36151638e0641ae7d7900f1eef41ac7bb5161874617e41f5515f8d4a457633486c0a2b7400c8378f7ca2b3450c39290c2a2af047c0a45155806a01c2889c6ed101914d629a866281df03bc88951538e261e1c3eb5151a2861c947be513385c644cc801514f88de1a14082514d8b92187a8a5c6ab2293) (ReplayFast.packedGroup 6 0xfbc1af9278882b143420a87af25cb1f5431152e39f5e140c3548ff1021e11a43a750898cd242247e752df864a13e496ac0d908b146d635591b4a59f0b2492a52a99e7636641d98f34a4433bdc79281b91ea5472624f8499121d466e24686a0a23312ac91951078baa173447e4f6d8b4230547b650db900a432e7f986b69ecf0c9419490da89e3129c278902e9bff0cb42ea8db699b71ac42704c79892a128448944518ca61142639cf651e46183c7b34c5989be04aa628c5ed011637fa60ad2a912311ee666d8c150f7239d40cc8ce298770b84618c6c3185f11c409c4c2380ce3dc2610c1652536076495642b38566138260fc40d2201307617091c89837306c1fc840b11c1306e47a83ff11bd3066007801700dd305666d8cf71d12061c75c4c13864a0c9c9104c0f8956303627c8458981312ac22c4c0591960cb44684c03920623cc196891498030a3c940445189da466c2284bfd882644625f2c4250fed2f86278845897bf11541a546bf8436187a35cc6b9096a1afa30fc5cd0c3d2f7624e910697ab12d4261904897a71c6440686c48f67090c6144477848611dc3d949db881a2d023d9c5050a12054c3d945fb8bfe17ec2a244c787ba2ada23bc4c708ee092c269812e88ef276c23b816a93b715ac2b092ea88ef00ec967424384860c3c12181e325e6304c5f08c1a848711dc12192e888ef3074121d30f13b6141c1218b5d0a12281c5ee92f317f9090e4ed8bdd059e4c3c28384d309a2142412181ed03d607841608c0118b22f7c60182e113fa18ec1ee8c508487276c167930f09a61344284824308ee4bdc4eb82bf17a61424282815318112f4e120932088ef276c16784850a0a121c284827904f6090498d424393b60b3c98784850a0a121c263847705c22f4c980827904f62bf413e92df053a08fc1208243160225a481a866901c22bec27290eb219601745ea8afe97a70b8c167850709a6134428292f7156e2aec16081e703ca2f4c55e808b080e18ec6024bd385c6141c5f28ab693b72f741678bd3181a306496a89db05c2305497149db859e306496a82230a0e142460781e713b530365e98bdd181a30660f08c0f8632304a606c2cf25aa30346078c1586322ff65fe81e51825303e28392e51649303616792d50a12303a5e9c2cf09a613442849301058207845e98c0d181f30544f24c0d981a134c26882cf0582079418c8bfc981b2f4c26984d1059e0b040f093010a0e305456f4bd389a6134416782c103c207940f393010446141c61082e3062a0c645fe8a3f1832303c0c8818503262f4c6069311183d3086283850913b7308460a89da9843142460a8c2113c1305618a8319181330641318c0e97cb17b40458c0897bb2f7418c8be517c307145f04be5a6062f7626984d1059e06ac1608485090e4bdc5ee827904f608fc5f28c2f03822fda5f2c1bf038a2f925eed30f09a6134416781ab0582141c28481ed03d62f745ef82a918f2089460a82e113fa0f7431d8c72982b141c2848a0701162d72601c5070a120b844fe85ed14052f7e283850913ce022c57c4bdd980607145ef4bd7848a0afa3d9cc151836072c606415782ae1eca5eac63917ae308c618819517a92f5e61d8bd703122f7261dc187034230ea990c5050a124c6e0a9931aa63f013c037531d82c206d429d8020a637134c263812aa63314ac0b5463fa1563dea116c63f045930a66148bef17ee072c5f24c29a63230a40e88c2ea63307340eb8c5ea62f043c86c53118ac24c52987d311261d4bae242850508ee4baa98ac03702d54c4e16d82d513d54c4617d92f2a61f134c263812ca61b18e4350530b872a1a948da53098a6e05f40104207809e012c1034bfd81162ff297bc50925ee4c2497792eda5da281a984d2f70a12275c560930785c22a82982c04f0301437607090dca6070c6460d52d5890a121c96a4c1d86323072610c5ed06323082980c4d309a2407a97fcceb25b14436339910c9f933f2496c52fd89362cfa97dc4e923f54bde28492f725f30b6c16c82d513a94bde28492f715620b4c4f252f78a120b4416b89f6a5e714142848152a5bf142496f850925e6270c97ac2e114d54bce28482d325e30b544e952ef85c60b7c4f352ed85ba2c0a975c6a10dad4ba6282850902a63072973c6130ae2164a96cc04725b14b96283850925ca288416f89daa5cb141c17082dd15bd4b8e2838b2505c62a9a970c2df05c226fa96fca4b13824b7616d8a5aa5b7011c0b952d98af205ca96bc0470aea05ca96ac29b04f14b4e203841b150d4b46125812ea59f134c263812ea59b47ec4a252cb8a261454259846107c1480e2499202a59305cc963c593258b1e9439652c38096026a960c5670bc54afe04c90948bfb17f41ae83ea9f3713dc1ce84210bb20d041e5408f811e3e6a95ec34f0bce0fca1c0c3810abe00e41a54ce1896233828f5c3fd23d5440624a9100a577126c1ff850ea573126c28a501d88c211bc287901d027146d620285ed25721b04231846d0a1e46d41ef52b99012202c3c4902d07be118428752b79b0e3a140ed8f0c9f7f18fc7df45df8b76159c2ef4cd5a56e3a5473a819119a94ade95b8185033a338a95bcd07030e3b0295ac49d250e145294cc7d50f5d4a1e94387ae99b7336c0cd818f034e332266dd2990342062466d5299a5323332959ce8f03ae))) (q (q (ReplayFast.packedGroup 6 0x290c85986ed0fda48d434550d38d4a428e345891da71e1f8a19ec7072736434c94284a91f6e3f3419e92df0cb20a440708a55021e1f3448e938b0fe63ebc09b808501162ed42fd90a2a71713bc9c35285852203842818a55021e1f343548bc1267a1c4409b8085011641345da51f980f6082a8fbc2911485434e14887072762290a423c84707e2431604b8020a0ab13e482a47078e0e47dc8fc849d250a24d4273840b0a1e19b449a87ad0ef6434c3d583a924e6192c329893909f24312869c27d21a54a167b987ad208610f43e1806713893fa67f49386a3f34a1424e84e70752104428787a9201e4e549c8904f0c96194c8fc89b0a65f13e422f52859ee61eb43bd8f7d0f523ebc8d884e7093a1be494287c3161d4a16325865307524cbc8fcc4f9218a0c5c94251f78e0e4e2c8fb849d09ce104428787ab24e6192c3298fb7127147de24e84e723f20394273864b0ca63edc20891f713954e567d786f9272746c44bc538ba716127427393930c96194c7db86f913614e2e24e84e71ee61be43d6877b1efa192c7db8653265f03ac3d690432765434e869892ca4d7139c9d187c712e14136212932e9f3f1d742264707a7361c1c7cf904d125e0ea427c829b272941369cd8f9f24d61c1c9c584f9093a139c4ec841100d2143c3d587ad0ee2410c826526b8e0e3edc3258411274e3dca7cfd39b0e0e3e7c935938b893a139c208850f0f560ea427c829b273243121eac47b07a949ae27c849d09ce104428787ab0f5a1dc482193b70cd247ec9dd926b27162a8a9ddc4f901994ede24e84e70822143c3d690430ee21eac27c8acd12ce4e2e034904ca71306940d480b4a70f1aa49dd40ef822a03ba7cfc70727163eda383d3870e0e3e7c50689dd093a139c205850f0f563fcc9d893bc9f3f4e1c38393a3142a3e7c4a04707a70e4e249db93c509ce47ec4b88b070e0e294a9e2c4e727624f129dbc49d09ce14443d69043276d4f16562895f0e0e2902935c4e712aa49ac4ac53b99fe64e5a7cfc0691f3d4e1e9dc9386a787447435293c19fd24eea9dfc6530d520b2c7ef514b85c2452a9dcd3892762139c24e85110f563fcc9dc93bd945227bc35593bb859649429dcc4e7093a14443d69043276e47ec4b880e12166294a9dbc9b1276b03849d9d0b315254ec617293aca75f019c05b53ad823208bc842812ea72f194c9cb53a38ca64e8a9d5d0b314814e1e20884e7093a14443d58777270e2b6656c93a98baa020c1dd4ad987260e5499d8ad8a74f49cc3d5533b884a4cea826d14f24e53e7e24e84e70816143c3d690430ee23e7c196904d06e21a142378f70a74b19a457853978d4a4e5a449c893112e00828d4c38d23520e2a9d1c6a5093a139c28887ab271f3fcc9cb50558952415299ecff31f3a13bc24b8653089a4e3c99e4f9f88160cb47cf850ea7430fbc1f9835708714e7e2ea86b8a73b0b2c729539b8d021b4a9ccc64b24e54e5e2ea86b6a72b40d49c5c64b272540d69c59034a72713bc24e851127234e343d5538f875a1ada9c6c41124e54e2e25490c4a71310449c3c4ef093a14449c2c7ab2707194c939cff30eee13bc2ea9272a7033ef422f537f88224a429bec15d04a54dee07080c323dd49ae20582e124d54de685a904524e14dde10c8306a6eb038484e530985ae0b4c55852f9a5f24c244fb5373a13e1ae2967c4ef05924b3c84f83049feb12b42118ff4a6e3393428e8f42a6df1e743e4536d872a022c09b917307c14dae32586532646294a9a8d3511c894da61649255213e0c22815c2d701c20a3c8a88f7d0fc21fb47d7875b20554d9e070828f05b64d7c88e88071016410c7ed857f014604f2815c13d01460c1a801c0e5020240ac38184c3201e400a9b2c2c71fa54d8e08782d320f54d8671f851d1e494d5e9ab8e48a6b34d6472951d3896a474a9afc66905b60c1c83d8751098620029aed149098643629adce390a3a3c229acc51d1ea53e1e16980e1262e3e1c2bf53578a3a3cfa9aac2f11f094d4e27a84a725a9437625290dca6a3147479b5279821e0b4c1639278a69f1a1c9a6c7f50d6d4d2e74591431dbd378e6fb8ddd037e378a9a4c3270882123a83bc49720ed4d1e6ca844b1a694d1629585330b4d4d0e0b1815f04ed4d067838f110896382a99fce111e82112c7a4530985a64c2299ec43b09d61dd2344c68908c61a3a99dc60123a94ce62f686c720d2496a83bd0770d1d478e08791e288a3125c228533784b6094c322823c908f02447cb4845908a211c010533585ea49a2996c2d505924cb27f5c66905b63faa999c4f902324cc606c812aa65f18047c8532d8cd213ac3298feaa65712b4211851ea65313bc196909aa64f192c991c4f526451dbe3b7844ca64b11e428f5323894e036481a532181e202ec010531b8b12161c4a4530985a20b544f25303865613c292ac4ef24a942ce25290b2a2a312948a85159894a4562899c0eb22654c060af9308a5df0b64977524d806a01ba877c4e521dd49062dd92c0a28706dc926512f87064902861c493225d190625290c2887b12948a1439b887a1902191c32307351bae19186ea97bf15a45ef52f78d4a4022047c3a5011d496625292589fbb0a6c7ee52f389f645123c7c5010f1d2f862538be0a5d71aac16a9148a5d317b486a86c49fc31a9416d8fe0a4f31c5c09d450d87e2) (ReplayFast.packedGroup 6 0x9ae13582e105ba2bb2135cb3305c62aaa081d23504d61c142df84f502a249fc0814287850e0a441448a408207040c06187210aba09f414d87088abb172c54d86530aba0544593828712e20bac9424b2785224e749b54a9b82a23922384c6530b961c244a689b112be104c10f8589209e42c431147098ca62a6c38482e105c62aa254dc65315262b9c033858922b11c2688e88072086129485a45bf8e0a09ac32992350206172c4d58a8d0b1203849d387090826087c972426ba46a1c14801826b02a2040c2e58a9a8abb2a4c14889b084d713d40a881030c120ea434085bf164e1574128927f0b96030c72e8e271cc6161c2c4826b269a114254dc7211ccd268e30485e08ecf125c841474185122b9a390c1030c120ea42f0470581b248d2135c0330ab20ccc3b3872102a9040e06184ef0d020364135827d13464e8c682865315360a6c4d68ae30cda03845e2904f05c6201c382877b0e82040a682c26b01b2268c13e80c30536485248ec06900ce29c2135c0c3026609ac06c89a327460544682891d20c2194c1398bc515c64f041d55061818603644d1891d026609ac0a88d0504e64f0490a491d93761a9448e427385ca09cc8304d0589de44043298b291a0a2f12143c94d050e257a9e0c28915c624ec5785215a72a48c44d68bc5242a2b8a9dec47b08fa09d2880c4ef0baa44042288bc516520b84828491d923a26b2382c7030e0a403c7ce911d21062f129ddc6430d614ede04583e0a767012c03750518d4a41429d8c5cb1ccd4e9629585390cc54e8e24b84a513594e5633693a4a69b1aa43528a5aa50b0b2c1708f46a50314ac0da4fe39fc625ca935c17904f12c9e5939386a46b478c80151ff81c247a28f1c1510251468e27783bf0f021ada880c6a90d4a2cda86dc2e114a9414686d911ca0071a044d186d29fc70a4452a4b278a5a14e42ed4ad9859625ca4d1c1330da209aa262c50323c509ae135833d098a268c061841117ba036449c49a393461a9406180d915b22f7422883af21852b667b987ad20862b6414889ca95b303f403389ca9347030c06c8ad9145113160618a2f0d4a036448e8a22867b09ac19e89a309892b861fc92909347030c4d180d9242626c456cc41117b9268e0758f730512411494044c5867a131413541038c82040c0ca8268898b030c27784c5136e413c4028f9d01b21c1e1c1908313551316075866d01860a2491880d92502410c8fe8bc087570b8c801433d84d64e6c19e83ab0e0e030c2088bdd01b2257a1d5d39b04d60cf438383ab053613123f7d34d0d15131626282e501b2034406a822f057609c40b093a30f2320c48ff44c5818610445ee80d913610eae38380c301b249ac24e84e70a0625e44d8810f0d5210ec5ee908308a20eac3c884c48e0f1c1c070849d01863dcc3d6904301fe1eac7ce877709ce420c3f780d9082201a456c8ac48fdf3dcc3d58f9d093a139c06190830f5a410c85a829104fa0b9406c80d101aa08bc15d82710e7f058443b91fe8e0f3dcc3d58f9d093a139c061908301c21eb482190b505221c1c88280d914a51c1e7b987ab1f3a127427380c321061eb482190b505220364549433d84d60cf44b089b701861c1c4b9811905ca036411789ab057e1a8c48e47078a06043c17086ab2292201406c9050867b09ac9cd80d501a2036419e84a5018613bc383873f12762b8411782e505761fbc138493b8d4a24762ea84508fdf058448791fe8e7f440439f433d81b213bc07084a501860cf459386531fca3f8c942806916110cf619e84ef01c212943f782e1250a2f045c3865300d23f8a19ec4ef094a0cf43e686a9021e140c5e0933d0e224c5a3f7c7cd0e7f3f945e0470784fa0a6c91a91a315c10cf65998b27223a3f9c841426b8e0e0cf4135893b145e1a94072866d0e7e192c3298a231f6e273486f8a0e8e7f13bc48e8f7c84d70cf4383939b0e7e4e544db80eb0cda0b8c82788070e820b9c135827d04ce089c842831720fd09ae11182e7209e201c3a088051fe61a9417184ef01d644cc042808b13461804105816d04d6089c2ea87ef04ad4e5614480eb0cda0ea49ca82e3209e1a94403915b20861d04325865304ce089c12c93a7270313e47db9380a74f42cc546539581d62a64252866d00ce437c8a89201170e192c7db8bc0a70f158c33151fd8e2647f2886c2890cda1dec3a08f7d04ce192c11382568e7f1cfc4b9910d136d414699e89aa8e7f1cfc599904f0d4a456c403864b0ca61dec59386411f6e414239fd10d05ba03ac14484a509de19b41d485d505964e1c93087f30c96194c39f8bc104ce13e47db845f044e3ef412c433d8e0e0cf44ef93b112760a6c4f882cb01064e546cc539989f213829cac29113990cf6383833d12c24ec49c8c973136e1aa48fbc4ef05c24f0488e508b87264cea828cb090b1a2952682c2e127850cf6383833d20a20a6c34091f721161f345c38a99081a01a42c680731a0e16ac682508ba76203845848b3321164e3e33490dea3ef0a4484587cd22030a4454c508ba7622952828cac701c21294206806923ee04143848fa91486163482890de9fd3194c88047ed89de3fa219ec707067a1fb432586531f6e2b849d88b270f9a2f023f6c7ed09de03849c7908b21661c147f99386a1171294599908b21654e3e52a87cd15311fb607084a52762)) (q (ReplayFast.packedGroup 6 0x40fc14687bd12a540f611092ce9fb317141d34f9387fa0eda5f2c39109c11ef62ea87bc95371ddc9d447d385b644723cdc77106dd119e045839509de140c08782d30d5204ec233871108d21dd237ac0d700861bd4993879a8f7b0b6c828479b89de0b347f58a9b12f11bd62ea86a905920b4c27786bd0ffe1bc63ad83bd842e0c1206bc6f50086035c4c284130086020c10d87bd077a1bc43e985830d7e179c3cd897f104f022c059479b9f263fd40428fd88deb010c06b898512f6161c1dec5cb0826086c3de87d30c45035e021879b095a10bc4c480d71302194c24b86a50cd213bc04185d5272e4d3c3fe85830dea1d74226832b07162f9402e91eb12fd035e3cd804313121a9441388290106175406b897f01160ff43de86f10166084c4a340d7895a13bc99d80d707263ed45f0864b06561adc3c083bc9fd30ff41f0479b80861e6c7f4896881af034c06b84270c02143404b809120793fa6021897b081a020c2ea8a9b1fd22602845c40d072a47923dec7770106175493993830772192c98189808f37010c2778503021e1aa485189890cd20b8488e91050f7a202c234808b0f36422c4bf50a3808625ec2068043010617549c587fd0ee60ee4195832d26a62602830c5e1059a4d6281fc21720c13006253903e8edf12b41ab84230711010e3b78043051e038427a8217019a030c60090430eaa41de1668308a0c30b342ea937306113f161938fc49bf73fcc35c4b63823240aa55cc2cd273d24ee6fd851d1b9d1dbe3b7860911671a0436a476f80861dbc27a82911536298c4598119118224ea459c29114d51e5e08c88b28edf1e5c02190610ede046427a88c11fc91dbe256811901c22d845b1842f0cd21a9483b8ab923fa44cc3b7808b16a941de27780e1094a140c11782f1057e136c99d80830baa2d541ca83fd08ce0eec25e87790efa1e643bd9043069e1a340828583214941860218a9b82322a6a815c0d9025d1e5e021811909ea2a6c81582910f2e2306061812e8f2f038425288c114c613ac91c87970dda412a815c04302322a6c25284ef2056194c8308b470cd2434a830c65309de12941969329089a11b43c98fa9081a409a815c0e1167e2d8c33490df14c52a6e06c88b291832d1c49d8b3e916713d4097484786a245e23f0c42306ae12b49078ff48edf12943bd90430d1a04142c1805d1fe9010e021876e8e4b1d54183466180d2022c1a891970afd010e3308043051e4d943408b2d0daa194c14793650fc20a3c7f280c30ca64d9446288c109de0384252842711662c3c256835720562ac430080ef108e2a6c5f283890b060174347c68f0e4a15fa54dc32b007241dc2c18ff49167194c27780e1094a0cb422687970dda01a42bf4043851e4d940218a9b0ca622ca54dc28f094a19a416d8a9a8cc31a0436a84f5051e4d949919353094e4d9c325902b1562418419f80d901de230419286590cc210bc2fd88470fc32c941fe85d50fc1211e1ab8846a0c32c3c22b8a5a9f3f180431e476fa25a1dbc7ea80e11f3e2c0c3348afb0ca610ec25684ef094a140c2ea90dd21464e5c04187ef269e0cac07d87f30ffa160c3cc86f5069e47ac1c3842315f13e7e27780e10d02043c882846716c62d748308711026e1b5404286011f251dbe27784a51f3e2bec5818af50ca64e5c196876e9f3f13bc07084a5220a4e2c5b18b470ffa194c1968f9ea25b4c8c896935288cf140c233512d8656192c86ec5d509de03843408fd50d6e020c3f987fd23463ebc3b9840d07fa0ef426083930daa436409b808521ba0b8457a919315f143765a3919316b9119e1ca808b07fa4db409b846721971dd438850a39faa17542288b6323ee2bea3f0c4ef01c2129404590a308da1fbc34584c3225a1f82851c08b072a13bc9b683e10986432c3c24fd58d4a1aa458146e58dca1bf4064470789de437408190a313060b342ea870712c20a0c16b80eb1fa91c1e11789b70cd20b6c35290511ff21c1c325827d04ad3fbe33682830d151c1e06180d913561c1c3298feea1bb4e44851d0a3051e437497282db05ae2bb291ac0d92469437686e90a3051e4b960708fd4a1bb437485150b5899a42d286ec4ef05b60b3c147810321ba046411782bf059a1a8c2ea86bd0ffe2a643ad92af84220c2290ac6530d753f5627782cd1fa940ee3a984c320753f5618192151fa9428e08190a305222992942c4dd025d428e07081030752428c55d866d16ce1a94133915b044e4a1291ac6611f69428e08184ef094a0ea491a822f16ce19a435290a3250b192c3298b5f01b24e0412c523582062bf43e68b66a42b1d4c26185d520751cae373872a80870a3c07084a50a0619a416d86a50d864564403880b0fc21c0c7ed868b0afe04043298042a36f0d842c051599f5e403c9ae5101822e138286ed0dd15fa0b6c59950dd85a60b845b34c59899a316285ac4df025d15f62be81808b4714bc29b85a299b714fc29d832919b542c629785370b4142761f9862907d94186281810f0d524cf2827c06b129940d62c490dca00700fc8db4d0581c242745294b278a5614cc2d142678e860b8c1334a9b8d161f847d7900f22ca4362390c3850b511c2695782548e0b14ac29686b08b7f13e42aec0d920690d261bf87e706910efe2e7821b0106364211cc5bb036905fe0b1823902fd0ee61dc84b3077d) (ReplayFast.packedGroup 6 0x1ef627d80e1220a484c334850b0266182419e849d0a061ef48fb85730f522aa47d7810701b23f2c551841722ee47bc8df8aa68f7b0384334850b0266182419e849d0a0647dc2b987ad20861ef433486a5093a47dc3d4900f0d82179c07087ad208642cc3bd87ab1fe6041c7d79065059e13a4882883c95bf0e74908483d81b23f2c14d84fb044620f422f825b02ba0c941a1483d8c961adc34385c90b0618f41fa8421149a45dc528434389f640dc22f847b08fa0d0c13c817923e11ef607090b30cd234122b9c49d23ee1eb43bd87ab1f3a1ea432986870d160a442b947418e82142c099833d13421d04285813327be182419e849d0a0613ec420883d23ee1ea43d68faf020e1dec573923712ce03ac9c9811915be4f845f289a9080e022c8bb87d7132a0d3c2159033066e12a43de838697cb10fc283839d084217f45f24adf893a47dc3d6877b0f563e743d4865315bd2b9e24e874123ee1eac7ce84e927be438c57350918a0e424225fc4070116041c7d784c3097e46ca871d0550186036484189b0a0ab13ec0664ae7893a47dc3d687710f52403c41e884109f625e407793bf229603647e5899515ce0e742108601226241c404b809108f24e8a573c9a9215a254a56fd0e30ae61a1a44fc39d26751d06070850b02660cf424e92270e822b5c3e18289241247dc5b99055173d1d06913849d23ee1eac7ce874101c21eb482190b30f52041c7d793df27ca227c7e58adf0f8629e256fc4fb01c22b3420b917723de46fc56f489f893a47dc3d58f9d0e82227c90493b4913f046424e91f70f523ebc27d80e1113e228457390c306564f9c56f8f8d8a0e0e7421085fd1f1a17642eb905ca7cf022c8f7474189d2127406180d92446420c3a0522781de0a6c07082eb27ce489c11793550576057c0bc81af093a47dc3d690432166220401080d501994f9e070850b02660cf424e93e523ee1eb482190b315054f969ef80e1093a47dc3d487ad1f5e410c85993e5026e043c52d53e5810a022c8de8a8aa0ab41543d653e3a08642cc51e53c5873a10749e24fab882e01a47d551af811646ba846cfcb2066030c84653e192be484c4d853b58f5a410c9da50c5812243129efc68127bb142c3695393a4264e4a8a5c971229626c2966d2cd12a5423e27d908ea7b7294c8cf8a928ae713a424e843b2106430c3cc80310a9a15cc1b293d98b260cc49ebc7610f814f56374879ea7a71f5435f51ad880e46aa8a6c08b23592d8e27c8b62a2731f7413c40ef81a203ba87dc06922711d1e1ce841d279e0f442f3914c86df4dec07f43358b9a1ada149d0fb025d018e237847106ea0dbc343868d00d6018c2aa865305261d1c19a53d181b2117a9e7c39d083a47529e6c06901694a4e38a8faf0f121ea494983e0a797141c2fe905c97bf136c1e8842b09be136c5ef812e97cb3e6c5f2505d8a8a0e4482e53c9872a022c8d953c7810a44c29e2c4fb066e0f32942d28507994f0e1488289147946261ff91892575346e68d8ea9030e3b329e0c56506994e9e0e18e34a74711641a1802097bf0f4c01e8bdea73f0b1c3b347a78f4e1cb296ec2d325b94e7606b8a7ca3b347643ac530985b64c229c8c2d305b62c3a4c5c0d713154e0e0428f94a6f3058c0b082baa6e70d441fb8370a6db06bc106502f8aca158c817536b8f161c6409b535d8aca17729a7c6a50cd24d3a992c5330bb93f9e88e8fe7264943ee27d84dd21f63e829acc4dd0259426e29e85dc9f1303847c4813692af0b2c35e445197ba11441fa89568cb3151432c8232a09313a482447ef8cd21a9484d8fd7075e1fba911c4e926f1471e24b92228f6f471c1e6473b8ca64082065c7b701721cec37480cb019200c4861534d8822474a998c4f926614cf624e91f725c70a3c854d0a90f6949e61669259842e0c227f5c2cd255d37ee10e8cb680f301e417d86810dad1f4e6fd87aa8ecf088418246e589e610b428f468f89da194c7f54661821e307203cc079065f1f4c406875b05b603a616683bc80f319843d89279085a179492c933d00f20a3c0709365165a2c3c329868f14b501e692c883f107626c44ca897909da194c08782d320421fcc3fe8faf25c61d747f8813b00f21d9c22680e701d20cbc372533d8cc213cc93f50a9859a085c854468f851e01b42c6868ea4f30bec45951a38442022c93c47e781b204a2020c3430fce0102330c2fb0d02468c4d0828f26ca2c6c36a8661173e3f94061928989ea41fa330c5e507ea109c21786608e2f030c9184041a512010209cc7170271483e3d4920f1f054ca624e91f6a64b13b43b3466196e619845cb532388fe1382983c4ed20414c0e1478fd2a5cb13cc20f932520e1405e80b91f6a59f107c28f4341868213c2928c417257146268c487aca47315142eb839f0362171a907c4b70a2147de2748510a3d713a47ebc49d1fad19860708660a2df11948b751e58432187a8e9c5d50106474c38351a38a16035a8c9c49d050648a2896c639071543761719306a1a70e547f450a58cfa43c2851c08b02793fae1668fea900b201483ecff30e0f13bc1669250820713bc81040d78206035c3835051872a022c7f4503f8436188a3dec5830c961a1a37ac217060d0a36163907c81af035c02186f5051a194c4d882db0fa620343ad87bd059a0c123dec21d12990a3606b84ef0086)))) (q (q (q (ReplayFast.packedGroup 6 0x26a41ce8061066a2652012c4930f6a1bdc3d58f9d0f52041c7d7808b235a1f5c2f585e9026a02d409b8353004a043408580cd0dce030c3cf92468aef13ec7bb896312be46bc249895d073a250c10f806112b20cd6035858b016a18841ba80852579018610f874680bf04cc285815309f622649ee82a10f5a410c3d4900f1f5e0b9c9bc811901c2127c19a805f0836105c1a18af1153a018425fc28502090d0e20b841b1eee0d0c44b8ac90a0e0e7435284b1279e179c30286030d82417481286650b3a1a8202fc335093e038427d81330a16054c44c93dd05421eb482187a9201e3ebc173937900be3ddc2bb8069097d15de07087ad2086046427d8061020a0dbc142808515163e5453c406180ba019c545888114f2141c1ce84b1279e0d5c20e86050c060e3c2ce905c80bf127c84b806100d2017a030c0e10f5a410c27d84be80bf13ec070849f00c2017c9c1857680c31eb48218061147d15de3d690431476018603384be80bf127c07087a91f5e13ec09b836f23560434085806100be219c51d8863147e1b743708f95279e10743a2872703fe0a5475f44bf81fe030c0664335893e038427d889927ba116c3d58ff30f52041c7d78407011612fc55191ad22f204dc190857706a612dc086810b06de01848d98a9310fe2a7437385e9066a1e7e32786550f3d46ce4d381071f5e0b8c8d78a4486df03843d690430f523ebc1b74aa3811646aa44ccaa3113146ae24f80e10f5a410c3d48faf00ce0dba551c1330a16054c1728119045e0afc35682bb053609c4077937902f206bc366905515460354010852f0cc61e0a884c6a5011644ca44cc1330a16054c84b8898934f041c7d7808b027a04ec23791089137038409e489989f6046411182e726f2226c366889915ba101c4d3489b8c0246cc44d49a7934e341624f91f695bb13a428948998d9a1ea47d78107201e22642f3860115ba03ac7bb91ad1775226611182e70d9a4de427d91ab2366341444c51b389b6108483885fd064e0e442ec83cb0abe18f244cc2e7113146ae366811909f6226c68282e7023213ec44d88998f52403c0838faf0d9a4de48d9889915ba03ac7bb91ab17752b760838faf12ca2b7407091aca36746cc8078faf01d63ddc4de84e918462a7a8d9c96509d203846118a4691332264682c407134e2eec56e86f989d2127c37c48998f52142c6828899092644ba44cc7a9201e3ebc27d88991eee26f41428a9e9137141c1ce8421264641c244cc7ad20861ea40838faf15e6259456e889911362b942f780e122f217c4045835326f604dc07f90ef021a042c030864f0caa4282682d00f020e3ebc08c84fb01b23f2c68291b301d63ddc5dd9177171946ce0838faf159625944238adca2b32f54070849d0cd24564907514b81aa04ba8a0c7b50eb60cf2871c70f0679430e13e8274a12f04cc285806302a5421e3bb8ff32699420e2ea83ba81030e840405037888248325f2c2cd0d752b9e070828f26c5256e3da883d8eb603a2413c49d2281208e9058252903f101c59e481b87a60f3c1ce8436903313a47e7481782c64df23dec7ab1fe61e4627483648e830e741f7473f89d247dc2b9cf990d791146272844c877b1114221823c87371eac7f983658d5217344ab43438836101c56d433d858e0ef209ac407104d039e1ce842107a1032e1668fde80c71d042b980630a1604cc19e921312b619a424e84e923ee41948fd87ab059e25b47ce8ae7275a2664061908280c715cc3a093df073611441a1806301ce11a49098669093a140c27491f70d4a41948fd87a90f561eb48168135103e208c4b8900f1f3a3fcc3bd874f2106430c32986c10b62032a031c34301b23f2c909850b05f604cc19e849d09d247dc8fd87ad12d61dec3b8841700c6163496643438cd21274281910509d247dc35282230f521eac3d6900f1fe61dec36085e7068625c421d90c30ca61e6435b868706ca17242c1873f12d50d0e24e91f70f5a1dc43bd87ab1fe61ea40838faf05d613a441288210536036441e8fcb068625ac3258417210d11469ef87410ae611441cd473f885618f2228c2e526f2046427d829b01de08bc55182bf057609c435184db20aa030c06a84510f210e6e9098669093a13a48fb86a523f61ea44aa900f0d82088c2f3873f0cd21a9424e91f70f52403c360850309d211a483281350e9e16c407387ad0ef61eac7f98f9d205a47ec909881710361ef49f090832186194c065c0cb00621adc343839b019215242b893d48f7b2a8c4aa473f893a47dc3d481071f5e140c3de873f27c11ef624e91f70f5a1dec3d58ff30f5213a421d90c30ca61e6435b86870b92160c1b2863d0856256239fc1191032207427d8be501b225747e5840722ee25622b9c74127be1cfc07091050a1604cc19e849d0ae647dc3d690432166293a2b9c50b0266182419e87bd0cd240dc17280e10a1604cc19e849d0a064eb406185730522488a2b9c57314f540de3de8ae785ca03649d647bd81c2484c24e91f727c61eb239fc7410a1604cc9ef833d0f7a1cfc5518ae69a0b10845f2832720e12b9e0708669093a484c304850323ee15cc3d6904327551cfe9ef87410f7a2a8c3a08669093a47dc07087ad208642cc28193df0c12142c099833d0ae61ef4172829b01de08bc15d827120aa035439f4aa7835e425a551c0d920a9) (ReplayFast.packedGroup 6 0x21ae1689080908f17b47324823844242ac91547df9046095a3eed06f25ed11ae08782d30275080616d846a83ff3e549e781ff040209e23e4c4e921c51ef67f8874f9f5e1d4419e446ba01e3ebc235470b8e160b841698b5c8e172be416d8b248dd7041c7d7914c8dc3087490344658a26145425984648cf7101c32dc9a70f523e0a32cc65b09561f7a2fbd30925f1114624984508b6319ec8dc45af881246ea262c4e91fc10e6e201928286ef125c900436f8a024782085c3f70e1502469ae83cc810f0b84087808b080e307480e929280c311b436440058cb22c8c03092fb000a26ec22d89b101223dea002c6591646018400292fb021e038422d80871eea1ea47d78137011602147ca8bb1012313941cd4087978a3dec3d48faf026e02140458f951771001600286591646018497d89bb132a49443d58ff308b626c42728364800b1964591806125f6024422d8005093e1ef428a405f8d6633f2002c10f01c2127c97d80910a2a1ea47d781370112021c3d690430f563fcc1d48bc51716248c49384e500d2017c07f80c5000a038421d810f1f5e04dc043808b0d52131437585af12ad024620d8417171501865918659004a13ec1bb806112f22cdc7ba8091164a3e5404291ab14b502465518a5a80c3009427d85b1012225c44ba8f7b08361ea43d78faf020e1f548d7896f00c22512048c5b10266142c0a9802509f61be408583f5083617dc45d88b9155a2ca41ce8f95279e0a7c33c8f7b0bce1ea44ae82cf012207fc13c90fd0fb9042e37c849f01c216c4099850b02a6009428a87a91f5e403c0858f95279e02142f3813709861b0433287a91f5e03847ca8085027a0b3c20e8357279e127c25884fb06de46ac02e8389064a0cec51b886b053e02440ff91388217009424f85150f52041c7d784fb0dc246bc58e88ad115e1d3c352810a8e9f019c52846e196422a8c52b45b1804a4f147e580c30bee16c44ba896f011613a48d388968bef106c2038b208b63127c07085150f521eb47d78107208603fc0338a57235e29421bbcb23004a13ec2818f9b15961ea43d687af20861f54586837712f2230c45f8b2d166e2c3c42380e1093e10ec272806907ae017c07f80c3018a0dbc04380890dc21f2410d85cd0c3e40fc2b885f70d4e16c409781090e9d0dde012837716463e6c56587a9020e3ebc4ba91af12de2c344b884930f6a1bdc3d68771201e1a941ce896b0dc6251410f858b016a0dd404287748dc725ac311c06b12890dde0128b231f362b2c58687a901c230ec58286e309f6127c0128f9b00d20dbc04287a9073a3ebc3d787d50f6a1bdc3d690430ee21eac7f9900f0d4a1dd41b880e1093e01a407f80251f36142c1bb844b0c451dd61a7846d23420fca311c6a509d2206435b81dd03a602da1bbc06909f62ca49ed821f0b160ddc8d686228dc71ea47cd80e118762c2c45288a7160e1a94085832380ce2932085c43b09d2127c07087af0faa1eb482187ab09f60ea428180ff06de0314063808701121b8c08581090eea1afc2d88322960b3e6c2858437160a01a40398fc69f37106c20b8b0a9877041c7d791af22ee2c2a591c1330a16054c3668658961b116c32c4af387160e1c028924c9597494428a849f12d5211e0838faf12f22c3c4238b24955f043c8078faf0d5630ea32cd3dd004a13ec84b8b23073a108432c933b09d2142c92285110f523ebc5798977161a4f1c1b74659a12e009459193c5155e04cc285815315961962579d3c7021e04ec09b82e122e52b2e27d84df205519667cd843f073a10842fe84fb212204941e683d1064a175c14d88170cb12abe557810f15e63ebc3d4925115960af45c64af3a36225948cf8af29647009427d90971646101c56e87a91f5e46cc4bb8aa314b146ce045810f183a04dc8b9c0e113792c36586806912ed2c8e59192fb17752abe4bb8aaf0df22ce21a1c0eb06853e0e04584071f06145425b84b308c204ec8b993b688cb11948d951bf896e144a8d9c08b26d60f8a8d6c32b0b92206a8bcd06b112d411616d895b8d4a256c8fb84630d8620f4406446b827604f4261846a92b70b6c4ad4f83880e144c4d387a89eef18dc31683ce8f9f1f3c0744ebfa0d6259e3a880e892bf0b6c20380e9134e1d42400c8010ea125767d7900f0d8a1b1c2618c2e91830b6c3a887590f9e403c816924908d510562c58414913307546ac48978f52144a43fd04501fd20fe18b83191d0508ee194832507a505fe11d817e90771a9435e47d79a5a02a46f3479f80d229da3b3c2cd0ecd1d1e10c85cd080a4a1a2f5c6c708da4ba2012c5eb00491b9e81691f68dbb127c14092288bd704cc28582fb02a517a635286c48b3b3e540f993ce897f019c25f457788361fc21a9d02d1fb649c425b90d8868719cc7c143358b3e0e2a09ac49f2445042e27d88c101fd01968e8880a804b2264099850b02a600941728119045e0afc35784db05760a6c138937901de13ec0bc81af20aa0354369802124320c9489b83d280bf019406380fe804b226484b80251ef6341402f845b15ba106c4d6405f95ba106c4dc40258266142c0a982e726f2226408c84fb0f523ebc80793dd0542017c012841b068626ea012c05f09f622649ee845b0f5e1f543da86f70f5a1dc43d4900f020e3ebc2bb8967136220fc41d89bb01d6124c4a9821f004a)) (q (ReplayFast.packedGroup 6 0x287c0a98078920313e4254843f0f563fcc3d4810712062404284811301e60bdc85290e502922e5c042840707c212cc1c984e10722408458d4f7397563dcc9048ad69ee72eac5a98f7b051e3dcc0618fe49ee71eac7f98bab16a6194c9838b1b05e64eb2611c0e1051e2a0c93c90af21652bc636486d492bb0b6c4ae4aef8e32203438a878901164692574c46302092b8e01f928a95b744842474ad385b64522564c2db155e0b2486843b9810617541dc4abd872a4ea2556d081240529161649017060921ae141886a93c3125c4b1c6530cd2439a459c65321d922560388fc69123087405a40f9a29e030c07e80ff0d0a03e23d0c40d1a951c96196937282873de40f781428de30384147935e8d7703647da45bf8ef6471a293c28f24f104de09b8a44853f421c3d54137826e2af4166829e86eb410c392429f826e2af410e829f155a0dd457489630516019c1848755208603f4061852715c61264082928901c205344f04527826e2af410e89630516089422d82a31dfd0dd609b8abd043a0dd43da875b06120a2c4b14375a3ee127c4b1429f826e2af4164829f06ea0b4c4f0814d12c62ba4274849f0a221ed43ad8a4509730a2c9574375853e04dc55e82c906ea0534574896309d2127c1cbc5110de21ed21bac9e112c6043c09b8abd0592038410b8138853f04dc55e829f15de0e5c57484f515e212bc28f83f508b62b8c4b1849905aa13b416486a9112a224407487510ea61d5480787771fe61dc4821911b0d8a474c35d86bd08e211b433786710b5a2b4c32a87a10f621efc564806906ea2ca41458590872f0a7c577845b15c613b409b8abd092614443da875b12c60e5c1458a44872f04dc93c8abc853f22cc09bd1ef13c2258c09b82cf15e20a7c38c880d072e2ba4367911d15dd0a7e8cf829e872f258c09b82cf23de2784824810f053f0b9c556413795e247bc4f0896323b20544574800515a63dcc20887b50dee308c352896323de27848ec815115d2001456984e71ee61eb482187ab0eee1ea480781071f5e0bec070909715de104414f849f0a06225444891f5279204dc56d80850bc21754041908324e60ee41c984b9072e192c2aa87750f3216fc337867115c64784293844b0e92411c70780ff03460a528fac96323de27848ec815115d200145698f7309ce1eac3bb841109824ea28ecd1ef13c2258c07091d915d21b3c57780d7272a2b4c3d88ac921be29128ecd1ef13c2258c070849f09d247dc8fd87ad0f6a2ab482186f723ea2b4c27d91d920fd47d628591ef13c2258c07082fb27361044577829f0636308e1078a4501064eba14fc27d18460a7a8f8c0d5025147be177814b1ef203748c4896324ba04a427d91e195d22b4c7b987ad2086127c8ecc0c301fe019c522429f948a0a7c53351d189620e3a8e7c4fb26b20f4a8dfc16302be09c2452c54d114946ee8dd8e73032a346a8ddc1650342346a0b9c173258a164283ac4ed0ca641d28a4c6a5059a41e48a450cfa19e14428dccfb10b761c7c0da5033886a40cc21b51b382c6058416251b1969e280c06b8b68a35b350404e8cb69e3313bc9d44f159e2a3c643058f16a35714a49925143a74a44da806c2f3201939ee73d924f22863b5273dce851d4206f473d400b801608f28d4c19d032239c22fcc5f923a9449e1a884030116449a375c4090dd5053e0a79262a34317b420486a517fa1f44083900f1f4a11b43605191853e19e413a518989ea49728bbc49f20c945ce27992ce828b047c0a288c301aa4c84096807b24f9459e37387fca2cb0bbc0a5831aa29b47641824feb85161ed43ad8feaa1fb44d42a24741883e1d02861c14d1ffd402e33c900aa15713a424f91d9176142061f187a8a0df425c03c48c1901a1d6c3b3470f8ea22304387900f08c64592834c0f3114d419e17a82be96470bdc591410181ca0a240804ff785023fda827c669051e3fe281fc5d90a89407624d8351231122be1fc9291115e1ea218fc31f23e93fc617381b4923b2474827898e86fb0ebc1b48330868b0df41a2426d88fa09b402c4fe19ca606fc71b4fcb839238d202cc05b030201642474fc983b238fa0aacfc902a93e6e5a0840316ad3e560508d409f070044004806e9d2b4a6c95681dd038e354a67ec00902d530ee2a78154983b06140aa4bb1850221aa5aec28124752ca62519066964b0bbc9294b2381e60264590c1130291099e339826687f70fec99c40c981720322586cb0d163b46a421c4b0d896212bc21c4b07872a0fe42e5923f0a2502ce95080b2960b15340ab83310ec21c9a45fc40715b9226645f8898959747e40da40f9894611bc07c83749547044c998474d8b8606d2157c509022640da113c7a90f6a1d343ad82af0606089c8614a5188e220024d8c49d0a290f8e083900f07c5269e252828f0d15255e2dd85b70581249e7418e95031e39ba461c113028d22fe45f88c3039607346d648c3917e36440eb92b6917f07640ed81cf1b0d226645f88991aaa077495b489983a6226245fce8b1ac2074475042698ce609a245cc4e70822144a3ecc7d10fb2041c81685130a2a12cc23083de915f13fc27391ce915b105c9e643e387ca0f8c23691668d9305348c84465880e1bac3d491bf08c90f9e09e813b08de11c426084c307ce41a436448a7829a3de2452c36b0661225e16c907925ed) (ReplayFast.packedGroup 6 0x3dc3de830305161b9c087904910f11b9e181828b10850c0e16a82c90d524d941818ff910b21d6423186e68f7b09cc11387bd0f3903de007801f003a005c07b88450cca4dd23dec52701ba1b2c3de885b0bda08848e047bd85aa1ef23cec86126ca0a2c44042278a7e0a9429d86b1059209cc15784e309ea13e427d91c9044e247c48a8903215647dc1fc88a10f6a482c37b84b10f3a23cc6019019224a03ec80e422784e614fc152853b0d620abc27c84f509f60b24354832505aa089c48788fb1fee223c90584b111ca0cb417b8f40844f0b5429f82a50a761ac415784f909ea472427d82c90d5247dc85590650f5619942368ff3044e4e2c44442278f6a1d6c181828b01e61ea4083811305ee089c0a4887309823fa21f0c3e101e645f23cec113059e0b4445080f324160524258808511e61b8444046f58d5617b4362440f923e2284079852681ef003c00f801d002e03dc20786f5108a42ac42c46f585920b4c0878fd320920a044474655864a0ca427d83ca84e709cc486464f8a0a13d408c90368a4f19e420742738a4e20bc13988cf0c9e1954482879d0fe61fe43ff900f0ef61d6c97b920f1116242c33c84af240e215416d86f48f3b09cc46782cd0caa24142768fcf1076194c48585270b9a1b2c4844655864a4d4c293464f905e09cc467828b10e9149e4178273119e204418e853b0a7e241c24f890d09d247dc35287a90f561eb43da900f1fe61dec3b8875b25ee222c293890522b22154907890b0cf2403490388b10d6212c416a82c92042238483286c506060c1441d86550c9e11b4338828b0b5a183c3ce82af0f8213ec2c888f5183642da907c28f0cd2471a8acc90d04e6233c4178907093e47dc3d4900f25ee222c16d8aaf22b222c4485822f053a0bc49aa82bb10ea48060f082cd0516084477f4527921a20bc13988cf120e149c42a82db22b2116c485452784e6233c987890d105e241c24f91f70f52403c97b888b0f6a1d6c07992010a4e242a900c4ab0cf24d22827c2c7209d43be35983b49c6b046417c4aa38a12047c81b47ef8ca613a424e87ee84e738d448382731216480455193331c6a241c139890b240243bc906c0c3025143be139890b120a38d448388b3893a22ca71acaa304e6242c192853f0a5e054427a907f121a030c89184f1120a1e3c3688908954709cc4858e35111619b4417828921de21540a58aa3120a1c5c139853f0a5e198c71a801f047a003c882c16b04b143be71a888b01d622c4139890b220a243271ac8b104e6242c417905f10aa1f34486440f8a0a12bc9a4427388b6241436789070542103c458890d1c6a2154809888b05ca09cc01288f5275a104406190ef0c96486271ac40f11620a84007853b0a5e0ba40a588c306361b340f2816b0bba386671a8e18881f116c48286cf120e13942498441054a1aa490688550a12417c089888b121a336c33982df09f6489447a83f51836103c6098908a41b1b3c48692fb120d482e33c92078a1203cc9a4520180c6052c42a40b38166143a8fcc2d3166d439607090e4a3eb13ec09650bb807605aa2d7c5af2175323e04f8c8ea1830d44196839526e643041f051e1a3ee118c88d4783a1721e0a556c4050bda2ab21bac3750209429e11082d90bd6429a3a1c0e120d60a043a150d586a210042f690d522b940160c28f0092bb257480247438e062ca2134c0eb0e8609a2813c32d204d476616c906b0502429a577c40915dd300632f8c008bd7403c08385ed081217aa8e9c4ab1f692bbe16d83e78bda2bbc04583e6a053039481451c18d4a0b2416a9079a0f21b128d2c29b04e5465e1a885ed0116485c8f4439b873611cc25e91e8a29f12f4239504b8946412a7f4c0851fd14526045840306a203848cb8b28a1cf100c8c550e5894601a48c550d1899a171a717ce2f033e385a162c1b10589229601588a4a19b005c00f80f7269142be760819b1d6542968d48cdea10f01b4866410b865a042a841c03d068d420624f904781ca12fa098c14b05de04c280bc4110fe13f86033810f1f112d760618b5c8b1f15341b3861106624f5c2c741738aea064c0b945cf832a15d41b5802b0aa22c140ab85cf258d3f2e2e48a829f6f01340374d3f831215d402392c882e7011c0b9422d817208b2541ca831a8a34fc0e38d4c9c33386471381c71c3d38d67f081d9274d07060e08e1903ae38d20e0c1c50382387a7b9c0fb0766112c4cc4e3381b24e02611ce672382398a541ca831c6e07147294a8383ba3f2a480c901150607440dd8e34950735140dc8d3e920338cc6a081c51c711fae29c85e28ebb470c08e456993421a0417d828f094a15a45cf865309da308c50f87eb16364c1c7b987fd0ff22e940b3875d0ef62bc4226916f0d122dcc1b5857e8ad30bec2b48901029a308c50f49018d020bec03c8a1f12022bc45b98069264e45448c68ad692030bec2b447eb96a626843f5814d0ad32e942b493288fd72684252828f26663ffc5cf8ad70ca619b47be922f0fd6030c816928926522e9222ecfb308b915a63d690430ad2030c48045698f5a410c3b8877b16a60a3c5418b9f0ad213e45b98069082e2ca48a7916e95071eb48218b530ef60a3c54190b3134f11c48e3490196a60a3c07e8067150515a606c87ad0ef62d4c2858fb71f9a192c2b48f7d134e2b5c332846d1202))) (q (q (ReplayFast.packedGroup 6 0x198c18e84690cd24dd4235c653106111a63298914863b01d40a882cb1cad037e18e80df00ea0b2c23486d110b111a635483251fbe192c329846888cf030c06c8bdd10ad0c7606f807504e603dc111814b20be044c28482a50882336c35484e309f213ec1c182ef063609f418e8467111e243c16f896288cf119c16f888d0fde2222233c66912c648941fc88f8863b228448f884112062454336828907f2194c8f541119dda3b6c0e58e7c81ef1b4403a40df854a110406f850509ea20bc030807501be0fec139853b0a7e14dc297885b10ae198c32980f710a242c42c3860710c217b47b740f782a211aa06fc0610da501d635e858500ea03dc06f827302221a341928327095a0c748d188371f0e01741c4c51d07110c763d880d711fa0884573882c822304442c2807501ee018418e8467231a11ae3d8885310b614ec29f852f07f6198c2ed88570ca64ec2233c0f7063a12b42c28061064a0c9c28e85a3070d04462c2807501be09cc088808b08d63ebc3a891a310d604da088c6bd0b0a01d407b80df001e007c00e8017022204dc422888f029a1ec440e822111120a3c9b441118d7a161403a80f701be0c9433682830222216c48c814d0f6223f49a984ef08ce2442088c06101be03dc03a86bd05a20a0c33693770eaa1dec82185f115e21a2c8e38491022117c6192832710b212b440986410be210f2364c2c706111af603a80df0b0a03dc16486a9064a4ca47ef87ab0c96194c7f986610f222442346c0df106601d4147828d123d119e233873a8d1719b4192886b0eaa1dec7f791c70c96243c330c4a924651936192800f064e005c256842f01c517c602e916a88cf1fd48e3433d85aa0cf203ac06101be01d448d80f7107213c44898f7b0f6a1d6c1649259051621f203ac0611072037c03080f704e613c448984ed08ce1fcc3ff8faf0eb601d442e814d231a2ec444e446789ea0b24354832506521af42e485f108ce10a41e545f1829a1b243d8892124aa23fa2f7c6ab05aa17b483c44c590b20f9606b88fa81ef0c7428282a5088213d4417858501be018413980f710b6248449492eb10163f6c33040f781be018413980f711de24ac42e8351080213142f688090f12022c1f240f781be09cc2f7885110c24bac2f6880710121dc43c487d501ed17be06f853b0b0a14dc3038061216209cc2f884a10bde161c139801d002e026c62888408be323cc975880b1fb6467c41545ef80ea1c5437980e1021e0b4c20180690116449c7c3918b016a184c490458581be0c7427a827300c20a9429d853f07f61ac415785ef08ce17c4164858488cf23fc233885c8be313d429f82a50a761ac415785f110a6218499688568be3142c06b882c8bdf13d41928329085a0f322d7c21715911616981886110ae0b5483a4469827e215a18ec0610dad04fe06c932e82234b7c48740e380de0e2206fc06111b609cc2d788d511ba04fc33486ab093a101c437880f064a0c740078327002e20a4037829100ce26c43d487ad201e1dec3b890430d821a2c34690ad216603f42f885ef0b061614464846901c6037c7e3838d085612a446588d1115e19340638111214116be2d7886f00c2236c139884d011620a425282911fc116be152884289e312a496f446f97c2094427843fb894e4b7a09fc27311b2102403088db11ba1aac2f6915d101640b409f89b111a904fe46c827300c2236c46e85ed0d564574403877110121e243ea80f71192202c7ed840907f611bc2d7810f05c2022c09f45af84e6018446d88dd0bda1aac8ae88070ee220243c487d501ee2324578884c87f73e941f288cb01161ec40a6884c81ef1024250858706a216ba043c06900ce21c2030c06104e621541fd84e923f603dc04384070e32214c82f806511111c6607b806104e621541fd84e923f614fc152853b0d62101c27d82af102643fc3d58ff30d9a1e4442d40f7810e09cc1fd80f700c22154152853b0a7e232c35884e923f61d3c426408787f609cc20384e701ee1c6441490ff0f52403c0308855093e021c42683a9001e005c8648885241612c4037886f0862019c7e3471987f609cc030885509ce0e548da84070d9a20dc24f90ff010e1ea442d900f21921bd682f91ee87f7018443a853f054a14ec35880f711aa09cc42a86f5055e044c82f814b09f6223c47d867305be0bbc0a380850d9a0fec48c46f580c203dc46a827310b2198438c880d0de921d6276845b121d2156420891f080e0a9429d853f08b6245490187a91f5e1ac442a890309f60abc4308873821e47fa42ac4071023480c3d5877709ca2af237ac2e10d9a47ec37a89188e9f13ec15743e198423a52032c0652191018607b80610d9e0a94421884c80c3043c07b827301161b2c367882911b2038420486a923d2237438c880d0e2a1e242f682e100c20f9209dc6cb125103de07b8811021e0b4c139808b0e9e04ea07bc3e101ee0a9441988438a12110427a882f8226336a408c0f71025131616a86f487c30f8407b8813021e1314420479da5761e7428947bd89f60f4a3cec82b07ea1014609883687c303dc15282730a7614fc35484e90d62210416a8113055e13e427d8831105a124c1fc839515c248f491287a9103a11b417b810707c11b9e19283270962167c60c838c86073ea49b94227885e304a07bc2270f3a0b5416486a91fee) (ReplayFast.packedGroup 6 0x8bc14e883305e24d5415d920110f1103e42c9109111d0f8e032840f10660f8c032840f00c222dc03a891f0d4a403444784b3859a3fda207c14d07c6019403a8061096617c4462840f10820a0407284f515461a8c166822106121d4c3aa8ff320862ca447987b1120613bc92b45f1827612ce42184af241609cc29d8537023e12cc30486070442003c00b91a10cb61ec403885ed044210241928e5f198e17c440e882b05b20dac2f590bc8be301a42f888868cb720b444485f18502429a259c2fb0d4a13d43658137106e1a3414080e5201e401c22d849912210f8e03a83e30d9e1b2c257920b00c209cc451888511b2102432786a311ba17c42f693d310110f8e03288d50296019403088b700ea247c13983e308cb17b423243e385d2047c0a38085123e0f8c232c6cd12310f8e20483e3055d021e0d2819f19990196043807504e6007400b84b30136119432d890309d2101c0328adc8cb713a434584070d7a2b743d58777157a101c32d82db0d9a232a35ec53b0a5e214c2f185d5010634ba345c4070116214c27388610d4a2af43bf87fb0d9a1c1c42644658a1610d400b801d013609cc345808b10a6216c23288608d1714bc29d85db080e441c6fc44bf8a5e14ec2ed88ab109622ec04585cb1bf112ce03a80870a5e14ec25985db0a1610d41398407097e441c73044bf829612fc25984e904e6232c46c8083160d12fe259850b05f61b62259c6cd04e613a420385130f561ddc2598abd119512ce13980610d9a12cc27484070a261ea480687ab0eee403c55e84be8b4712c41c644bf92064bdc44444b39156228c45f87a90f5a403c3b89043096622d424984bf1106482c2588825115201a439244bfa5ee2312259c325095613e490588251812220c24f8b5c88cb139c98542af8fa21afa0a7c2f12015021e03a808704e6101c42082af1062480c3d481071f5e053c409808b235e080425f8836829f09cc25982af10621394232900d0b46053c25fc6cd105111960128813029640340a78828855f0c94157408780ea0c942328087055f03641574087810e12cc13984bf201a09cc1a884ff0d7a1a2c92846bd810e1af42d1468b8f6a1d6c24f86cd0d16221493c828b10d11a2e3d690430f520394594868b050210ec468468b81ca0a043cc867311b912fe24f840711c6480c3d69043201a221c07284bf10e1119603a808708ca1a2c35ec50b02961b62346c1371252402446c468b810e11942d1c4b30b4612cc297853b0bba1a2415082e9063649a494a81e5048a3862344c50b0db1168e27d907e810f005c00e809b04e6101c285800f0d1201c43458087086e475c2d14087880e1a34045808719411a36428806919821b3431d884d042e32da345c00f002e01c42598273080e142c012815310a201a4366886104e614ec29b8607086e216c2f68d1e8d1312cc139840708ca1a24012886110b617b43ec802510c217b420386be8d1314ec2328017003a026c139800f0a5e168c04585dd1b9a371c0ec816b1b85168e203886110b617b43ec86be896701841398407096622ec2d188a915ba1ea43d68faf020e410c4128689109646bc46246898962482c441908110d917c62f686730d81168e285806104e60d8c21b882506c6101c007801700d22252259c061001e110400b8465115213ec412807100d212cc284882e89670184139801d002e026c425808b000a3282232c42b18250abe27b8c08829f1e7440e88410f52403c97b407580ea018445e827302320abc23280850116053c42e446580c222f415782e700ea193c495815107f6046427a91a5113a19cc41c8913093210ec3518273003a005c232809b1ef211f428f86d107ea24842f691710ed620241a8878911de496c3d888fe88cb053c42e82e31b910abe03a8061117a20e413988db12560fec489849909ea0464157885d029a415c44e828120510abe04580e105b603de09e8faf12cd01d641c8061117a09cc48d840700ea217407b8085212a227499a84e921fe1ea4807814b11b64bdc49540f780ea21741398061117a20e448d840709d243fc3da86f701ee236c08f814b203622743f8887c81ef21f406fc067112101d6139801d002e04cc04d891b0dae1194495808b0bda24841118839001e005c43e806f00ce084c65340658f560e5454d406181be01d4030827301ee246c27482af10ba417c44e840700ca24aa157c0df00c203dc48d84e923f624aa07bc0df00c220e4139806101be03dc490807502a212cc3d888ef080213d428282a50a7614fc220892b0d62336c157810910ba03848cb44b380c2037c490807502a209cc29d85370a5e23fc2ed85cb1256181c423431d8ca6243a06fc075063a1b44259883301be1f3448f44b381be09cc27493290f8e1ea42d18840863b037c139831d0966246441b85f1265112ce13984b3080a037c4d887a9155e210420289b10be31ea42d1cfaf10e512ce18e84b30b1221e2259c31d01be20cc1398873063a20cc25280df00c20c9429f852f0e261dec3b884b30c96198c8918fcd11ca4a8c87d44b38e2a1e2438987710ef61c447ce80d711f613ec252813304e6007400b858d0d0e1a24236809b0116102487d8dfd1c024edc4728385206612cc6569187121d1636192865327a2243a2c2c5850b0e163443d458591da1624438431d81be01841fd853f0a5e)) (q (ReplayFast.packedGroup 6 0x4ee79882651e790426084813b1f1606940d18ce28277042466e8eb3034e3b02084c109027606340c78d068277042467681951e0104260c58193032233da065c1090196249c0c581931d11042608490af032e067c75c41099cde39b40d28e748197060c0c4900480f3120c270407587fa2af2032c69306f5018e4ff86531409018603c806100ea04cc032868104e614fc00e852f002e032c08484fb0136018c419891f01c219a4045813b027a4524472908d0cc6163418b8dee827b0a4443c413b8d0214fc297907f224616346e8410980ca01d403180cb00ea0f9403240cb80ea019428580d700ea04cc032868100c214fc29b815109ea469433f8505219a12b4248907f018609cc065882d11be038e2019198819704cc340853f0a6e14bc0a884f5234a19fc28290cd064a0ca429d86d10bba14641e5407980ea04cc032868104e614fc00e852f002e01e406588d507f6198c468865301ae026c465808b0daa10b46fe864d08062322065c07900ea0194065832f123d032e03c807500ca035c03a806504e6032c197884081970a3c192800f064e005c8a49367120623cc256842901c501e603286810a161b5a030c06500f20424340806102a21b4a030c06100f2019403a86d101950426030806500ea01e40848883118a04ec36888b7104e0b3c111829b063504ee29d8061118a019434082730a6e22ec36986070bda0fec340853f0a5e22d433186531cd1042646283290a7614fc2209213116e141435882bd021213d427040cb80c622da03cc061114601d4099806504e6007400b809b00f241bc45b4079914604cc412828f229222a432688bb081201e428e8517027a12fa03ac07500c2032c09d8843116d04ee065807500ca04ec419827b0296417c7bf888f08fa19b414492df121e1c5c065813b00ca01d413d814b1efe11f496f890f20be223c419926f11f6247c14484ed0cda471c9dc87e284f704ec06580651066129446a828f04f6223c33682f3081e243c1ff91c6881f0c9427c845f0c963fbc1ffc7dd123d0bce419888f0cda235414780c324620ffa13dc065019604ec41988d5051e01d407982f3212a09ec0618fe507ff0364487427b87fe4b7c23d822f057607dc13d43ff8d02003c29f852f0cc608bc882413b80ea053408f919481f31e1c40390d4819701d4065806500c203e409d88251152417c3e188828277052c09d42ed848a091c22f413b9efe11f496f82e924d23ffc07c8017001e01c428580650d0209cc29b852f05da088c0f585a70276161421b840702d6346a176c00f002e01c434085370a5e06042d3813b02d61ee209dc87710d2482440a40f987fe192c192866104e6101c09d82ed01f20ffc1748065093a0c9428a87ad0ef6410c207888d0c8210f40a58f790b064a32207c65300c903e61ff806501f211aa1ffc4f100ca09cc0a583ff1062103c41683f9241a2f72207d26f0186101c5ee43ffa0be019413983ff111a19b414484e9080e3f5a1ffc14b00ca127490690ec82770194030882509e222d482f9209110503e632583250cc1032e03a806500c209cc06588a3104a03e40328061027613a4147849d064a144486787ad01861dec8218fcd0afe269c45a40f99146209414788a907fe4ae43d690430ee21dec1a8849d00d23eac1b880fd22de112c45a84f901f1032e5b1840f019611a4032849d09d2119c41892e30a21119e55186a308cd11a603280cb0cd214fc340852f0cc609cc46884e50ca620a42038bdd1fae4824061827d20c62212233c0650ca613a4334849d0a22209c7ef87ad05fa16fa065c40f00ca23742348aa30d46032c032440f89f6103c1398065093a119c57087ab1fe6138c35293970e0e2342233c06509f6232c47c84658d4a194c065440f91ba240c1398065093a2b843d58ff308d22ae21f1c2f3203d03de32988e280eb019403a8061109609cc00f800f002e007442c881301ee21142038681081e119423383e288cb14fc297866325be4ccc7ee8152881f13a424e850f0f52403c1179085223e21821f1c681064a14fc22f822f20fe1f7c14d815281ef13a424e84070a1e1eb43bd83251fda3df442b864b027d01d61fd8075109a0194030884b10ae194c276864f0d46218433480f7238e1f8c7f98be481ef0a3c409407580c2212c03283fb09ea054442b907f018621843c786d110b5019603a80650d9e03dc1f1806504e601d429d86cb0a6e181c430885b109a17b4166885b0a7614bc2ee85cd1eb503de07b8465081e2372232c0f700ca0f8c03a82730a76007429b8017081e1b2c46c86070bda026c04584091275103e03a86cf00c904ee033886c81ef03dc03a806507c609cc29d801d0a5e005c09d86090136022c204840f1206176c2e58df90a3a3732207c841001e005c279813d085223cc03880690a3a328209ec325065214ec29785dd079503de16d806500ea04f429380dd04e6022c07b43e78d4a1b1440487d523c904f603a806504e6003c00f801d002e04f4365889315de2282113c40907cd04f603a806504e6103c420828105ae03ac0459149027a23cc7d782270ea24ddc494440fa5ee202c7ed82d701d6428c139406580ca247c03283e310b209cc232840f1232102437582ae881f01d4032840f0d9a2352232c065081e235403a846504e5103e03283e300c222dc03a8273081e) (ReplayFast.packedGroup 6 0x1d2674581c71cf11cee73d924f03b24d2a39cc7390e7636140e98da08e7707740e88f028e733bfc6cc81d51e751cd611a8fc284d709ac4ef89f105be28ba398cda51b12072c6ad45b189d616c2394c0e121d51c9630080610bf519b6770866d1b6206ec779466d83a206e46c0464f8c9e317c5f781c51881193e3278c4903a22faa327c1bb03722fda0dec64f037a1c940dd866c8e4b06f477881d11afd06f60e981d5037a35d2391cfcb1c6d1c7633c82788e37424c1f94719841e02bc05187d68a6b14a429a471784c23902389c11905811c463888e2f1c551c463888e47030a3892388c18903263872387c06913891c2e20d92051ee91b0620d841114fd1af6117817904e1192611b86488d0f147c25786d48937201497b44518f5a1dec3d58f9d093611441b586868d2713b4352828f0cd2194c87091c68d1b0c14179c7510eb2403c81691e08203410c17980c302011a2e32d8fad051609fc4b2467f81e60bdc8e2437189461dc4821918506e1196e32d89471f5a254232dc65b14720a24534465b85023eb45234383a25e0e0c2498499136919363268cde8be715242d685f30b2119363268ec88cb318ec1c5409181221782326c1a11ce118be20f90e88abf30bc88d455785ea47121a2c55f06890dfe1bf913a8aa716ec2f14525947e2a2c17189c88a43320c645868518d911160ea8c76887b1acc643418f831e4b5a1bec2950e921ca21a3cc7f0d663202116c7310e7208b20f6c03700dd00060008c3f188e07445f44029807604ba000c001184a1364264802904a204ba014c1ed005e0004612803b18b62f6423f848108ea3ecc125816b189a31142b08c530d420e3434281a9005107b60008c2509aa10fc24084c908ea0df46228be903da302c98a93111f66159c2b58c530d4231341e98c5518b61a1422583b3173907b60f6804b249907b60008c2503da09441a341ed98162ffc1be8c450002309426c84d5087e11fc240848308ea4c549888fb30ad6314c6268c5b0d42112c3428a91032630dc0f683f303d22ebc0a4808b144d0df60008c25049a0d1e62d93150ace31543598c46845700e49e0416d8a9e06242ba859282ab0d8c03940018002055411281550c6605b20bac36b087900060aa8001188a0c4c608416d86fa311a017c4d9099204ba000cc47005e000418c8c108003311c0008c3703d2312c17e84d909ae0b0424181eb02922ffc23f84d503da0fcc62b816d138627f4503819f0bda314c31c8a0282db022c385402986d629da000c001087e00a42ac854f189a314c1c0816d17d100a6000802903de05560178c468053311c014802f839630fa014c185005200bc626803317fe055462b81f100010116124812e805f2fa40ba87230f4a00040c2843f005e01145ec838106fe44ec62991cb078a15d462d8c550d0a1644305861918ae07c461f4045808a00020bac001007205b65ec8045813a02a45ff81ef187d00be5f48185189e011401c802e808b313c5f487230f4a135421f84c9008a314c2ba816d06c61edc1a3416d8b26165430486170c221a1462a8c5718b6158c0914045887e0e04017c0ab17b100a6014843f005d000621f8001005f154c2ab854f18aa316c6298be9039a30fc31786972285000600087270e3a00a660e802f17d100066258263030a10fc0b687350e360004881817518a6148460e8033005231341c08bd88003061421f8001008a307461d8bd90ab2314c1c08c4c82db311c6258263090209f4241816d04f2061426c84d708861114160823d18861bfc153852504550df60ec81bf18a9060e31b862d0c7219340c1837d1b223c940508de88c4f13ec1e8437d830618e431686370c9a0df46f38d8d03b63a1c988809d0ebd0df60c186390c5a18dc326837d1a52076c6eb93110156329a1bec1830c72189c316860906fa02846c9437d86fa02846b381f51ade070c6aa9311014a32521bec3dd0b5a15e42fa87cb0ec6028444c856126223ecc0b58c951b16008c1be41838c7218b431b864d0cb619640e7867f0306029c693467f8c6e4c4433f8d2d01461d7a33fd311014e02bc64646618af24b643d385f48cb718e431686370c9a07340ea865b1bba0284755465b8c6e4c4431680a91f8e029c65546599b76029c697464d83f6193c32693110cb2196c330466d837236b2330cc93037a327232dc65b037a02bc6bd465b815e36ea32cc64f03aa06ec0568ef68c9f193c32c8d6f038e361a32cc1dd03923b52327cd911dbe0714786464d8c9a07340ea81bb1d0119363268d61036e35fa326c1bd039e354a2fcc55116a517c620b841b16dd16fe21f93988b631254839458d84021ea22c2cb41168a425c4fc458389f61eda2bfc41308362db22a8c5691755149e3bd9043217d10e62068b42856b206c21c42b3856a0aca278d3471b1512fe28a84e90ae511ae8b7857e88d313a424e901122bd119e0428b2088830b6c387426d891a09b221ec02b16090406252810080eb13bc03a40e38946038a207c4e7202d0df62a8837c8037007400d43ff874617e203fc07f1fb10f9627b865886f73d9c03042f381ca443213dc4cd17bd09ce277939684cf03ac133401b803647ca132c2db21b9065e0bd827883171ab42d8404189ee01020c1ce8703aa357209ec13d03063a1c0c78ea8830706240c18f22827b3b3475b819b1ce5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1441c34aed837636a2573c4fb25092b860898e3490df0c9c194886e959f2b3c6954adb9bca02847844acf9b0e029c6d44abd815a027c6f9429389f60a4a553cc2d18ba07345fa4a2f945e04a2551cd371b4e112c6d848e191c233bc54dcd8701563c22548c14b02510fde5a083f716ad29d696984170b3a29d2545c1c11a8929ee2088a5e945f04bc08981528337066c7858eff035233ba0ccc1991d0a33bc0d08f0a8cc319843db4a199dda4aac6d449f59e8602ac6d247e5809a1f924efc0a11bd527262668d16936313348c149a7899e47324ccc3d31029262e842927e8aff10642bf496792ce429475e496792ce061c8d48e9092cf33440c28d0092c729b4034894a9277028464c492b92563d341b68d0c92570d9c1b48d10922b24547ac41c399a2344c0e18ce8921324247a9490d84960c4c094464d921a1932493cdf71a56076c6ec492183b6369248ace9f03863bba486c90d03120654668490f9bb2070c6f0490d9d3e34440c38ec892173d4c74e81db1b51242677681c31d39241e2ea8144920b15d42c847b78f6e361a470c8f511c123f60a9889491f3142456d48f7a242052247ac0af015236a2476c2b90c8e08f202bc03f07a5014e03d809b00a6015a470cc99015a1d7a330c6611932027c6544661814602a469545598b5a1982029c0530135069e4468946834b05e4470419b833634440d18f388337069c0d28d008333066466881a71d3d06660cd81991a2105b61b1843280671564019833127ae05b23a6c16107221d32064c0fb01910e161c2807291c700dc98f45f1882217c2470c0ef0041233e467893491b70d8c21848d9806e4eca468cb4d16be0cb45a048bf88962472421c067117d0b464218b3305a22bb2467c98b1325232e387893500d624b2387c0670e1d23169ce8a96917f01a4539418b821e062a45dc97d01ae261a41dc4ef107522d645d88b523f22daa458c8b116a60b4c58d48bb940628cc16a89f2916b0b6c1708afe91630b6c1708af6915f043c86548ab9a6235242258d4e914714b47dd48a18b861ac244ecaaf0fe522567e58e5291270e7c7d88ff1101d22460e68e1e9073394c41c8e1e90bb366474881db1e751fbe2e685d517411fae817885c8cfb14b43f541978cfa065a3cdc5cd0baa2672186c79b061a1fba3cdce4506223cca1a1c2e3068503e607c85870f352236034806714b9222e77f81cd1d211ede677809d1bc9155e08f85568e2b00241d087b68bd70b3c2f54235846a1c52443c06900d6254a311c0690c4509a617182688d7b1f7c726450d8e921432345c2fb0d1509b6241826c8d5b0c9c35e46498d5a192200dc01100350ffe21283fe8a9f153c69f48858806439243ed22d235a028c647428385060a3c49747899f8a0e3a2fdc3910bf648e2330c3dd0cc108d63c4872481b708d408d404181b601023f4d1bb1f8d1f0e11787e88e4b0e5443e46bd8a5e14fc39242c5864e0ca43e1418b85a604e2090c2f1237e062c17893550d7a05ec09082c48f1f4774090878e9107019c65c42c5845e4d54178815f0589220602d87b890fb0fdc89f47a785b21e9a43dc41920b121e6033828b020921de08f82f52366471243ac39121f921ce33b9041072244d2438c679053a1a82437c3ed00c104ee09d8ec290d7057c0b0820290d30a74118485d8b72177242bc49507ee43023cac79504a9215616a82db13e9210e16c82d515551c963928329243a018241cc1db1a8909d6140827f12a508c617b827504f208c40bc875c906f0b549cf47958f2a094a418c41f20e120be1a883f7020e442a317c4f30c5d20b67018e4f0896395a2c7c5710b1d20ae1b2909f273d207603484030169171e1d185c6858b0e441628544902b4e8421a4769862e3662199c7690665203e26d84dd057d20367ee8136900b201472647df86221f7a402c30f1c711fd612293bc8fe3133426d83cc8fdf0c5c72647df86323c123eec5d7207d1f2e2b0856b0d411f0e1f9806085d30fcc245915685bf0c5c71c41458fde26645cf814516260ba450c905f159e0b7c33987dd22ee2e62174c14516262e7c3ee92fb173105163f787c311f223dc3e58a1905d2051409447cb8fba2e643e18b9f13321be43ef47c38fba2e6447c88f70fe21f0c5a5814b1432425c3e547f1973e2b3c33987dd17321f0c5a5814b1432266417191768fdf1f0c5a547dd8fba28643e1918916950abe8d385ed055d1f763ee89988fbf469456747dd94f6019c3ee8b9b0f862d2c3678b9f173a19a414890348fbb1f0c3688b4a8f872e7c4cc87c3043a29ea3e1c7dd059e0b5416c82db0f862c4c5678a19171e03cc8ab808520ae2e6420388bf0f6a1bdc05a806714f51f763528a7b08e30b34074828b00ce11c23e5cb9d0f8f0bc414e80ef0d7a4eb455390228f870b5416c82db16262b3c95f8a188f4f40241408fd088e33fe43aa847108c6435a3cec79d0f4e3a7c0ee8d5e8f4f07640ed8daa8f3b36f475681d71eb11e4606b89ce8f1f13cc84847879ff633423b8c1891d791d3e69b8e1503923822161c4cf058506de0db874f039607346d8474fa5663c420dbcea51d1e07446b2411182221d3c0df81b68e9f1d3c74e476b9a6a325407d8d848ec73c1c6c581c51db11d3e08881b91d0d06de77681b71e111d26193832907d6018239dce7b0e761d240dc81d31d01) (ReplayFast.packedGroup 6 0x18dc6de917b06d6327207bc53f047614bc331853b11de03dc46185e311be020c41745438e56018228ac0831bfd1316213872a85a7043c16984e521c5108614d823c875b044c0a6919486a7044c2a18060858b08ec262891a8477222446182c506a623ec48f835309de20a4162823b11121b9c472800f002e01c446a8069081a3f1c35283250c621ab442c815305b61d0c65f8bd1197a331444782f1075a22bc45b43538d962222162c8890d5a2224373823b058a232420b882900d213a4285800f002e01c4030832502a6213465f8cc110fe10840618c0f18090b16414849f06a647dc16287b50dee2224373823b0d5a01841948327213a0214285800f002e01c4192815310a201a420b88c320b602c465f88530c620ecc6624353847613a444486e710520184194832711e62374034841725721ea43da8faf0dee427404288ad0d5a21845ff82ff11350b1624f82db06a62f5440586c50bce1d2416283f5010a163428a4829989e204c11d882911121b2c41990451081313e356888897a71a945e94c318d4a1e9a494c16b1861244659181529113003c297816b0a7614bc2ee8c308a87052c592423b8a8608ea42dc3191c31150e192800f065214ec297816b1862178c2ee84fb0c6a0f3211dc6cf001e14ec00f8543003a005c627823b037a3fc498e8b6305421b340bd9165220e222442d83bf10a52226488821b077e3c5c44482e31205244648c89291222404c09b423b989e13ec11d4c4f8a7614bc2f188c30bb930c61f08c311131225e16688968a27139c28948c380c21084395c6010e9115ee32e87cb04b50eae17890228263052c0898b2500c204c2090c29d045e09541788121277a1f2a086c2f1032e4002063d25f17ca230a062c25b262221c2024c6a5093210ec14082690cd60eac15e9133009215ec06280c7021a1cac96d483d859220f21f9c1f707e53136811822f053a4262625c7510eb2041c81692ca9893083c6248614920b064c48248938812100c5a1461b8c363c8c794860d1e55186e30d86170c223cb230dc8931e49185663986150c363daa624c6130c3a3da21fbc81f07ed311e0e38dd4988b311469381dd1bb931160ec81d71a5d310e62181d903ae3532621cd3b03ba389a620c1b91a66112c6bc4c3f83a20714703844b1db130ee61d81cb1f9130ee70d81d31c4d30de0e28ed6951735046a281cb1a7507060e0929f151530c60f381e5058910562e68414985f4e6c4dc45f189964d6225ac4b5068515fe2f8857e984b46fc6124b838d2e0b9a2bfc57f170610345d048058fbe2012612c1a5227130761cd8b8698370e6c5844c19a3f624f2609c9bb1fce26b2080c2e3020247f2457c503115e4c5a608c25b017a095208ecc1109160d7c08e4c119f2e0fcc26e88f68cef12c433b44e789ce13940a24c0b92ee425c49849bda2c6411a186cb3113e2035c58a42dd85ba0c324a0c9411379231646289cc9813274c84b8a9e8cbf019c058445d8cbe096c22e825698074f0c5404bff893e0384386927090ff127c070887f24e11176122845c97ef07547844bef863236125f5c3191b190b9e01b803504b505ee17382a11f0a408c0bd81f9243207dc0d882c520491e560b1815d0f29207e20b881e97d3058c85c48938c163c9a33bc67721e11c2e033821f0e1521be7d982ec85bf0c5416f45f38742224a1bfc5710be50d261a4837e8f7721bc93d448785161eea136c48704d91ab62a186ac90e712044394231a68608c22f9c60b0be52f9604c806123851abe35791ec97c3492c11c88988d7b391435e82631c591dd604c8774860b0b6c1824bdf9f9639625eed12b21912f667d888a109c12ec620380de975f101c5a447d581aa49b2220c7d522d90c16182875108823ebc80784b7096a30c25d5c45b12ed2e7e7078f2108963cba5ccc49325f915ce27285cd0ae63dea55cc4e91571187e90192990c3d2db632b82329573459c93a40b389ce020c059488d893e0a0485491f6853f0a7c45c4885882e104459d482f8baa37020d3c1a7111a2e623c0c82f0ef103263c083ba804f009c064410b892a042a35fc6a50d072ae493c45f78fa21afa10cc5f704310e6e1a8840309fe1294070808b229222148a9868307352b068c083cc957f01447d145d389da174a55cd07d0ea520264c286cb130d1f5640487d50d7d275e2098419167525064a080d713411eee3dd8285157d1fae71d8d47015232f23b3c9c325ea292a10cc21925da2b02132c43f0fd5086613292ef13ad04e62e682190ece04e425b903a91070a2c441436589da0d9235fc5ed08121afa44ec221159120f6070818a8fff22749c546a7a7161e0403a410b89d6042a335c5010ce645d497b46678e0e20f43ff45d389de051218fc28f24f21d54821877b0ea63fcc7ce84a50ca613b47f291c716da45bc35c8ab9089a031c33586670d4e2ca42e9831e973b029c0568c8c973702ac6944b9980d625ea5c7c7bb0cb522ee45d8932914f13d40a688a708fa147a5b6c4ed24292d7627a814d222a147a3cfc79f12a1221e4438a78969713b4329849721112b6e4958ada881714a42054583a296160a1fbc3f71699102e29985e287ef0fdc20583f916792c4e1fe841116ad2c1e40b9024960b3bac704844b1de52b6e7a88d0f06d63d2a567cd6b1b5632640ba8da6957b2b3c55e8ada95e3)) (q (ReplayFast.packedGroup 6 0x142c61784e9106a47ec0bd897482632674098853b12e904c60f984e9252e0c4c0f9929708ba267408c883502622c944d68811134911760f984e902960c4e8bc893c85df3dec0a242e589561172007c29d0cf208bc12b82550076003a134c6ab115d012607086a509320a0483582690f4e012438188bc83e7093c0f982e5075a24f2172c2e5075a28cc1778291139d0bbe334815109ea0bbc51292311696030c165907f13e50bbe0a887e685cb1b3c8c48a3083e71cc4127815109ea0bbc28f84ad0d9e07cc2c6824f05de1cc40f981510d9e0c4c5d380830f4107ce0a884f50a3e12b423c86cf0a862f3c5c482e500d22cd40f9907f176e030c0714543895a11e42f2854316fe2e2c32986a50f9a456c4068b0a8a870384034839b0a8607ce9728fa303fa07cc0398cb7197606e465a4731849e1b3c3f789b885df093c17787310fdf26ec0a8812902a2030c3f38c1305c60b8409b91a512e91cc612782ef01ae054427a87310fde2ea43e6927f162d1fbe0a88429083e2e2c5bc86a50f9a022c5859133234a04da398c24f05de0e6c0708313083e150e5dc866921be2a1a189c0e101ae04cc5d4866921be150a177c15109ea1b3c5e782ef24fe2cd2177c15105cb0b8408782cb057a232472642dd85ca408a127c6d9049e1bd45158bcb0da60b7459786d9049e04dc48b817a85bb1b6416582e1100a084c54a424f952a0bbc4d98a2b0db2084c142873109f60b74597824f24fd0b7616582dc849f1b6410989b3050a1cc427d87ef049e0c6439c8eff03ae071441f8d211da5093e36c831305be0b2c59782a1019a2d8c5e4824b049e2ef432981b68fdf1b6418b89b3050a1b641098bee8e631b645d085e10fde020c6d08d4d06263642177c6d9122e052c17780c701aa2a422efcda51b121cc40e985df1b652356123824510992326175813691872b2c10248bd831a041245bc0e1031522b608980ef0cfe035451748a9844a3c120c5c217058e062a447c2f124d51b2610b86c891131e4435048779d8a342c7a08f450b9e3d1a273c2cb1661108646289d109ce2a7c8fd8a58822b046408a842090eb300c4a54873845e0952436c94f14860a2454b48699a82074c6a6486190b2360c0dc8d7090b307440e28ed090a7302c4b9485190a213c627881d10372324a428c85303a2071442848538ed606e46b980fb1a65214676980fb1c0d13c664a81c519cd073e0e784f103a2074c6db8dc1089634e2426c66d109a4d0455181bb1c12112c77544f1973e0774278484d987e3104278484ba7362f0a0e7d3411546075470a8f4f08963d72090cc3b1ca6387c0e78e38801f003c090410d801e0432422c00f1849210600790c4823b003c08e4095801e025241cc00f10d120ce0078b068527003c14941a5801e06923a6c00f0e9920be00788f89053003c47b4825801e21d22fdc00f0bf51e3e007878e8ebb003c3ae4813801e21da118c00f04611fb600788728fbb003c3ee47c7801e1f1a3c8c00f208119fe007867e8ee3003c8e24557801e155a3a4c00f22411d0e0078f8c8e57003c82e46e7801e4f2a0bfc00f02fd1b16007928e8d5b003c8124655801e40022edc00f1f7116860078fa08723003c1c84545801e1512010c00f004116365c480d716dd150e3c88a7e8a7f24ac687453b8fda4322193cf29064e3c0a29bc531213506760ee8e971cee064466b418783b2061c684818519c9061e0ce81871d8514be3e590ba8a4f149c0ec8c9d033a3682293cc911aa206446ab45158a2a3ab40df8ef88a2b07640e38e7e8a1f143c0cf87708a1f39c40c98e90864b0c9448544c59eca3b3c0c98f3e864b0c940ec81dd1ab9124678184911e5112767948f0b03ba363a248c1931d7511ee51180d7177d0606294852b036a00440c0445183b207746ab43fb87c2079c44c437ba60a032a1a9c00f22423de2194c07d23e90c9675581d71b750c7601d82c5988620e211dc5cd026d01c611d807107fa101c5d0423b8812104c20d8b9080e32ecc2088b9280c311ec244838d078a0e3a00fcedd1afa0744777401d82c205749254017801e058490f400b8e121e0c005816a801f018411d83fb0dae0074030823b001e14ec29b852f002e4b7c1fd8353065220cc25482c511ca230c03885dd0b4230540348d22803b0c74030832506a600744099097093a04fc999864b01ee209200ec06125be0d4c1bd87ad0ef60c7424e8325001e007c00e8017027e192c7be80f708a221147ee884a88a30c7424e806106a60dec192813f0c9603dc3d684510a4e425c999886c88a3018496f84a9063a12741928851212e04fc999864b01ee22a21bdd329063b0c94030813f0c96036411d83fb12364b7c24884f901ee033445e40f785962ae2030c0f700c21314297800f0a760c7407b853b0a5e17741bd431d8bb624a207bc0f7065208ec48d831d0a7e14bc33180610a7614dc22888c30bba195420e8f6c88a303dc194823b12360c7429f852f0cc614ec47d85e301063702194c5cd0baa246446188fa81ef03dc11d86d2864f1a1479740f780c20ca499d88c301ee14ec29785e3064e08ec19289130a2a23fa193c00f047631e4274853f0a5e198c00b84170a1e1eac7f98327028a240c32986a50cd2206422886b703ba01c464f43278eee14bc29d85e3001e01841948327010617542a183b9213a) (ReplayFast.packedGroup 6 0x225c56a43a5875a1b2c0198a1d127e1a944e8828b0d050d56352866686731a9416d86668513044c0a6933083eb2e3c345865b090e261a0edc78f1f610666925817f8c660f82044c6a52266022c044410da0861d5493c408985c644744058fdb100e410c3bd86730d4a03ac28184a50512456c8998641208e143c594865101120d52071cca9038e3292030ce910c663cec0ed8d98806710b427986f100660184279851b24fd018601984ad094e13cc216871517c218cc029c3d11f620f82026c1951ba500ce372814d085a1b4427986cb0c121bc437a80c3024a00cc02990e907a20f3c1f0889907423ec401e81610c7207940f081e30f3a203c05e85b300420184039804d06c60ce408683a508a237b4761854f1d2d01863c48461059a251c52e89c301c62982029c0330dca10b427986f10dea04940a686d10d961824319805300e6036438a858317c2171415183a50caa1b9a029c6332496007431686250bae1764279842d0a0a4f3c57983c300a63e0c9268379009e4b0c5f0820b0e560acc240858080a718949e78633249618b42168505071e018423f8053015d00ce372842d09e61bc437a8125029a1b443658609006605fc2ec85d70c4a18cc31693cf003a492c5538af3078606645f0807b15790666282872b06b20e3c926804f05663e0c961820a82ff13cc1e883cf07c222641d0839f1f620cec19c81e3101e16cc0bf83a510b900ce21684f30de21b44365860900e600cc1e883e111323ec40f281e103c6203c2d981f526aa0e92019c42d00e61b9427986f1029a1b441d486090bb218cc316924b03322af403d81f703f62f84014809b000e1c6401989f5034e221c16d88ca8e332d8c1a546f5803604bc08c89a70c662f82378cfb3079e0f3495284dd2295171611785c48cab0b340d34615857222822e2c2f1101d00ce6868d1119be14fc0198cd08b4f0b341658af91602279c57a839b12d10e9632d868b171e0e9221ec4d709aa1fbc21e8c748afb30d461986b318590e962438808814f18540538d25015a3712053c0a71f29025e04b875f0e320e922a1c6ad0c91143e07084a5229e43621d2c6f5194d0d7e16c89e0815f025c7e386f50fae329a04bc543015d00a60148601084e025c5ae86d10d962b7c826850b00e61e7c7e38811042e1bc420685f9138e2b4c540435d81aa034401041f59a024d440528dea8053025c82684270c0201cc36886cb07de171426e84cb07e20d741af847f091611e456f850502c23ec40fa85a70caa178c2be82a308c200a40b541f5884e180404b83ef1f62413403986d10d960e9426d83f106be05840fa86390c6607840f1880f0b661cd4010816908c333542878461030e06540d48e6e8b6708bc1514461830e33546678193199107d62138601012e0fbc7d8904d00e60fc41af847f091611e428284610b661ee40fa857d0f1f08bc40746e7999e072c67645b3884e180423087f6812f07942d987f7101a13d4213860103ca1b2c2d9809903ee025c03d850b02c218f409e85bb047204643c786e71fea3f1c3cfc8cb12c6035c3cf480d89ea109c30081e50d9616cc04c81f7012e01ec0b0880d0c7a16ec11c86d102321e3c3dc8ff50dce178c2b28811042e1bc4166892a8de329e44e28a770de22522408ca5d081a297a373c39d0bb21b9a406c1e50b661fde31688988f1f16ec3c791810aca4f3c2f1478f823213d4213812f232a455428d87f68edf1dbc54581d111211dbe5458e3903ae386a00bc0d101aa005a2d9c42703ca180403d85b304721b2c31e846103ee07ec461853307fe169a2d9c4270c020794230807b036216cc2f181b1084e18040f2846103f605843b784cb210a17f411b85448edf18040f284270c7a4c44368807b012e16cc0d8846103f605843c784db101e091c3b78735002d1dbe01d803f15c6073c3b7814511c2020c402840d059a2cfa402cdbb03a636323c7c42702321b9a230c56708c116ce0b0907109e618bc1ce847f06ba159c1e6874d007e1e3a03bc5b300ee06b238cc7d70e321d7a401c1570e5a1e942ba854d06d605d41df85928fdf321464184e08faf1c645ce47cd859a12e23d0c4f306c60e7420f887b1582012c55f458f8762163a398c14508220ff45d646f5814e028464a4543814a150a057c7d7015e2e6a30dc35f0b410f1e1e388028c2b38f46a5809f1b9516be20889da8abf1d443a98faf201e3fcc7fe855e88f711ec0a242af88120aba2c6c4ed1f9d030606080208a871c643eb809d1b19048e2b381228a77186c62486190c2911862b0863c88bb3c146d281bb1dd1046e125823f02350c4e2a683670ae24f620bdc11323e902ce05989ba8263064475a40b3816605ec4ba40b382622614059893d05b60c4c75f8136862704c44c282cd016624f4098898505b60bc410b88a882f702cc49e81310b5e2612059c3130262261405980f3026e085c44b40b382f625d417a81310a1620d48ab8085013226942038c4b016613ec45681370262261416c80e8816705ec4ba82f522ae02644d28085133a04c44c288b90f52041c8698461080e085c059417b82f60c4e1d6824e82f704c44c282d502f626b422d8827137105ee098898505aa45047bd4131826205ec49e81310626046427d81f3004a04b2189c13103e613a44ba8c1902f713ec92e413183e604c409b86f5127a))) (q (q (ReplayFast.packedGroup 6 0xa4450e43159d4e36cc0eb8f46861f15fc8a380708383185c3088502833b15ac98a41879e7607246cc41719b7a1a146e041219cb207746a340038446000c1fa8171030e079c0f28121038206747d983ce83830fd40388f910afd06760908319058904860c38223000605c4090819d0a5e0c6418a85bb20620e120c3c223000605c4090819d0a5e0c6418a8fcb0382061a0cec24f14ea0df2090c5cd02e2000c297822306320c540ce8409083610640908a730b3a2a12090c3150632088c297800307ea061c090830f206216ec0e0c1c10632149a090c52f06320c5409083858a4e1c42187c7111f664a9c1c5419d86fa17840c3ce491c6206740c381852622389a0b8c22302e2173428c822302e21b3c001852f061e0c6418a84c50832104c1fa85e50b520e142168a7914e229dc536917307aa125c35284ed0ca614049a7442d833a10b42f04385883210241fa85e516ea2dec5378b7d09da0e1228cc00307ea0c3c45344c580060fd418c918e870b162424b8653269d0df6360824f082629f218ec3d510e1000e18c80030a4e000c111831903821784161c4fb23ea49fc08b8238855304ec0b5416f9a2234040c98cde8243088c8d5901480070484001852f061e0c6418a816e852b1f9403741f398da064c61e41718a1607ca0b7c2231f6604a48e7831d048a05ac138856102e205bc3cd8285047505c60b88e48835b06d42958539001506760b78e4882e305c472241879c9238c40c88cc482df38c40c98e62827700ec094400382420c6400182510251000e18a83190242000c2978223061e083c0c3831d048a05ac1388561035a1af40b7813b0d66392a0b7c19d02dd06b652381370b9a308a0cec2630e2d061e7d98257030e392472c8e531cba38c47338e0504c6112c7d982cb027e29048d28a52830f3ecc2e685d514fe061c547882d03ba22aa0c3c4f710dd000e34081210a5e0c3c18c8315041e0bec0018895058638b435e81e703ca0a5472a8dc725fe1d12001c0031c9205c60ee8d428007000c0b7826304c2390472c82470d66396a001c68105f60a543a28ceb0e5e000c0b7ce3103ba34f2001c16f0dfe000c02385230af205c439181ad05522f7a0b8c1e703ca373a090c52f061e0c6418a82fb10b6079c0f281210d0211040c38171033a38847148dc31c2e098c1be92d8833b0bec0ec8e590a3238c20b8c52f061e0c6418a820f05f638b435e81711c3d061e18a8319088214bc0c383150a5e0c6438883850989061e4b38187033913167118e6103b23942090c12104461b4a220ce1d1c920764722419d9c2e0644659412190b614bc111830f06320c5417d850b03e606742628441024217347138e3126ae396428cc26302e305c414a44418a32088c28581f30d9e079c18c87b122e616ac2e68441153e211c54444418446142c0f9879d0b0e29e42208a6e898b142c0f985cd1cc10676111850b03e61b3c2978319062a0674262918f0b5113162e684c4833b1b3c297822306320c543888721033a259a2d9cde3121e07642c141bf921206fc0e381d91cf906fe77b81bf1d5516c666581c719ad160e6238de28a5f0c6429781e11505153e7ac8d1303523cea2a1c12923ea00d42d0454184461782297c1e106320704293c1290a2b159c85d45018d023e9c2c3931b1476456c53c41218da2140409083150bc21146228885c82431b4409045018da21404090c1510bc20482287cd61030a35b2280c6d10a1607cc2f0850107c2079c2e685028a031b4418c85e10a1607cc27a868124fe0f840968129022e06d42958539164e448c3ce86850c161402281cdbf1eb6075c75745019d6237040eb8f5c8987145448a44bb8cfa4e1a243cdaf1ac6072c6c944859ae636140dc8d9888e306e46c7445188a236840eb8e9688c31b3c112442d89e618bc972839d0c0602421e1c5bb1fe10ede6228926874b071c735419d8a4e061c0ce435f85b20c1c3a88759201e40b4924900886ab172c2d685d126de17d21a1c0e105b60c1c83d87510eaa130c807904315d21b0a197c5410a850a0e075828286271844189432197d22222181c24b0a5d0b0e16f8e4481eb03d4447428985e23132133c6470c2908c60b186450a8904e61668138834b12143f6415f82be06920efc0f30461042e19687790f1a43bc2d840a387fa0cb408580a901461e041db415b8f260c0c3c9877f0f1a041c19684eb1f26027439240498932077c14082670642056c0244235846a226a085c857013e042a141c283097a12ec1a142838a02477a108c0e105b60a2c108830720f61d443aa84c3201e410c361846310f1077e15e84bd0cd506ae144828303561a9438382cd0baa1fec3998083042e077a141c50b05120d5406b82c3075a0a0c1978b6312710cbe35283550cd20a3c19782cd1ff10cbe1aa828f094a0a0c14484ef0cd2142c06b82c3075a0b6419782cd0baa4c9c930432f87562772141c28906aa142c06b82c3075a0cbc1d5828306be24ba1aac2c307561b2c1d282db00660f0a161c3ad05120d5414486cb05b60b5442a8931051e1afa146c4cd05850a261d6803305120514365828d143a24dc197c2cd0d250a360198289028a1a3c01986cb133e0b6c352847115010a26365803305120a344cf8a1d01c22d8c0c58b18851b0a24019832f126e0a3c1468b6313d50f0e35282170cce) (ReplayFast.packedGroup 6 0x22146ce44759f6613ec09786f10c6a423a222c63308a10c860f283e0862b18ec74e427b84462994203841706f6298444f8a5c84eb35ac6d785591b59002e365827d04ea090c319822302a6002c08981b107c207947c08b210906122c24680f104f63ec499b812717b2138432b86470f0509ee0f081e702c21abc0d7835d0c7211d412d41b183c60f82005c00b04ea4c540b5803b1f660c4c111827b03c61b2c31d845b03ca079c0048153145e49dc590847d091a06c48428247261906c611183f703c2078c319820f035a192c166863910ee0b440b7891d04c2490c07b416f9f8e05bc0d8427b888a1b2c31c800b262a05ac01d84451f660c4c31d80230c66088c31582bf08fe28bc265827b064211e41f5831488ff088c51784cb04f620cc2fe8315859a0fda189c59f0cb10afe15f8da7193236bc6d48dad1b560ebc0d48312857f0afc0e48f591eb6153c7a784c51ea50afe77680ab19d109ee26590d084eb0aa413a41218242393213ac633058901e618a807903ba07646ad407992423a62005c63300f2002a0d8c1b11486101c51f41b1912e09d203cc24303620f840f281e30066088c13d84fb145e0924162812502a60afc5908fb100f106c6019822304a213ec517400b888a18ec5f48633079e269c7d9825b07c200f431c800b069612ac27b86a1034a014a005c4b121ee0c8433a81b1001511d62c086ac888b088c0fa444182a611021fbc3f7087910fe20880b70de61ebc45c443d80e6069c7e343b3903e3e6a1bdca7b14c90cce3c381a10312337a191ce771d5a065466b41878646061c0e481dd1dc9061e6b981c7030d0c8e7738da1038a3cea156c7c10ec2020c45242a79d8e3d2c2e78f5085330a14059426184c21b8a098ccef02623bfa05cc0b9154e07440eb8c2684c3188c19141f380060c6a0bbc0e102710006017851500020914017404783621512000c1f318d2132426c8c770666000409781e1187a102c636825106f609840f381e51912301c2bc804702ee1c9c39b8fbf03c60a9c63e41f383e60784199800083e70a6401784810906102c13b84d5099210fc0f98d1907a6136423a847f090a094413082ad03ba31bc5ed83b315860dac222843c853300bc20584d5099210fc0f98d1907a6094498882990d660dea242cbf303ba31aa23fcc6703ba2fc223acc3903ba2f9a205c4d909924b420f9cfb303e50cce1998c7703922fd21bdcbfb03ba322a14cc48108ea1a846378c7b18d631d45fa8c3907661a140c98a8083e700bc1228251049611fc23a8445071a4a9c1bd8475005e092c1288245088a12043508299081607cc0ee81c918de31ec6358c7500020ecc34281e11502064c61c41f3805e092c128824506f6111463b81f30666078400044458ac21e0a0f9c02f049631b41228c69187a0984240848304ee094423a86a10a42320c0f98a46881700bc1288bfb17ea1acc5fc437b805e14541bd8bf517f2074c5f6437b86f6111462e437b83a207746324333838e07145fc42fb85f6087410f8b6085f7298c1108a8e85bf08fc35042ad97ea1acc5fd429989b2132409784d5099214541e94229800608920dbc001036e2fd40dc8bec836f07140dd8c5c83472a5c00289d0810f178411180868173149c5534087834602e42dd867d0bc2178c2b3855b0ac6146461492b1036e096c3428299063605440a581270d9a0ab411c82291f06021c21042ad8b76178c2b385190ac606dc2ad92b10d0a102c43982ac8563163c74d42ad85560dec04342ab92a22a7c46289d10df2291a14cc2eb056108a621f88a12371068e0d183170edd068e92080b98a82492c199824d0a82492c1998251048e0ab443082ab017234cc6b7812902a22a442b382fb090a4c542788851004e068c4a7892d0dd2425c3a582988173178415685410666492c128824703a209342c488610556381c05c802d02520c443668ed709760a9c12f844704510ab615585411aea3b542f08631015a125a155c54124960ccc12890b5048e04a40a88a910ace0b7c1558587037234dc3b483110bc214f438986cd055a214c07d8555a62a3262155c2df0a82492c19982471b0617842a0924b0666094416f8d870252054454886cd2496093415582510252159c00e85e3097616d427c8b6310a6214401b82070bb50b7e2a0924b0666094409481c50376382c16f87df005a3bfc2f086cd048e12ec2aa84470172097c15682298dbe08a2199c54124961454199455590b23bec0dd8ee2803f007c0e281bb1e150cce09483170a82492c2b3833302d512fe4d58939212e26ba199c541249638cc801884d02520514041866d02a217240118037097e1dac3b18d35192a033c4a6855500d60ccc38044bf84262534546849f10a2104454986a5097d16ae3b181bb03a23baa2d4c2a710c110b62168c368b3b2354925458983a20714769458790c2365a2bfc763037235e2238cd7d08e236aa29ec45d085a3622297c53d0bc5149e5f681cb17c5148e0db92b10d0a0c5c28cc5191116075c0e88e828a3336146cc81cb1aad121e243851903a218743098f548a3314043088f0f03ae3a32280cf0903ae3a1a243c4870c2618445f542b184aa0ac438444c587620c4a24bceed15da3c22216c1d1037235da1eac17d0b01021e0d48086870b000c9254089946e251452d8a590112270218cc9c7126e)) (q (ReplayFast.packedGroup 6 0x166300809907e1014e01b807300de10bc2568af0803301dc005822300020064315863b0c6618e436b817f03c607941589277091603c432e856f21f2474403083248033000403b800b044618cc31c86d70cba15bc029801905ea0c848ab401980ee002c296852b003208f402c803d04b1006600c81b507c10166089800b0a6206c43b8405384461b5c005852d0a6201dc00086390cba18cc2b780590d2a1a7c31d85090906122c0768079047a096401e829523a248d484184fb00a501e600585290a5a14c403b80010c72088c36b865d0c6615bc02c826d01da18ec315860900f200e41f0832503ca0edc050817480f3047c17a8be526da20a202cc70904b6304401e855708fa466a000c63b1f66002c2b0800103de01dc04680990446031c0f281eb028205a49d9838b0a62024c1ae875d01b615ac36b91190ace0f3c77a83f700f21214168848108222b3a000c00b0ad6088c03b86d71f6644642b085310002079c0f18b2108fa122c24680f1060607b431d926707e205a43a481af25e601e40714001801601dc00085090a520294590847d091a0164315820c814b18ec0f8800b044601dc36b82f5024205a42b58fb3223215842b380010a1214c41e780a504961a5434f811b052a14341c580e382ca1202052c00b0ace3ecc1e7822300ee1b5c0f481f1018e0bd4382812102d2044c34085610ad6000428485470a6214b4295820f0c12075c0b98143030a08f42868257024e13841d38f8301c605bc04e80a51b5106167d991190026034403785db19c2132c240913102cb059439841438016159c7d983cf044605a42b591190ac214c42968143002603440378ce1090a06220a1c23d0a1a095c1fb84b115e5048600581690446002c2b085671f66142429881430242004c068806f0bb618ec1c584cb226201e20a1cfb30c760f3a090c63b001615840008fb30a62088c286807909620cd41c38489052901e6039806100f20fda063c223001601dc36b85610ace3ecc298814308fa122c24680ed060618ac31d838702d201cc0638be50a1a078c17a926f07ee22540308079858e09843af40778446002c03b81850ace01e40a9812102520864122898a834342d467f418580f204b6111863302a60b1203cc1a102fe0684096863b00ee088c30481e703ca0784014863308a20c9403c83b7038602846b58d59030a09d20e1c0a105fa070c0ec85030a1e0f7429241c39aa2358c13184c6834304b431d800b0446159c2b586cb034207940e181d7045a368c3598da0845b07746f680a11e7d075e79b89df1b31070e11186cb03e906fe7ae8db103923bca096c2230d960a8a03bc1e300ee18cc09682230d9606860fa8186825b088c0f1812d034105ce7658df702e63d62096c2f915c2054c094812d048a0a320d0c1e302fd01de11182a30d9601da071cdf51bbe038c2e78df080ef002c11182a30cba0be415281f103de078c0a98fcb0c6638643918e651b9a399c125823f00ee38141168e42831336b42ea8ace82eb193413a416587622a8a030c2cd0765002e005822303ea0a8c31980238c72061c0f281e108a23ecc98a806100463af479c92a91a0205d479a40619b4237b404e8d088047077464b8d691b3e173c6cd400b8c76018400586cb0046059413d81258c7618cc192400b8d96002c09282cd08b6083c1848759205a062454c8f7b1525062644b8a431ef62902092c63b00c3008c03081d703b205943198639037e1e740c48d6c80c3008c0b2800b00c218cc31c81a11f0618cc365802302ca088c0cc82c5077a05840f181e502a603540928828837f078461041a18c9a07840e181a10985008e3658022809b020c2ea8dac804718e41118023001601341668a3908b6088c531827b14ca480c3d484e5092610ec27e8a6b0ce6251c0728f710f3201740d3834f0c764742026c1bf062a013413d41bf88b63ecc98a816b007611d423f824d0c760e2c240848512562a8c538404d8d02182474883151d3e1a6c31586331d4a3a8c750854b0ae216b41bf85910f7e33ac3d185f507ba37640f581ef1ce23a6416c86fe804706fc06a800b0626090c011807300de12c422286330d361a542be87e4804718cc0268022837f002c1898023066618cc026c639009a07940f585b109860c8c0ca83a4809b18e431981bf1946160c6ed81e1009906fe31d86330c7206fc6678cd70d361acc66c41bf814a06fc0f087e88667002c1898443185612ec1fa881704b601cc2588f83044618cc199869108820de401c882e8977110c189800b0c763a4a221c3130c760ef6039859f0962116c121862b0d361a5412c816306660de401c8fb7069a01bc247804f08860ef42c085fa866701cc2cf84b104460e1c09481990916054c158c1e303ca2c82011c2430d023a4418a8c2d0c5618cc31c86950d3e3a8c74f83330fca01bc6ac802300720ac2199ce9f19a20ccc0f081eb014a16ca189c45b00163ecc98a816b055200ec23a831308fe093431d8335090a3264255caa3123912167d9848107630ec40558d0c876302ac1d88d15195e112c0a244818ebe3d2c70988bf1ead11fe6cc8d010c7602ac79b431388fe11d47d98223059a0c4c31d8083169a2cec442806b0ebd11fe23a90b51f66116c11182cd059611fc11f81530226419c4b48aa115fa103c57b447f84460c4c6cd863b11a2) (ReplayFast.packedGroup 6 0xdc982852902d505f60fb8eca82df05bc7ae4131a48200cc690402d805a4a72065c56304a200749258c29017216ec89b85e3019605f409882490be6060c15986cd0a6a0e4467f4183819604c400c812506224212098c251249616ec2b185e3017230a427d813082fb094492585bb226e158c2f180cb08aa114c31880190be60f32098c5bb0309032e128924b0b76158c2f184fb226e02e4614801d02621a440c281af0cae1f74065835c826316ec2b185e3226e00cc36b402d805a072c0e88d5c819705f406540a1862e0492023c6cd0b3602840b580470076095a050c6391131011e2cd8be90b2e05ac01d80a1005608dc02340a180c206f2015c02b0127000c030402b85ca3ecc0de81cf1f6200ac2cf80798f7a01b60a2890701060efc03c8d90805715840b58009037a06b40da85330b4a1b2c366867904ba40e47d88fb3039e1ce417293110d0218dc7bb8183012e07dc13c848b07d600ac0d18b3f1302298c036875e8057028404982ff026200ac67740ed81da36f20d1cb5f16aa0fe40a2419d992a362c6c788031acd06265b68544830f0dd45288306830b06d49dd8fb10e3d05fe324854482eb18a436c4173842a12420b7cf1103aa36c20b2c80f1f61058e0e88c9c82b3074c0ee8c9482873b6c0e38f08825b3b6c0e28d8c803f007c23841258006240400181210586021a090c1211ca638fc0e88d4c824304840ee8868824338e40ea8d44822b16848fa40cb8c5a18948db87dc817f1174216853c803301147d98045048a021c12385670006032c27d81290036478c0668a9115ce04bc18882390c6202fc2ce8123114608f43698679048a006c11f8209040a015413788e3013607fc48e84f119d233bc0dd8018819713dc17640458006032c92588990b7604940438563226e08c4366853509ee0112065c38504ce0484092808709f604bc05e87b3024204942dd808709f6000c05c812f07920f1c8dc80d5228a08bc11b812d00060484092808723ea0c5c28c84fb24ba04540b1852302b20094065824f02862a5c4da828515d5032e04380030d9a1f7454b930101950566090808709f604540ac86cd0286273c14c813682b3068c49f828513c5050e09086cd235616ec09282672062021c00180b918524ac484885bd078e121a096cf772061049626f84d309b2133c15b91b8822b048436888a3010e13cc0a8812504b6045409541258242021c0a8800304820c6c1c2832907850486001889881c73c5407186190c1e3d82071c0e31ebd01de2a6807681a7034c8e9411b96262d3207ac4cb09f62052076cd6d1b6e200c64e40e38c263d8a06dd2f11381033e8bc84b70969031e08c84fb1049029627d82b480573c1c0158e0b268203ec06786fb052d028618082fd1e3636247898f171c1a3dcc67840939c22342c7a48f471e823dcc6d2408d8cf203d203cc213151d01de1b58575055a1652027c04b009e080c81c820a80c3000411240538b6e1ac2018c15d02c21cea016c5011b19009e27d812e804716ac2bf40018c66000200ccfb309561552000c00103c201e4016801900461e5c1259354804700040f081e3004609c414e802d20d200c403c8001005a009c0f081e51f66088c31d8639011a028449d8ca8804700b4000807903c6091c122823f20d21b2c0118031800200b40148079004e3ecc11185a7085e44b2011c00100f200b401984f5025e045c0da852b1f6611bc0f18223004600c4026814480632a8c99f808311620c62016c00103c2078c03c8223003200b40a9803104e209140944031849604a2016c0f3056100063158000804f3ecc988805280170a7438e40018c7218ec03c8fb304460004005850b006611bc36583ad00a602341c58d130ebe33a429f8d0d02b2233c1d7814516760c7c5b8400b80f2000431c863b02ba088c00c80ef0016035403b88fc80173ecc0058c0f0dad002e3a78a191f660f3c005802d004e06fc0188083028900c62258b0503923d3a013cfb30ad609340c39315057d002e3a78fb31b5a369c6d58549075e0d9c018814506622a8c3b2856b049a091c37e8555030e009c6cb40018c7218ec03c8fb300020e2c029822300c21b5a000c22300f218ec03080a502ba002c06880d5012600042d340a587560062000c07902ba0eb403b8000812721042864077822619fa005c22300c2002c0fa82a3030d002e85a8061044601e431d800b02ba0eac07782330dae0eb427a85a7025e171c26e83ef0bfa21040b48544801718ec03c82230ad60944123824d00160eac36b83ad09ea169c09784dd07de0fac0f7909280c3018403c8fb3003219e414e80c70c7601cc0498fc680c301e47d980190cf20a7406382230d9618ec052806103d607a403b40c78c7218ec87b819d071501de93b8076814b088c00c829d0cf21b2c31c863b00f20294438831d21ee11e40f783f100c102962b58247055209dc079815281433d4c1538fc68127088c0d382c707560982046c0330a16023445d80671386297c0218a68811b00cc28581ab0aa2250403389d300862a7a03cc0790d9601e40cc8029075a00cc111808d0356154409283fd1776288402189a8811b049403c8199005207941d680330a16088c31988bb076e02341fe89fd00862d6a046cb49011627ea03cc12d022606640f290f3003101de1f781530be1006600c83ad00ed)))) (q (q (q (ReplayFast.packedGroup 6 0x76c38d804e811300ac03680710542021c3668077021207e47d981f700b61b3c0278b0d07e101de043806d00e23ecc3678b0d06fa01e2036c02b00e20a847d9815d006e4c5429485670ad61ce40c786cf0d9a00640028165210a48641e9930502324ecc7c18073105245fc03b806d0112093c09b89cf20262a72044c21b0b9a0efc77e8f1704be28f203bc077050a1e6c109849080ef04dc11d8172805701c40c786cf000a00ac15d4071824a054436980a1011200140c780bf014a01dc000807080ef0b747c281af02bd01c60c78089000a02fc052816b0ace04940718fb3027e052c03883831f66033439c80e710ea21b4155937f08224e141434071831e022400280bf014a05ac2b085670a520494071814b054a182403b810900ba006406680c3042601c203bd30503361ce4109807681cf04644d88bd681c70014093801903420c2c12b40bf811200141238251031e068203bc0770939029601d801904ad02260a8812480fb0f047d881bc80e31ce424e807d0112077403840898a92064475a816f1f7e1a1439e87a5120901f60be83271dfa3cbc78b825f0d6a2594575887f13c501c66ca8d910d66361a00cc02b048e08fc1228005045e000c0c78019037a1ce415b807116c604bc54884fb2006073c23d81450822020c03c81b10c6e17540b88a2715ca0b8c5e34077835200fa038c02b0da5013e21a80708057091c12280050006006436681bd056e3ecc65881cf025e13ec036401b865208e2002c0030056013c2b3808709f6172428a8fb305524c5492e801b15ce08e41fa80a1031e006431880bf0f06192c369869700ee066c00287d3222e2a6486d89cc800b253c002892c80ef13ec92e88510b522b640028930809f0e14001802b010e08e400d80cb0142006412a402b814200aa01fc15919f100ae01f807700062264092818f02963ecc027807d0d9a022405288c30a5605ac01d802b0212273c52b92fb1539029644c8fb3037a3ec42e081fd2072038c004816b0a52158430383e9014902260de8fb103f207dc07380e280fb000c44c818f024a06f40278fb30296069c7d8873900ee00fc369807d01da0f4c0808089021207e40c0805b07e618f40b5843100120cfc0da93a50359013e01b806f1f06013a044cc0925c20222076c1250296138c27d84f9024e03d41c1864b0a223e64076407d8da622647d9807d09c613ec27c8127070614443d487b50dee05a41388247039e051425f8083082201e4314820b010a197c60489cb155e294a0b4c6d3020222640de8fb30e7207dc47181b3274a15ac67e81b480fb1b4c44c8fb3037a3ec401883d3020205a431e807d048a09c49de909311c60fcc1c6843080fb1b4c0de8fb111323ecc1e98101025e01f40da852b0a7206740fb81bf0f064ef40c241bf913206f4097807d036a14ac98a8fb11f660f4c39c824710de06ce0e78145097e020c330876b0426074c0b88420833b22640de812f00fa06d429593151f623ecc1e982710212091c4378421039e425c4e5416983f240e41388011001209142ed410191323ecc0de85610c6e05ac03c8009007606d49a283ff067e1cc49d281ce81eb138c27c83830a221eac27d80f7271a05145528b1b202627aa076c1cf028a212c208808300f218dc2ea938b02e22caa03bc00300ee004400381bd11324c640da407180e201e203bc609007e000c0de88991f623ecc0c78077262a05ac004803b036a40e4015853b0da62c3427d8056814b168c0528b0c80572c9c34b802a80ef22647d981bd1f621824295856102d206d4037807b01c60fd407381f900ee05f43db86190345039e07a899880ef082c08485e700ee07440e980ec80ef12740ce81dd19f24ad475d80771e41038e03c8627061d01e603c80e317ee36a2071c1dd100901e60be8f2503a236ea01fc125000622640df80e7049e04040c780e30296000c0e182a108b607147d881a704d606cc33c8845007600fc0e78078837f039c1278101031e038c0a5800303860a8422d81c51f6206d40d3800904d619e47d9816b00f21f2c3fa81ce834f063c0d381bf0361038e00180e7049e04040e182a1038a197412382510296093c0e1818f0d2e1a640e380e30a7609ac1389191262a3ecc0fb9267163a03d440d41c7829607e481c8271003609ac2ef81bf034d071600181bc8387139c2e6817c82031a0436980e781ce0284092818f0d9a052c13581a715b20b2c5998b31155604044f841bf83ba074478b41b19b4a36240e98db281cf0bac0008899037a0a6c36681f320be039c5988bcd145a0b2c17081a7834e05f2073cfb10d9a417c0d882cb15b227c418684fb01ce0f4458f842b183506c614d81f320be05f42ea81a70e723f8c7d881b1143613ec7d983d283630b845d289b709f6039c1e88bb5085630720d3c7df03aa36920d1cdab03aa12720c8cd9703aa3bea0c7c311024906361d0910081b71d9c96e80da8103045c04041858cc6448c606417d812605f47ad818503fa06f20c2c093031905f60be8d1301263c340548dac82fb024c0c293111eb200dc786817d02d6151c9d98df703223b2c0c7872d0f4a01cc1b192e68323238c0c2417d812605f40c6cdf71e1a027c6d6417d831a344c0c88f0d02fa06f20c8c18d1a2607ac76581911e7606144868060831b23640c2c093113105f60c6817c8307) (ReplayFast.packedGroup 6 0x2cc474849901c61f1c09b4041804a01040a6811b013e033c16a868c819f027c0128041029a046c4b58d050f6a1d6c184828b1499027e16680248083009402081ab0236027c01280410356046c49a89e9093e0b54522409f859a0c12020c02500822c2c4f4808712d501060128ac90006009416382d5008a054c25784f50a0a213c50888370bde1d4c0738ff310564e2c2e684ed141205f4506804123ba168413240458006009404f80ed0089027e0128019035605345c48a13010e264a04ec1ab016500960018b47013a046c04f84f909f62cfc59d8f7b0f563fcc012827316890096001809d02362d1c04f84f909f62cec5cc84e9004a033c57a8bdd156616bc0018b23086210f2067c003004a25ec04e811b168e027c27c8b3f1ef61eac3bb87a9201e1eb421d84fb16762e6426586a509fa4034559867301ca11cc03a877501cd027e001809d023625ec24f91f70f5a410c04f908114b9027e00180250226231c55980ef013e035433f409f80060274517408d813e2ff2012c003168e049408c89f9013a046c06784fb004a04ac061813f0006049408c89f9013a046c01284fb0256030c3ea88c708b6045459f897b202604d4559827d011904fe001809d02362d144599333167d033e0018b47013a04944fc811b1676221445c80cf0f562acc7f9813f168a16149998273167d04fe0018151024b000c4fc809d02362bd497d8b46813b000c0928b3b075a27e44bd813f00062d1c3528125167613bc4bd83ad13f203843658b430b96053c57a89d702be2acc15e91fd20d644cc26090430ef21fcc22d83bb076a1adc59f809d0892414a0afc00302a3231c3e3414f8006049459d8b47075a1ffc4fc413f80862d12092c003168e1a940198125075a27e409f87411062021424586d522662acc0a78af5155e1fcc22d800300662d0c1b28b3e827f000c0198b47024a0e741d689f912f613d428288c70bce180c302814b15ea0464395813f1f460d3c36a83e5167e10ec24c836f05122aca0a5d19f05c22f4a09fc003168e1a941d689f9010a44cc55981fd075504960018b4700060eb44fc80331686039c2f686eb0bed03ee165817c808b046c232810101f5003e08d845b008a4034092800f126a0b6c4ad811a801f04fc325800e827f34143d58ff3059a2062092cb81132a29e427484931fd61442022c11b008a26544468acc808b046c22d8045024a41144ec41258ce60b6409f9128808b046c0928044827f45dc249898e824b0b6417980e8808b046c4ac8d050f6a1d6c00082cd0f9a011208dc0030dae000c5a08991170e1a9408d84b3158d046e001812516122d0408d900d141d04965c380030d562d0416a8991024a413c5c2412580062d044c882d5027e283c0a58125158d052e0018b410d5612ca09fc003116e2d02092c00313222d0417b8073108629cc145829d1a05046e0018991170e04cc0a980e1042e0b6c16681391c720004127410980061b6400184f5029a1a1a083c0e7020e283c50a81ab14220b34110840904524d6a083c0030d12000c285893502a600044e280730e1e37ea080c00309f2036451740fba67a263a07ac0030db503b60d586d481cf039c5bb80ed075a282a076c003167a039c5bb898d16fa06ac0438b7881cf000c59e898d1a0a1ed43ad87cd14dd038e140835e80bf017c67740cd806e2262060cf0b1dfe066c0c9819f1d6a060c74240bf84b21a6c12940bd8c8e190c12c40a5859a0c7a050c36107a902262d080c080e3000c08d8411175d019682187550f99013e0278a4300ca01c405089bf08c20222050c003128628e403281371492021e07082db027101de2e5841320c101c600186d500cb000c0278a43147206ac524404f800628e403289bf009e250c24f80e10f9d01960018a3900e2019451b82f51492021c050813700ee17b451f809905d20e7414f8a3c81430004044c00314720b34022c2170089021e001807100ca28dc51c89431a0a1ea480782f5022629243578865020e1a0443188670bce45c4332846d0ce219bc03b8137000217fc300832f0a8a28fc2a3859b080e0f7c1cc913d059a085c7854077800628e4038845b1482088420d861e80e3000c51c868b0006291c99487b50eb649e451c4065800628e40328a4726521ed43ad81f50d9101960018a3908b629047bd87b50eb60cf4524404f800628e416d8a48808b38e40a68a43000628e44328943093e0194027845b148213947bd914d0f560b3c7f98071008a192c12386b90b922262022c04504b501c662e81130a12091409380bd01aa492c44c8d8700da23b42dd8cef0cc21384055809500f60e9c1e08f0880cb000c51c827d0d361a7c31f86bb1481013e0018509009e030c4a1849f18ba28e406c80d514821f142728f7b0c9645343d58255059e3e74227832b00da33bc470866100d2050451d806519c101b692693b301e22c82027c94318ba382c0278eff01f6094c12b8cef0d321a4401b8294809f000c027869b0545013e00182590546116c52080459f664d02015c5310a5d006600186d6800b1b64001c005008a0284001825304aa032c44c4005800600142b0816b00e20a843678697014900160158071009e1b347d98d21031e1b3c00c800502ca42141e9404f80da00ac03882a10d9a01dc08481f9011207dc043802b00e20a840c786cf0032)) (q (ReplayFast.packedGroup 6 0x26f409b867901da1c0c07f80c30346066c3e38053039e052c13483d91f8e00bc3f2829283474f3c2f3814b20aa014a076c1c3155e03b20cac1c326ea03b63e38052817703b40ca80ba81db02cc0d18195178a2a3c0f180ec834728940cac45b024901fe26d84dd00fe0b020c4c4db074606220bfc42f001d05f6214800e8087142c0e3894113ee010c59c412d892e04b40e881b91af502a61c5800f02fa05fc0548cf482ff0d9c1b68cf282fb0e2c0078f2319ee0da478f403f807e00820b1caef126105661638020807f00fc0ac816282d736d464d8db9071607c20a1c1432441055e211800e8277022c8459149046a1e2c17f86f7103904a601186cb17750306356879102fd011e7bd87b50eb61eac7f9821d09261a9493c82cd04fa1cfc2c680c10b92192c023412186ba176a054cf1d06d63c8a010c0930041029e1c6800e804304ec01080a70c6200141fa851d26b602a46a24021814e048428e8005037a19840fb812902fa04ec0538637004206540d1413b814e33bc64c813b039a06ec0be8cd119d218c469040ad8856003a010c0ad0c6218ec0be8157001e04ec31d863102fa068c1b5816b015200846d3416b80423c1a0abc17d034615243048363025215d42c987bf19d6055c09dccef03aa3262094ccdf1d6a02a46b540ad8002029e05388f51535029e6778d0f015a326202ac12900aa00d49d9813b014e01ec090405580aa04a4125876e80f718c4002405580aa21f40fd890080ab04a402a81bd0a2a492a02ac12901aa21f400e807b002e0d4c02a82450edd015643e8055131609c40eb87ea8277465408c811702522f8409d851502d64a040de41f58a360e220f9c38b15b6003a0f8c36b001d07be16a8f0483db41b488b41eb86ae003a067c5cd019d07a6256800e82eb00047cf4003800605d20f1c00305f50786001837a83b7000c8d841d98006224a0ebc0030431036e00180da83a7000c45d41cf800622d2031c00300c507260018438838f000c2fc40438006010a0e2c0031fa9070e00188d6837f000c46641b5800629920d9c00311a5054e00181528363000c5a941af8006297a0d6c003169106a600189fa834f000c5a841a580062ad20d0c003169d067e0018b4c833b000c5ad419b80062d620c9c00312fd06460018a60831f000c57c4185800627f20c1c003156d06060018b5682ef000c57d4173800626020b8c00316bd05be0018a6682d3000c4e14165800625f20afc003130505460018988829f000c580413f8006292a09cc003154104d60018af68263000c4b4412b80062bf2092c0030da9046e0018a04821f000c50041098006280a083c00313fd03ae00189e681cf000c50340d3800624ca065c00305f102fe0018b68817b000c5b240bb80062d8205cc00316d502860018b6680c3000c581405380062bfa014c0031575008e0118001005206f2011c62d0c66014c019842700c23fd431992c1001e16ec925801f1f7a2b6c278836b0045018603086330a2e028401481988143007421380330a0a159c01b81310bc606dc8b0861b0b71018631980610ace014a030c4270066178c8b08479221d014e014924a8023004426784d909a6137c00080531f66492c08c91b880a70004010cfb3113100460018fb300220f14030889880233ecc00880011852226405c83c8802300047d980e7249600744e4856509a2135c266803300222f843a682b9003206942ff80a1017e00f40658021017619dc069834a8023492c4e48011035e01ec02980bd249a02ba073c62d1391038e0018476819f0b340be40878716003a022c11f07c501061ce8025a3aa003e001804500822e2c007811b006626545b98025010e010c5c64087808201145c5800f0d96046a012c00f010e046a007c041001e2c3c067810f004a4e443e440cf808228540128041132a127c089800f161e42ac8fb8acd0f6a1bdc8798b23010a039c5d88a78801f038c01280cf001d01362f082cd0099038e02280411715033e022804117161b2c001803300822dcc4ca8b8d0086021e02083ad142901de16b8176808b010403b8acd004a0b340228a15075a046c274882305022652022c025008201dc0228acc80ef000c30486d9004a01040438b0f023223c430490c3132a2854070807702720b342e682cf02fa255c89b85dd06822e04052809f171901de3048041004a01dc5b940878082021c50a80030c12415c8c68911086e0422043c0250082088441e8994808b03ac16b81388083021c020804502324652007c00f0031011600180450daa000c0228041010e13d43438025019e041c092843307ae038c47388eb161628445b78aaf0592052c9ba87f30ce219bc1aa883a81c7041c092802501c627a450482d52079038e0718024824b009404e896b113a24d2083c4af008200948b980e7020e0494577809c824b009408380e385b603840128217027220f458540cf875a021e00186d9008b0004012804500820b3471c4045842e0092020c025042e01140438041013f0bc49bc87c6810f011422d8025010e046c04f80cf093e038c56281158d4a0b342b94087819e00940a6808718622762043c0cf004a021c04f40ed8516019c1a140cf804a225c4ac409f804a027c0d5814d013a284406791d9026d033e012809f035623a402087c70089027e0208045004a046c22d800f16fe) (ReplayFast.packedGroup 6 0x124209821f2342063c7e3815503d6032c01c819b0d3a2e0a065c15503d64ecc03783ed09aa1f92046c04d027e019c065802302ae01240aa858b011a01ac661408d808602b4046845b068902360658157008602b409a810b065a0232085c04d027e019c065815702aa147465f40cb80c202b409a813f031e032c0bf8049043e4682065c043015a1b2c0b640ad815a04ac019804909f60134065818f0f420e7420f81eb07d6107c1ce803303b618ba056c04d027e019c0498213015a05540e7841701d733d405bc0490c6200fa056c50b000a03ac04280430166013424f91f70f6a1bdc09f82130126019c09b80ad002246f40cd8087031e02ec203806f016e00dc28040eb808602cc026849f23ee1ed437b813f0426019c38580b50092101c09b80110392063a065c061055e022c1d680ea805705740b0802b07c101de03b83ad0256032c026849f021647da03bc0cb01d6013403080770df204aa03bc077024b1b2c02140cb80ee010c36581cc80ef032c03b8049009a088461889f7075a0732065c077009203ac06583ad0255032e065804c82171eb48219081027d01de024804d00ee04ac0e680cb89d215dc09f408d88b605da03bc049009a04cc12e81d700ee018483582270ef21f440c780cb02ae07ac0e282bd226612dc26080851f460fc409a85e7011a486a065c04d00ee04cc12e804303ae0184113818f20d61c0c06580e509461064825828326e2030c1a78c01038a05dc15e9133098202140858fa30269010e00c8125022a01241d680330356010a092c1150092053c00c850b075a00cc07580d702690456304812481f303fc35d40f389da4672039c033009101ae03584190a3a3f1a004c0730002002401b8be0812b012409b81c8809b01344bb8095025604c407c896d20de045449880ef8226009a026c979012a04ac22d8971026203bc7bd87a91262013402480f912da257410085e7010a2b7c4af896e81df0254095845b12e204c47bd87ab1fe607344aa897901e6044c24984e9053a03bc41080bf059a0e5c2c682cf0c960b9c3b84115812a04ac06180d9116625c207cc09502560a7c0984095809a04c404e8978809b04c43048095009a25b204ac0f902620254095897908b604544b840f9826202540e68955025603e44bb8b2320de24c204ac609024a116c04a80f9083e0e7427d8131079a43a42b281a1007202fa04ac0f9026225e430481eb032a41c42f3809503ea23042f44095832a0e744bc84fb026204ac0e6895502c602cc33c83cd032a07ac83885e7073a0fb42838821026205bc0a5897112ba24c436290c70129058e095819503d641c42f3897912ee499423440f992f213ec4b780f903ee058c0fd897101fe4b520fbc97912de17b4098840103ee04ac11087d90c42162c4a241f792de10044bc85ed03f204c207cc96f12f203e44b881fb03ee058e3048163024907ee2f68131025607342028aad12ba480c4aa808512621ea407985eb1641058e4bc813102fa44440a6816283ef25e42f68131080207dc09581f983ea0f9a0fbc40112f217b40988747257103e6195896f12f205bc5d583510802128407c41f582620b6c1d6893083e34c4c58d41e388b6294a0edc5b5012107660f583f103ab180402441cf89d210520e6c2cd039e073427c81132055073e09581cf111a24c20e7c1cf02561b748c98976839f116c0e6c1cd050209fc4a241cd825607344468970839b04ac10b863e83870004024412b82562ccc52a821d0d4a070c55587a712e5070e59986a50256295410e897300ce0a2c10889f1022603cc0c382cf164202140e781c3039a2c7a0e7ca5502561f344b941cd8eaa1d5c82186f301fa02d406183fd004e2c520c3c187060e118c40041c9831607ac0cd40b98172066a0e1c2db164627c20ddc0b303d6003a024c04903730eb4002410b89de042a0adc49502b501ce33c8072809b0ea4026418d89f60632051c4eb0145068e2b481b083430d8c1a5400f871e003a0cdc387001d065620e800e83171094007416f866e003a0a5c33b001d04de2cf800e8213166400740ff8952003a05dc35b001d02e61ac800e816712c4007407381e620e2029cd05093e0394140870c8093012402980b3024a01cc09b829d059a085c4e7822905163bfa039c0490212014c05980bb09320a0405c8067139d01260848053000a02cc05d8499009204dc03984ad024a031614e86a505b6038416680bf01d201743aa855f2086192c07f80c3018901ce0298073017d042602980b3017628cc08480e1124a12640c58217017e2cdc02e87c7026e0a0416b83748213248c0528bce81db017405fc2cd004102e697b80e52225014e00280b301761264223850b09ea070c08480b901c205bc0338053034202fc25681db137a04dc33c829d01da1c0c3bc80ff018615ec03a819b26560d5c3f086970b32096c0c490031f1e23640fa40bf80a60684002850b0392003c05d80b3021205bc05c849903b626f409b819501da11b43b6902680a705bc00280b30212038405c80bb00a6003c0a5938f017d052e0598499137a04dc00780e100ce1a9427684af032a03b4236876d0dde1c0c3f990872096052c0cd862f0b921adc325844b06e621c20a5c00f011607649c490e680a7001405d80b3021203840b7806709da02e40e18499087614142568429024a))) (q (q (ReplayFast.packedGroup 6 0x38c08580190086030200fc027001a000400e8011007e002c054807300d645a42e0801f003200c444c402780020074008803f001602a400684fb00e6009c1e591690e760e7c00f8019006300fc00080c525e602cc0cd848900a20d7435682df0111007e0398001003d009e00e8011007e000400580a9254e0074091401f80860062006c001003a004401f800b01520054006806e801700740398001042e002c0ae8161006206cc088807d082e101c02081be8017085c27d801d002201cc01f80010016021c0f981d10596015c07e801f082e100c0c0401f800200fc0b5400b803e000400e801125e6002c025809b0226009c9d9800b8002007400892f309f601cc1e68ae7157a17c401a82cb0016054a024c0370059009e01a8026803f000400e801109f60e741e6401d843600fc000806d00920074925801f023e159c3088d93262a02ac67d401d800213ec0368049083200fc09585bb0aca023c04892f30fe22b9c06280350be203d400e801300a2045c0538152803b13ec00e812080db00fc000806c807f024c04b803f015e0434000924b1f66479a01fc03f000206f407a8626807f00fc04bc011021100fe09b80c7015e106400083cf02de0e04049821b0002226401f8097015607f46c8860d1b25031e07481390ab6046408e8093036e193c0634139812606f209bc0010436024c6318c61026e04440a1815d0ac2046408e80c6826f024c0008079015f156c09540a783d2066a047c609015d012630480a68017023c0054009854a002402440dd81ba0122077c0ef009103a630480e880ff01fc00541358f86002a019c03300910306060800a82671f1c0054047808e0122094c129009104c60ba8048825f0a9456c40c7818e002a04fc09f001500460088048808b0114005412b8c123f0202cc0590091049e67f800a824b06ac02441238332012208fc6090245047630491aa81b70a9406d41198c12228a08bc81300150436304903081231824048410b854a08e2084cf7700910416806800a81fb01243a1800a81f74ccc00540f5854a3ec2071c5d70091037e365804881ab18cc02440818c62012203ec625009101ee2ec804880af046400540058c12001200dc2f10015000604984fb0036015c03d91f5025e020400883d300fa054c17a80008103015c002407b8126006c44c8fb3211d015e049801b113213ec0be807b09ba423c02b856d034214743f3407b8a3a47d200dc63109f6024c00e807b0a3a465493f8081022e006c2a18be10246081a040c081004103462e680fa815f40c49ae8086814f00b4690812c811f0bd408f886b105101b61e78fb301bd010e059804280bf1e5c005403d8316012201dc05f19f1005e31d8048800705fc024400180020264000803d002e0eb4001803b0c7606e201dc1e724ed000e0b0889900761eec001811c807b0004068848b013206e4312863107e1005e1d680d101aa0004047874902ba06640024001802e00040dc4017802e492c0de8567007a034424181130a1201540938d1c802f0344078801701260eb401e80d1091611f4053803500d9029e05788db086a18c431b88991f66029a040c2cb001500f6068848d0916120c23e81130a12038c0a3814d0126007407e803d105e063404085c3002203d49ae8303113103f608980e3028e053427d80fd23b601ec97940fd8126007406880f106b903a60ae853707c1038e068814102f5034659080d501a203a406880d51642038c59081e501fa2c841f0853717c903f60ae8be481df04dc0c581ba81d30004071c01d17c9037e192879d07f60702007c087001e400c440402380460122064c0c90d6d03761d681ab1442035c0944033806606b40d58b96818b11f4245819a8173103420b819e815b01240008054811b13d40f4851e80ef08bc005406b8a7618f4024406180f2154c096404d826e0122021c1090171002e00580ed00c1002e03b800b009e01ac82b806100d6002c0218a5b095e01dc027804d1382078c24c80c480d7002c02680610256127c8fb87b50eb601ac4e092dd01d101ae005804300ee013c14e867900d6293c07780d503bd01ae095829f00c1002e030821d009a0a2c03b804308b602b409584af00162aa406f814d0119002e056812b008612bc030804d051601dc24c800b156202340a689f701c20412005c0ad02560eb4030804d0516002c061810d01f9002e0268061051602b40958125009208741a1804300ee2754352818701c612bc04687db01ba002c0aa806a81bb013424c806101ba041608681048017010c03b89d5053a12bc33c857b059e21240308197001605e40858bfd03e205f414980be8217212403b89d50086179c2f689ed02ae07ac0c483ea81c7018410e804d05161d6c83b40df809a2cb41a189ee815b037c05687b481bf341402640ad809a018405680cb0822101c089828b00ee1bb407e80c3025e13ec5528b231621032e24f821d0516445c0f687ad0f6a0b3c82186f710f2037c06e8466815b142c021845b009a01841458153015a0a74046888302aa02ca056c077009a2aa439489d4811b038c1458679053a220c60b808c80c302b409a804d00c204ac09f8067019602b404181348197084c21f408d8fca47c4037402f82aa032c0f58035005e123a030c0ad026a013409f8067008601dc09c86790a0a12bc030808d0d96) (ReplayFast.packedGroup 6 0x24001819f0016192c003808309de175400780bd002200540098071030249cc1ca86a70fc603247be86a3008a00a200ac0010012000c0cf85d50106002c3258c1f020205c2009c0090006003c008803d0061003e004800308b605c400780010012000c0cf85d50016192c0418c1f000e126427786b701e61ff41958773003a01d40c0400f8d4a0282005c0030032002c01280128017000c00a80090052001c0da8067004205c400583770179002e00080250126000c00a8009036a0084059804d00160fd4038800f003a08ac098400b800200540048003036a084c049819f010617540108023004e01240058f24804f024c0408d90804700540048003036a084c049800700ce008a012c001002a002400181b50426024c003806701720554011ccf5010200ea010c0070046008403480f88047000427c827d0ab9008606c800109f200240018015033e001c22f8fb5065603fc05c83710efa0ee200ac015003f05540e18001000e01a40018009017203ac0008003001202e400380690042072c05b8cd2802f070c001808521ea054c02a4015800e127c27485110f52005400b80010012000c0388411001a06c40d2809920d606a200bc001002a001c24f800909d214443d69043002e006e0d29081035d005e00a8007093e002427485110f561ddc78c807507720e4c19580170306075401e8024802f001c2078009003600740c840158036004e059804d10e1003601e81d88013000c0808009000e22340008009001a001c1408003002600540a286bf1781005610b80070932039414080ed06e9004e00182d91531003600380e50006019c10e805318622f0424c806510f1002600085d3001a001c0018009009e0a2c033801515d62b545ff801313c500560008009009e000c04982cd002e2b5c0a2804715a100261668001001a001c00480151a0a1ed43ad8023002e2a0200ac0010006005c5d140098002174c0038015003e34143da875b0012008e25c8006801300040038499053a34143d58f9d0f2a027c35482d30012036c33389c68013027c00480be803f0a74003801f051608740e18efe803f00040018a7d002f085c04980831b0d00560008003028a005400b8bc10672288a00bc001053e051200ac001028a0a7c000829d0cf204d435481450006007c5e04013800e014c20880cb009d0036340801a800f001c00d400ba782002a003c027004600fc0aa80b3009a001c0378039006e00d400e8033001a004c0cd8017002a19cc016829d0386016c09e804e805b00042bd80d500c1005e01f800700de070c0664015804600fc0aa800700de00e400e803308b601740268013018a00b2009c03f000e01bc0e1808101990036011803f000e01bc22d815500720074019805d091a199401640078002116c01f81550166009c011800d0a12001c009801501e2012c59082cf002e00f4286802f0bce1994363880b205a22e4177401780020034078803f00962c84167845b004e008c01985130f52403c00b86652235005e0008023006600fc028800d01e2001c22d8155009a02cc284848f002e002c638822b069a19741a34017801a03c401f815501660144284848f002e070c20580811131005e01f815501660134350865d0102005c98a8898807f02fc000802302ca22e43d58777007e03bc03a8192807f0004011816511721eac3bb841108b605cc19683b8806700042088407132d00c60f58058805b0004011800d022600b41678149010a144c3da86f7016a02c410b808302c900b6013802315ba1ea4807911a804f054400089a1053e008e00189b70002000c01389611336008c0af40278006006c00689b702be009c0e1894f043a04140af812f03dd009e17b800c80471a9424d401f85aa199a00dc0030031003600181530159000e000850b075a037c00181d3013a2502001c027001a0ff4001400d8002037c00d8027038e04940d38003001a06bc33484a501c2022c27f829121663e2438184bd201e1e641ed915e801b000406f81c7024a019c0d740038386000c006401b8002037c1d6801b0352007c50e401b875a006c073801b0046009c1fe86a509de0e542ea80830191008e06f83ad264e018a00dc0ed024a0eb406f8a3510be006c0528a28803704941d680df146a0a3c993915113ca006c08187fd0ff2059c3bd846a8037000402b80230a0a006c03f85bf0d461a0a013c001075a008c2858027030a037450b40278002037c011850b004e067406e8b94804f008c28580d70065007e09281a28007000c00f8125075a008c510801f024a000c285802d01ae04a2001c001003e04941d68031143e007c013801f0062049400183f5075a005c51480a326b60b3400f402781b2009a018c00306a2007c09283f5011600b4828813b0f161bdc3708952805b000400f812501be071a00fc00100060eb4011801f035206b40b2839b01be069a00fc3ad0046142c00f818501ae037c0ce401f81be0eb4001802d2116034c25184f50236007c253845702d100b63c2877700e9009e00084a709ea017c22c92350692056200fc0010352041c275832d02b6018c2264011821e0004008819e803b02cc04a401181ae02f2006c001025a00b492080788017055403780bb033500060498001003a004401f800b001a0554054400d801a000400e801125e601cc013801f00f6)) (q (ReplayFast.packedGroup 3 0x3dc000800f000e127c8fb87a91f5e002400a82cf0cf6226c0428013035a007c00640158002003c003849f23ee1eac005864b002a00040078007093e47dc3d69043000600440a9800b0c9600243e280c318b2049c03b8013003500569c6814480230004003800f093e002400184e90a221eac00881e10016192c93981ae80230004003800f093e002427485110f561eb48219081002a00440d240158002001c033800f093e002427485110f563fcc005864b002606c440c86a50d6e00040048007001e127c00184e90a221ed437b8b23002e01c40ee80b08027001c007849f09d214443d580118016192c9c6400f8002) (q (ReplayFast.packedGroup 2 0x104c01589a301a2045400481330349002600180010826106c0cf816508320fd408a845b028a1264046814d035206c44de81ae800f000400189a3019d000e003800b0c96003c24f80f70012000c008815301f50026000800f000e127c8fb87ab0022002c3258009001a4e340d4400d801e001c24f800b0c96) (ReplayFast.packedGroup 1 0x1c0028001001600240499360800300044d180028017086c00140098b9a000a002c0050005001e00380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29215 : (runProg 6 (evenMask 217) (s29215,get4 s29215 0) p29215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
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
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h70 h76 h78 h84 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1194 87),Z5272,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,Z6120,Z2055,Z2055⟩,⟨(R u87 Z2823 87),Z7165,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4312 u84 84) u127 127),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1419,(R Z5394 u84 84),Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z6666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3052,Z7419,Z3052,Z3052⟩⟩,⟨⟨(R Z588 u16 16),(R Z4646 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1636,Z5714,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6839 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3420,Z7647,Z3420,Z3420⟩⟩,⟨⟨(R Z986 u84 84),(R Z5015 u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R Z5806 u127 127),Z1879,Z1879⟩,⟨Z2626,(R Z6969 u70 70),Z2626,Z2626⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4078 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R Z5297 u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2078,(R Z6284 u16 16),Z2078,Z2078⟩,⟨(R Z2865 u64 64),(R Z7299 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4512 u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1452 90),Z5653,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2250 43),(R Z6732 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3102,(R Z7457 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u109 Z663 109),Z4712,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5734,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),Z6872,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,Z7669,Z3495,Z3495⟩⟩,⟨⟨Z1005,(R (R Z5035 u76 76) u127 127),Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z5828,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2675,(R Z6997 u70 70),Z2675,Z2675⟩,Z3735⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4120 u76 76) u127 127),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1336 90),(R Z5357 u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6404,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2916,(R Z7345 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z455,(R Z4550 u127 127),Z455,Z455⟩,⟨(R Z1516 u94 94),(R Z5671 u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6773 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),Z7526,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4936 u76 76) u127 127),Z755,Z755⟩,⟨Z1774,Z5756,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3575,(R Z7769 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5197 u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1972,(R Z5856 u127 127),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7032 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4252 u127 127),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1362,(R Z5375 u84 84),Z1362,Z1362⟩,⟨(R u43 Z2212 43),Z6470,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2992 90),(R Z7384 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4596,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,Z5693,Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,Z7576,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4997 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),Z5775,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z6942 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,Z7809,Z3633,Z3633⟩⟩,⟨⟨(R u87 Z1175 87),Z5254,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,(R (R Z6040 u16 16) u70 70),Z2018,Z2018⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7098 u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1198 87),Z5277,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2059 8),Z6160,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,(R Z7218 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z305 8),Z4484,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1423,(R Z5400 u84 84),Z1423,Z1423⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u64 64),Z7429,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨(R (R Z1651 u16 16) u64 64),Z5720,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6844,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3436,(R Z7654 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z993,(R (R Z5020 u76 76) u127 127),Z993,Z993⟩,⟨Z1885,Z5811,Z1885,Z1885⟩,⟨Z2646,(R Z6974 u70 70),Z2646,Z2646⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1275 u26 26),(R Z5302 u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2086,Z6304,Z2086,Z2086⟩,⟨(R u128 Z2874 128),(R Z7304 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u8 Z365 8),Z4520,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1468,Z5657,Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R Z6739 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7474,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z4720 u127 127),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5739,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6889 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3503,Z7678,Z3503,Z3503⟩⟩,⟨⟨Z1009,(R (R Z5041 u76 76) u127 127),Z1009,Z1009⟩,⟨Z1943,(R Z5834 u127 127),Z1943,Z1943⟩,⟨(R Z2679 u84 84),(R (R Z7003 u70 70) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4210,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1343 90),(R (R Z5362 u84 84) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2169,(R Z6416 u94 94),Z2169,Z2169⟩,⟨Z2942,(R Z7358 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4556,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u62 Z1523 62),Z5676,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2314 109),Z6779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R Z7534 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z776,(R (R Z4943 u76 76) u84 84),Z776,Z776⟩,⟨Z1780,Z5761,Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z6925 u16 16) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3585,(R Z7774 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u22 Z1105 22),(R Z5201 u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1986,Z5863,Z1986,Z1986⟩,⟨Z2734,(R Z7060 u16 16),Z2734,Z2734⟩,Z3820⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4268 u84 84),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1385,(R Z5379 u84 84),Z1385,Z1385⟩,⟨(R u43 Z2218 43),Z6518,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3005 43),(R Z7395 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4606,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1601,Z5698,Z1601,Z1601⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6809 u94 94),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3326,(R Z7597 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z929 90),(R Z5002 u76 76),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1850,Z5783,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6949 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,Z7837,Z3641,Z3641⟩⟩,⟨⟨(R u87 Z1179 87),Z5259,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2028,(R Z6050 u70 70),Z2028,Z2028⟩,⟨Z2790,Z7114,Z2790,Z2790⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1212 22),Z5281,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2064 8),(R Z6242 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2846,(R Z7257 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),Z4497,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1433,(R Z5405 u84 84),Z1433,Z1433⟩,⟨Z2242,(R Z6716 u70 70),Z2242,Z2242⟩,⟨(R u128 Z3079 128),(R Z7444 u94 94),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u45 Z638 45),Z4680,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u128 Z1661 128),Z5725,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6851 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,(R Z7658 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z997,(R Z5024 u76 76),Z997,Z997⟩,⟨Z1889,Z5818,Z1889,Z1889⟩,⟨Z2650,(R Z6978 u70 70),Z2650,Z2650⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4100 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1283 90),Z5307,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u72 72),Z6332,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2880 128),(R Z7316 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4528,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1503,(R Z5662 u127 127),Z1503,Z1503⟩,⟨(R u107 Z2276 107),Z6758,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3153 u126 126) u127 127),Z7484,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R Z4926 u76 76),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1754,Z5744,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6901 u16 16) u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,Z7693,Z3521,Z3521⟩⟩,⟨⟨(R u87 Z1083 87),(R (R Z5046 u76 76) u127 127),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,(R Z5842 u127 127),Z1956,Z1956⟩,⟨(R u49 Z2693 49),(R (R Z7007 u70 70) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4220,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1353 90),(R Z5366 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,Z6428,Z2178,Z2178⟩,⟨(R u62 Z2957 62),(R (R Z7364 u16 16) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4568,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,Z5682,Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z6784 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3310 128),Z7567,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4949 u76 76) u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u43 Z1789 43),Z5765,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R Z6932 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,(R Z7782 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u22 Z1109 22),(R Z5205 u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1993 u70 70),(R Z5965 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u62 Z2751 62),(R Z7066 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4280 u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1407,(R Z5384 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R Z6578 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),(R Z7402 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4617 u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1609 87),(R Z5704 u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2356 109),Z6821,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3393,(R Z7601 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z958 u23 23),(R Z5006 u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1859,Z5793,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6960 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3654⟩,⟨⟨(R u87 Z1183 87),Z5263,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,(R Z6058 u70 70),Z2047,Z2047⟩,⟨Z2804,(R Z7138 u94 94),Z2804,Z2804⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4074 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1216 22),Z5286,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2068 8),(R Z6256 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2853,(R Z7294 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z346 87),Z4501,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1439 u26 26),(R (R Z5411 u84 84) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2246 43),(R (R Z6722 u70 70) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u128 Z3090 128),(R Z7453 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4696,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u128 Z1671 128),Z5729,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2478 128),Z6863,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3467,Z7664,Z3467,Z3467⟩⟩,⟨⟨Z1001,(R Z5030 u76 76),Z1001,Z1001⟩,⟨(R u45 Z1904 45),Z5823,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2662,(R (R Z6992 u70 70) u94 94),Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4112 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1292,(R Z5353 u84 84),Z1292,Z1292⟩,⟨(R Z2101 u72 72),(R Z6366 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2884 128),(R (R Z7334 u16 16) u94 94),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4538,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z5666,Z1510,Z1510⟩,⟨(R u45 Z2306 45),(R Z6769 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u62 Z3180 62) u64 64),Z7507,(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4931 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,(R Z5751 u127 127),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z6913 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3557,(R Z7736 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u22 Z1097 22),(R Z5051 u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1966,(R Z5849 u127 127),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z7022 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5370 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2203,Z6440,Z2203,Z2203⟩,⟨(R u90 Z2982 90),(R Z7373 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4576,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1579,Z5687,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z6791,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R (R Z3314 u126 126) u127 127) 128),Z7571,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4993 u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5770,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R (R Z6937 u70 70) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3618,(R Z7787 u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u22 Z1113 22),Z5249,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1999,Z5978,Z1999,Z1999⟩,⟨Z2772,(R Z7073 u94 94),Z2772,Z2772⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4296 u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1411,(R (R Z5389 u84 84) u127 127),Z1411,Z1411⟩,⟨(R u107 Z2228 107),(R Z6592 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3035 107),Z7411,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z573,Z4628,Z573,Z573⟩,⟨(R Z1621 u127 127),Z5710,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6825,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3412,Z7623,Z3412,Z3412⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5011 u76 76) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1867,Z5798,Z1867,Z1867⟩,⟨(R u49 Z2588 49),(R Z6964 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩,⟨⟨(R u87 Z1187 87),Z5268,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(R Z6086 u70 70),Z2051,Z2051⟩,⟨Z2816,Z7159,Z2816,Z2816⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1195 87),Z5273,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2056 8),(R Z6136 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2829 87),(R (R Z7179 u16 16) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z4472,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1420,(R (R Z5396 u84 84) u127 127),Z1420,Z1420⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,Z7424,Z3061,Z3061⟩⟩,⟨⟨Z589,(R Z4648 u127 127),Z589,Z589⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5716 u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6840,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,Z7648,Z3432,Z3432⟩⟩,⟨⟨Z990,(R Z5016 u76 76),Z990,Z990⟩,⟨Z1880,Z5807,Z1880,Z1880⟩,⟨Z2628,(R Z6971 u70 70),Z2628,Z2628⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R Z4079 u76 76),Z35,Z35⟩,⟨(R u87 Z1236 87),Z5298,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2080,Z6296,Z2080,Z2080⟩,⟨(R Z2866 u64 64),(R Z7301 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z359 8),Z4516,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5654,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2251 43),Z6733,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3105,(R Z7458 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z664 109),(R Z4717 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5735,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z6874,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3496,Z7673,Z3496,Z3496⟩⟩,⟨⟨Z1006,(R Z5037 u76 76),Z1006,Z1006⟩,⟨(R u109 Z1930 109),Z5829,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u84 84),(R Z6999 u70 70),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4192 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1337 90),(R Z5358 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7349 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z459,(R Z4551 u127 127),Z459,Z459⟩,⟨(R Z1517 u94 94),Z5672,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),(R Z6774 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),Z7527,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4940 u76 76) u84 84),Z772,Z772⟩,⟨Z1775,Z5757,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R (R Z6922 u16 16) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3578,(R Z7770 u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u22 Z1102 22),(R Z5198 u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1975,Z5857,Z1975,Z1975⟩,⟨(R u113 Z2725 113),(R Z7053 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4265 u84 84),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1365,(R Z5376 u84 84),Z1365,Z1365⟩,⟨(R u43 Z2213 43),Z6472,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2993 u126 126),(R Z7388 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4600,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1591,Z5694,Z1591,Z1591⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨Z3321,(R Z7579 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4998 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5778 u127 127),Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6943 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3635,Z7812,Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1176 87),Z5255,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2020,(R Z6042 u70 70),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),Z7103,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1199 87),Z5278,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,Z6182,Z2060,Z2060⟩,⟨Z2841,(R Z7229 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z309 8),Z4488,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1430,(R (R Z5402 u84 84) u127 127),Z1430,Z1430⟩,⟨(R u107 Z2239 107),Z6694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u64 64),Z7430,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 Z631 45),Z4664,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1657,Z5721,Z1657,Z1657⟩,⟨Z2435,(R Z6848 u94 94),Z2435,Z2435⟩,⟨Z3437,(R Z7655 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z994,(R Z5021 u76 76),Z994,Z994⟩,⟨Z1886,(R Z5813 u127 127),Z1886,Z1886⟩,⟨Z2647,(R Z6975 u70 70),Z2647,Z2647⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4088 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1276 u26 26),Z5303,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2087,Z6310,Z2087,Z2087⟩,⟨(R u128 Z2875 128),(R Z7310 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u8 Z366 8),Z4524,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1471,Z5658,Z1471,Z1471⟩,⟨(R u107 Z2271 107),Z6744,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3121 45),Z7475,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z4728 u127 127),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1731,Z5740,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,Z7679,Z3505,Z3505⟩⟩,⟨⟨Z1042,(R Z5042 u76 76),Z1042,Z1042⟩,⟨Z1946,(R Z5836 u127 127),Z1946,Z1946⟩,⟨(R Z2680 u84 84),(R (R Z7004 u70 70) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4212,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1347 90),(R Z5363 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,Z6418,Z2175,Z2175⟩,⟨Z2946,(R Z7360 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4560,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u62 (R u22 Z1528 22) 62),Z5677,(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u109 Z2315 109),Z6780,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3307 128),(R Z7535 u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4944 u76 76) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1781,Z5762,Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3586,(R Z7776 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u22 Z1106 22),(R Z5202 u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1990,(R Z5865 u127 127),Z1990,Z1990⟩,⟨(R u62 Z2748 62),(R Z7062 u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4270 u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1386,(R (R Z5381 u84 84) u127 127),Z1386,Z1386⟩,⟨(R u43 Z2221 43),(R Z6534 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3007 43),Z7398,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4607,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),Z5699,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),Z6812,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3327,(R Z7598 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5003 u76 76),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1853,(R Z5785 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,Z7843,Z3649,Z3649⟩⟩,⟨⟨(R u87 Z1180 87),Z5260,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,(R Z6052 u70 70),Z2043,Z2043⟩,⟨Z2793,(R Z7128 u94 94),Z2793,Z2793⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5282,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2065 8),(R Z6244 u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2847,(R Z7259 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),Z4498,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1434 u26 26),(R (R Z5407 u84 84) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6718 u70 70),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 Z3083 128),Z7447,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4684,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1668,Z5726,Z1668,Z1668⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6852 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,Z7660,Z3463,Z3463⟩⟩,⟨⟨Z998,(R Z5026 u76 76),Z998,Z998⟩,⟨Z1890,Z5819,Z1890,Z1890⟩,⟨Z2651,(R Z6979 u70 70),Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4104 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1284 90),(R Z5309 u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2098 u72 72),Z6334,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2881 128),(R Z7320 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4529,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1506,Z5663,Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R Z6764 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 Z3176 62),Z7502,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z724,(R Z4927 u76 76),Z724,Z724⟩,⟨Z1755,(R Z5746 u127 127),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6904 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,(R Z7733 u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u87 Z1084 87),(R Z5047 u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1962,Z5843,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R Z7012 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4224,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5367 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2200,Z6430,Z2200,Z2200⟩,⟨(R u62 Z2958 62),(R (R Z7366 u16 16) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u78 Z492 78),Z4570,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,Z5683,Z1575,Z1575⟩,⟨(R u109 Z2321 109),Z6787,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),Z7568,(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z4951 u76 76) u84 84) u127 127),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u43 Z1802 43),(R Z5767 u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),(R Z6933 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R Z7783 u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z5207 u84 84) u127 127),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1994 u70 70),(R Z5968 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u62 (R u22 Z2752 22) 62),Z7068,(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4284 u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1408,(R Z5385 u84 84),Z1408,Z1408⟩,⟨(R u43 Z2225 43),(R Z6580 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7405,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4620 u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R Z5706 u127 127),Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z6822,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3395,(R Z7603 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z959 u23 23),(R Z5007 u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1861,(R Z5795 u127 127),Z1861,Z1861⟩,⟨(R u49 Z2578 49),(R Z6961 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩,⟨⟨(R u87 Z1184 87),Z5264,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,(R Z6062 u70 70),Z2048,Z2048⟩,⟨(R Z2809 u23 23),(R Z7139 u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4075 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5287,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2069 8),(R (R Z6260 u16 16) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2856,(R Z7295 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z348 u72 72),Z4503,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1440 90),(R Z5412 u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2247 43),(R Z6725 u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u128 Z3091 128),(R Z7454 u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4700,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1672 u94 94),(R Z5731 u127 127),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u128 Z2480 128),Z6869,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩,⟨⟨Z1002,(R Z5031 u76 76),Z1002,Z1002⟩,⟨Z1913,Z5824,Z1913,Z1913⟩,⟨Z2665,(R Z6994 u70 70),Z2665,Z2665⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4117 u76 76) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1293,(R Z5354 u84 84),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6384,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2886 128),(R Z7335 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4540,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1513 u94 94),Z5667,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u62 Z3181 62) u64 64),Z7508,(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4932 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,Z5753,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3560,(R Z7737 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u22 Z1098 22),(R (R Z5053 u76 76) u127 127),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1967,(R Z5851 u127 127),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7023 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4240,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z5372 u84 84) u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2204,Z6442,Z2204,Z2204⟩,⟨Z2986,(R Z7375 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z505 90),Z4580,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1582,Z5689,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6794,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R Z3316 u126 126) 128),Z7572,(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4994 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5771,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6938 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R Z7791 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z1114 22),Z5251,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2002,(R Z5994 u94 94),Z2002,Z2002⟩,⟨(R Z2781 u126 126),Z7077,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4300 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R Z5391 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2229 107),(R Z6594 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7414 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,Z4632,Z579,Z579⟩,⟨Z1625,Z5711,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6826,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3413,(R Z7634 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u87 Z980 87),(R Z5012 u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,Z5799,Z1869,Z1869⟩,⟨(R u49 Z2591 49),(R Z6965 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3672⟩,⟨⟨(R u87 Z1188 87),Z5269,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(R Z6094 u70 70),Z2052,Z2052⟩,⟨(R u87 Z2817 87),Z7160,(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1196 87),Z5274,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2057,Z6148,Z2057,Z2057⟩,⟨(R u87 Z2832 87),(R Z7184 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z300,Z4476,Z300,Z300⟩,⟨Z1421,(R Z5398 u84 84),Z1421,Z1421⟩,⟨(R u107 Z2236 107),Z6676,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,(R Z7425 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z590 u16 16),Z4652,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5718,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6842,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R Z7652 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z991,(R Z5017 u76 76),Z991,Z991⟩,⟨Z1882,Z5808,Z1882,Z1882⟩,⟨Z2643,(R Z6972 u70 70),Z2643,Z2643⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),Z5299,(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨(R u128 Z2868 128),(R Z7302 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u8 Z360 8),Z4517,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1466,Z5655,Z1466,Z1466⟩,⟨(R u43 Z2252 43),Z6735,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7459 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4718 u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5737 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩,⟨⟨Z1007,(R Z5038 u76 76),Z1007,Z1007⟩,⟨(R u109 Z1931 109),(R Z5831 u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u84 84),(R (R Z7001 u70 70) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1341 90),(R Z5359 u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6410,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7353 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z463,(R Z4552 u127 127),Z463,Z463⟩,⟨Z1518,Z5674,Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R Z6775 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R Z7531 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4941 u76 76) u84 84),Z773,Z773⟩,⟨Z1778,Z5758,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R Z7771 u94 94),Z3581,Z3581⟩⟩,⟨⟨(R u22 Z1103 22),(R Z5199 u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,(R Z5859 u127 127),Z1981,Z1981⟩,⟨(R u113 Z2726 113),(R Z7056 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3800⟩⟩,⟨⟨⟨Z156,(R Z4266 u84 84),Z156,Z156⟩,⟨Z1371,(R Z5377 u84 84),Z1371,Z1371⟩,⟨(R u43 Z2214 43),Z6478,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7392 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z522 43),Z4604,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1599,Z5695,Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z6802,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3323,(R Z7588 u94 94),Z3323,Z3323⟩⟩,⟨⟨Z883,(R Z4999 u76 76),Z883,Z883⟩,⟨Z1840,Z5780,Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6944 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3637,Z7833,Z3637,Z3637⟩⟩,⟨⟨(R u87 Z1177 87),(R Z5257 u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,(R Z6044 u70 70),Z2021,Z2021⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7109 u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1200 87),Z5279,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2062 8),(R Z6236 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2843,Z7230,Z2843,Z2843⟩⟩,⟨⟨(R u87 Z340 87),Z4492,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1431,(R Z5403 u84 84),Z1431,Z1431⟩,⟨(R u107 Z2240 107),(R Z6713 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u64 64),Z7431,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4672 u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u128 Z1658 128),Z5722,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R Z2456 u64 64),(R Z6849 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3439,(R Z7656 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z995,(R Z5022 u76 76),Z995,Z995⟩,⟨Z1887,(R Z5815 u127 127),Z1887,Z1887⟩,⟨Z2648,(R Z6976 u70 70),Z2648,Z2648⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1279 u26 26),Z5304,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2089,(R Z6314 u94 94),Z2089,Z2089⟩,⟨(R u128 Z2877 128),(R (R Z7311 u16 16) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u8 Z369 8),Z4525,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1477,Z5659,Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6746,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R Z4921 u76 76) u84 84),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1742,(R Z5742 u127 127),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R Z6895 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩,⟨⟨(R Z1068 u23 23),(R Z5043 u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,Z5838,Z1949,Z1949⟩,⟨(R u49 Z2682 49),(R (R Z7005 u70 70) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1348 90),(R Z5364 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z2949,(R (R Z7362 u16 16) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4562,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z5679 u127 127),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 Z2316 109),Z6781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3308 128),Z7552,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4946 u76 76) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1782,Z5763,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z7777 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u22 Z1107 22),(R Z5203 u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1991 u70 70),(R Z5867 u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7064 u16 16),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,Z3823⟩⟩,⟨⟨⟨Z161,(R Z4272 u84 84),Z161,Z161⟩,⟨Z1394,(R Z5382 u84 84),Z1394,Z1394⟩,⟨(R u43 Z2222 43),Z6554,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3009 43),Z7399,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4608,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R Z5701 u127 127),Z1604,Z1604⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6819,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,(R Z7599 u94 94),Z3339,Z3339⟩⟩,⟨⟨Z936,(R Z5004 u76 76),Z936,Z936⟩,⟨Z1856,Z5791,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6955 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3652,Z7844,Z3652,Z3652⟩⟩,⟨⟨(R u87 Z1181 87),Z5261,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R Z6054 u70 70),Z2044,Z2044⟩,⟨Z2795,Z7133,Z2795,Z2795⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4060 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1214 22),(R Z5284 u127 127),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2066,(R Z6248 u16 16),Z2066,Z2066⟩,⟨Z2850,(R Z7261 u94 94),Z2850,Z2850⟩⟩,⟨⟨Z344,Z4499,Z344,Z344⟩,⟨(R Z1435 u26 26),(R Z5408 u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2244 43),(R Z6719 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 Z3085 128),Z7448,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4692 u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1669 128),Z5727,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6854 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3464,Z7662,Z3464,Z3464⟩⟩,⟨⟨Z999,(R (R Z5028 u76 76) u127 127),Z999,Z999⟩,⟨(R u45 Z1892 45),Z5820,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,(R Z6980 u70 70),Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4106 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1286 90),(R Z5311 u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2099 u72 72),Z6342,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2882,(R (R Z7323 u16 16) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4532,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1507,Z5664,Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R Z6766 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u62 Z3177 62),(R Z7503 u94 94),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨Z736,(R Z4928 u76 76),Z736,Z736⟩,⟨Z1756,Z5747,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6905 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3553,(R Z7734 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R Z1093 u86 86),(R Z5048 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1964,(R Z5846 u127 127),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7016 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4228,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5368 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2201,Z6434,Z2201,Z2201⟩,⟨(R u62 Z2963 62),(R (R Z7367 u16 16) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4572,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1576,Z5684,Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z6788,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R (R Z3312 u126 126) u127 127) 128),(R Z7569 u94 94),(R u128 (R (R Z3312 u126 126) u127 127) 128),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4991 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z5768,Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z6934 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R Z7784 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u22 Z1111 22),Z5247,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1995 u70 70),Z5972,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u62 (R u22 Z2754 22) 62),Z7069,(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4288 u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1409,(R Z5386 u84 84),Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z6582 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),Z7406,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4624,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1612 87),Z5708,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6823,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3397,Z7608,Z3397,Z3397⟩⟩,⟨⟨Z960,(R Z5008 u76 76),Z960,Z960⟩,⟨Z1862,Z5796,Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R (R Z6962 u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3665⟩,⟨⟨(R u87 Z1185 87),Z5265,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R (R Z6066 u70 70) u94 94),Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R Z7140 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4076 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1218 8),Z5289,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2076,(R Z6264 u16 16),Z2076,Z2076⟩,⟨Z2859,(R Z7297 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z354 8),Z4504,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1443 90),(R (R Z5414 u84 84) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2248 43),(R Z6727 u70 70),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u128 Z3096 128),(R Z7455 u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4706 u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,Z5732,Z1678,Z1678⟩,⟨(R u128 Z2481 128),Z6870,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3489,Z7667,Z3489,Z3489⟩⟩,⟨⟨Z1003,(R Z5032 u76 76),Z1003,Z1003⟩,⟨(R u109 Z1918 109),Z5825,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,(R Z6995 u70 70),Z2668,Z2668⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4118 u76 76) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1306,(R Z5355 u84 84),Z1306,Z1306⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6386,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2889,(R Z7337 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z440 65),Z4544,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1514 u94 94),Z5668,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6771 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7522 u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4933 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,Z5754,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3561,Z7744,Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z5055 u76 76) u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R Z7027 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨Z1360,(R Z5373 u84 84),Z1360,Z1360⟩,⟨Z2205,(R Z6458 u94 94),Z2205,Z2205⟩,⟨(R u90 Z2987 90),(R Z7379 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z512,(R Z4588 u127 127),Z512,Z512⟩,⟨Z1584,Z5690,Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z6796,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z7573,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4995 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5773 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6940 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R Z7792 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1115 22),Z5252,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2006,Z6012,Z2006,Z2006⟩,⟨(R (R Z2782 u86 86) u126 126),Z7078,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4304 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,(R Z5392 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z6614,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),Z7417,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4636,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1626,Z5712,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6827,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩,⟨⟨(R u87 Z981 87),(R Z5013 u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1875,(R Z5801 u127 127),Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R Z6966 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3674⟩,⟨⟨(R u87 Z1190 87),Z5270,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2053 8),(R Z6108 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2819,Z7161,Z2819,Z2819⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1197 87),(R Z5276 u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2058 8),Z6154,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2834 u127 127),Z7215,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u8 Z302 8),Z4480,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1422,(R Z5399 u84 84),Z1422,Z1422⟩,⟨(R u107 Z2237 107),Z6682,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),Z7428,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4656,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5719,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6843,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,(R Z7653 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z992,(R Z5018 u76 76),Z992,Z992⟩,⟨Z1884,(R Z5810 u127 127),Z1884,Z1884⟩,⟨Z2645,(R (R Z6973 u70 70) u94 94),Z2645,Z2645⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4082 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5300,Z1254,Z1254⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u128 Z2871 128),(R Z7303 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u8 Z363 8),Z4519,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1467,Z5656,Z1467,Z1467⟩,⟨(R u107 Z2269 107),Z6736,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7464,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4719 u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5738,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6886 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,Z7675,Z3500,Z3500⟩⟩,⟨⟨Z1008,(R Z5039 u76 76),Z1008,Z1008⟩,⟨Z1939,Z5832,Z1939,Z1939⟩,⟨(R Z2678 u84 84),(R (R Z7002 u70 70) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4208,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1342 90),(R Z5360 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2155,(R Z6414 u94 94),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7357 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z474,Z4554,Z474,Z474⟩,⟨(R u22 Z1521 22),Z5675,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2313 109),(R Z6776 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3236 u64 64),(R Z7533 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z774,(R (R Z4942 u76 76) u84 84),Z774,Z774⟩,⟨Z1779,(R Z5760 u127 127),Z1779,Z1779⟩,⟨Z2522,(R (R Z6924 u16 16) u70 70),Z2522,Z2522⟩,⟨Z3582,(R Z7772 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R u22 Z1104 22),(R Z5200 u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1983,(R Z5861 u127 127),Z1983,Z1983⟩,⟨Z2731,(R (R Z7059 u16 16) u94 94),Z2731,Z2731⟩,Z3818⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4267 u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1383,(R Z5378 u84 84),Z1383,Z1383⟩,⟨(R u43 Z2216 43),(R Z6498 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3002 43),(R Z7393 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4605,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1600 87),(R Z5697 u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),Z6806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7593,Z3325,Z3325⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z5001 u76 76) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1849,(R Z5782 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6947 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3639,Z7834,Z3639,Z3639⟩⟩,⟨⟨(R u87 Z1178 87),Z5258,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R Z6046 u70 70),Z2022,Z2022⟩,⟨Z2787,Z7112,Z2787,Z2787⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1201,Z5280,Z1201,Z1201⟩,⟨Z2063,(R Z6240 u16 16),Z2063,Z2063⟩,⟨Z2844,Z7234,Z2844,Z2844⟩⟩,⟨⟨Z341,Z4496,Z341,Z341⟩,⟨Z1432,(R Z5404 u84 84),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R (R Z6715 u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3078 u64 64),Z7432,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4676,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 Z1660 128),(R Z5724 u127 127),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2457 u16 16),(R Z6850 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,(R Z7657 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z996,(R Z5023 u76 76),Z996,Z996⟩,⟨Z1888,Z5817,Z1888,Z1888⟩,⟨Z2649,(R Z6977 u70 70),Z2649,Z2649⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4096 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1281 90),(R Z5306 u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2092,(R Z6316 u94 94),Z2092,Z2092⟩,⟨Z2879,(R Z7315 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z372 8),Z4527,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1489,Z5660,Z1489,Z1489⟩,⟨(R u107 Z2274 107),(R Z6755 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3151 109),Z7483,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R Z4925 u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1746,Z5743,Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R Z6897 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩,⟨⟨(R u87 Z1082 87),(R Z5044 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,Z5840,Z1955,Z1955⟩,⟨(R u49 Z2687 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4218,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1349 90),(R Z5365 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,⟨(R u62 Z2952 62),(R (R Z7363 u16 16) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4564,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1572,Z5681,Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6783,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3309 128),Z7553,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z813,(R (R Z4947 u76 76) u84 84),Z813,Z813⟩,⟨Z1784,Z5764,Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R (R Z6930 u16 16) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3613,(R Z7778 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z1108 22),(R Z5204 u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1992 u70 70),(R Z5870 u127 127),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u22 Z2750 22),(R Z7065 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3825⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4276 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1400,(R Z5383 u84 84),Z1400,Z1400⟩,⟨(R u43 Z2223 43),(R Z6574 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3011 43),Z7401,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4612,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1606 87),Z5702,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6820 u94 94),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3392,(R Z7600 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z957 u23 23),(R Z5005 u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1858,Z5792,Z1858,Z1858⟩,⟨Z2574,(R Z6959 u70 70),Z2574,Z2574⟩,⟨Z3653,Z7846,Z3653,Z3653⟩⟩,⟨⟨(R u87 Z1182 87),Z5262,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,(R Z6056 u70 70),Z2046,Z2046⟩,⟨Z2801,Z7135,Z2801,Z2801⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4073 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5285,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2067 8),(R Z6254 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2852,(R Z7293 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z345 87),Z4500,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1437 u26 26),(R Z5409 u84 84),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2245 43),(R Z6721 u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u128 Z3089 128),Z7449,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4694,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1670 128),Z5728,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2477 128),Z6857,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3465,Z7663,Z3465,Z3465⟩⟩,⟨⟨Z1000,(R Z5029 u76 76),Z1000,Z1000⟩,⟨(R u45 Z1898 45),(R Z5822 u127 127),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2659,(R (R Z6983 u70 70) u94 94),Z2659,Z2659⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1287 90),(R Z5352 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2100 u72 72),Z6350,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2883 128),(R Z7328 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4536,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1509,Z5665,Z1509,Z1509⟩,⟨(R u45 Z2301 45),(R Z6767 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u62 Z3179 62) u64 64),Z7506,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4929 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,(R Z5749 u127 127),Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R (R Z6908 u70 70) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3555,(R Z7735 u94 94),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z5050 u76 76) u127 127),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1965,Z5847,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z7018 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5369 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2202,Z6438,Z2202,Z2202⟩,⟨(R u90 Z2976 90),(R (R Z7368 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z503 78),Z4574,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1578,(R Z5686 u127 127),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6789,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R (R Z3313 u126 126) u127 127) 128),Z7570,(R u128 (R (R Z3313 u126 126) u127 127) 128),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4992 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5769,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6936 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3617,(R Z7785 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u22 Z1112 22),Z5248,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1996,Z5976,Z1996,Z1996⟩,⟨Z2763,Z7070,Z2763,Z2763⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4292 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,(R Z5387 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2227 107),(R Z6586 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3033 107),Z7407,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z559 u76 76),Z4626,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1615 87),Z5709,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2360 109),Z6824,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩,⟨⟨(R Z962 u23 23),(R Z5009 u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R Z6963 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3670⟩,⟨⟨(R u87 Z1186 87),(R Z5267 u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R (R Z6068 u70 70) u94 94),Z2050,Z2050⟩,⟨(R Z2813 u23 23),(R Z7141 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4077 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1220 8),(R Z5291 u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2077,(R Z6276 u16 16),Z2077,Z2077⟩,⟨(R Z2864 u64 64),(R (R Z7298 u16 16) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4510 u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1446,(R (R Z5416 u84 84) u127 127),Z1446,Z1446⟩,⟨(R u43 Z2249 43),(R Z6729 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3097 128),(R Z7456 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4708 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5733,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2483,Z6871,Z2483,Z2483⟩,⟨Z3493,Z7668,Z3493,Z3493⟩⟩,⟨⟨Z1004,(R Z5033 u76 76),Z1004,Z1004⟩,⟨(R u109 Z1924 109),(R Z5827 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2671,(R Z6996 u70 70),Z2671,Z2671⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4119 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1335 90),(R Z5356 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6402,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7339 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4549 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1515 u94 94),Z5669,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6772 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u62 Z3184 62) u64 64),Z7525,(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z750,(R Z4934 u76 76),Z750,Z750⟩,⟨Z1772,Z5755,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,Z7755,Z3572,Z3572⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5196 u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1969,Z5854,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7031 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4249 u127 127),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1361,(R Z5374 u84 84),Z1361,Z1361⟩,⟨Z2206,(R Z6460 u94 94),Z2206,Z2206⟩,⟨(R u90 Z2988 90),(R Z7380 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z516 43),Z4592,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1585,(R Z5692 u127 127),Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z6797 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,Z7574,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4996 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5774,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6941 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,Z7808,Z3632,Z3632⟩⟩,⟨⟨(R u22 Z1119 22),Z5253,(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2017,(R Z6032 u70 70),Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R Z7086 u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4309 u84 84) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1418,(R Z5393 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z6658,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3047 u127 127),Z7418,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z587 u16 16),Z4640,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,Z5713,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6833,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3418,(R Z7643 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z982,(R Z5014 u76 76),Z982,Z982⟩,⟨Z1876,Z5803,Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R Z6967 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩,⟨⟨(R u87 Z1193 87),Z5271,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,Z6118,Z2054,Z2054⟩,⟨(R u87 Z2820 87),Z7164,(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29215 ok29215)
