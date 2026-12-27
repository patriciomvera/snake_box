import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 855785088431357964) (lf 57349)) (node (lf 101716705222793) (lf 136350985551907) (lf 9002893914660080746552) (lf 101716705222793)) (node (lf 8560226109437932765320) (lf 11275206686) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 9150593983432754987092) (lf 7986798631) (lf 7986798631))) (node (node (lf 1188989885655097350) (lf 3547567) (lf 140747018305550) (lf 1188989885655097350)) (node (lf 11289920813158002606098) (lf 900803498022076440) (lf 8781713156148537688168) (lf 11289920813158002606098)) (node (lf 62127843434569) (lf 109962706878536) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 116010288382000) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14027202705) (lf 3178869) (lf 7010528451209908797478) (lf 14027202705)) (node (lf 136902151184567) (lf 927847086018904128) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630359) (lf 1135007173199233078) (lf 1630359) (lf 1630359)) (node (lf 16443662549) (lf 1152999579059339272) (lf 16443662549) (lf 16443662549))) (node (node (lf 1810581) (lf 918817891967852568) (lf 8781451916583824146480) (lf 1810581)) (node (lf 1614019) (lf 954857689203769368) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8265096208204882935862) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 1071931485487333384) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597575) (lf 3195173) (lf 140750239547404) (lf 1597575)) (node (lf 1053936882281627786) (lf 954870335600754742) (lf 140750239547452) (lf 1053936882281627786)) (node (lf 44535388921925) (lf 112155286683678) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642341) (lf 950373879711924232) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793297612932) (lf 3440975) (lf 7674593213570546450452) (lf 7379454317793297612932)) (node (lf 134152768077988) (lf 116557896908830) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912724066449) (lf 954863187835650102) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856897071) (lf 950367285863284792) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268876933) (lf 3391869) (lf 7674701309857208188966) (lf 10268876933)) (node (lf 4094058523) (lf 112159850627148) (lf 4094058523) (lf 4094058523)) (node (lf 16711885013) (lf 1008922876307046484) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 8781388844198808289288) (lf 16712130803) (lf 16712130803))) (node (node (lf 352291) (lf 11274838046) (lf 7674701315354766327856) (lf 352291)) (node (lf 125908377247941) (lf 7600878297068635340824) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 9150503900445091135552) (lf 843843) (lf 843843)) (node (lf 17248936127) (lf 9002947931467330224136) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 4630683653) (lf 3522863) (lf 6125057700878335901710) (lf 4630683653)) (node (lf 34637904994343) (lf 954873085252239432) (lf 1099008059235991612) (lf 34637904994343)) (node (lf 130306960662733) (lf 954868679756480542) (lf 130306960662733) (lf 130306960662733)) (node (lf 1117020816129425608) (lf 936826793389326350) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 147335430619140) (lf 3318163) (lf 1153049057888632852) (lf 147335430619140)) (node (lf 105015777091763) (lf 138549740568700) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 1135017068535447624) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 140751649882174) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893331) (lf 13087408174) (lf 1153018273038991402) (lf 10268893331)) (node (lf 35738356146207) (lf 138548129792112) (lf 35738356146207) (lf 35738356146207)) (node (lf 104576584825608356753915930) (lf 1008911876090232878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 9002776794681489833992) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15369347237) (lf 10939662366) (lf 8781695110963702595632) (lf 15369347237)) (node (lf 15503843527) (lf 8265042148516679974936) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 7600977402648716738632) (lf 1925283) (lf 1925283)) (node (lf 1157563659344150720) (lf 792714901499052044) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 6789194530728616263694) (lf 10134560903)) (node (lf 1450033) (lf 1135023667417153620) (lf 8560226106682844512324) (lf 1450033)) (node (lf 114912858300559) (lf 1135019264605519902) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726059) (lf 950363986120392742) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3260777) (lf 7231979450987862016036) (lf 113809185431691)) (node (lf 9076626847213796245654) (lf 113259361976366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 138549740404848) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 74770817318920) (lf 2007157) (lf 2007157))) (node (node (lf 10268893321) (lf 138549405024380) (lf 8707718980185845383210) (lf 10268893321)) (node (lf 1441187619047669808) (lf 819747501359153176) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820749) (lf 1135030259721961518) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 7674647250169005228040) (lf 2056315) (lf 2056315))) (node (node (lf 97318121824421) (lf 13087604848) (lf 1153051258925187122) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 9150539907251877609496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 927853680941187148) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 792726996127137804) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548871) (lf 3375385) (lf 1071957873766367244) (lf 548871)) (node (lf 6789194545579406164104) (lf 105557411610659) (lf 8781587028970692018232) (lf 6789194545579406164104)) (node (lf 1663051) (lf 100067101294622) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1117015860944175200) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325703) (lf 3260741) (lf 8781532962685419290638) (lf 92919001325703)) (node (lf 1089971177395601554) (lf 1008889889079164952) (lf 1153052362329145452) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 11544100976) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 950373882396278832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422773267) (lf 3309941) (lf 7231916401692590342182) (lf 3422773267)) (node (lf 12953526441) (lf 1116998270368809024) (lf 12953526441) (lf 12953526441)) (node (lf 6510288981) (lf 954868685662224448) (lf 6510288981) (lf 6510288981)) (node (lf 16712114405) (lf 7010429355525432049672) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399822) (lf 927848735823216664) (lf 7674674293757002055728) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1135001674298916888) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1116992771199991862) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 7674701293364533772296) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1044949469739221004) (lf 1335443)) (node (lf 130303739125925) (lf 900827140743299136) (lf 1071964470836232252) (lf 130303739125925)) (node (lf 44535388872717) (lf 7516569630) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044900) (lf 116010422517772) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3211601) (lf 8560081965106489327636) (lf 1006739467)) (node (lf 1499191) (lf 138548129792030) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 918839888374759488) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13503516619794991923246) (lf 140751649833016) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441557) (lf 3506557) (lf 7674728331454972461094) (lf 14295441557)) (node (lf 4228276267) (lf 1008919575893114958) (lf 4228276267) (lf 4228276267)) (node (lf 15101272217) (lf 123156845953120) (lf 15101272217) (lf 15101272217)) (node (lf 2023667) (lf 6789149491433807593480) (lf 2023667) (lf 2023667))) (node (node (lf 1400995) (lf 10939121694) (lf 1153025970023153712) (lf 1400995)) (node (lf 8412634141899923931268) (lf 9297978751853001097240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 927847083871420480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140754267586798) (lf 1153049057083326472) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 7674584203072756809742) (lf 13221568645)) (node (lf 61027123601455) (lf 1135017070347386952) (lf 7674728344649111994430) (lf 61027123601455)) (node (lf 1062963875027697860) (lf 1135012667535654942) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1117020816129196200) (lf 950352989795991572) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1207006482449645572) (lf 3473761) (lf 792723698397610020) (lf 1207006482449645572)) (node (lf 135802505339063) (lf 109962706681928) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762089264516544363790356) (lf 1117004869049188428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 111225344864161882050265136) (lf 140753058463827) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282159239) (lf 105562780491840) (lf 1153019372550635562) (lf 12282159239)) (node (lf 34638307647519) (lf 83565970964504) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810587) (lf 918844280247222318) (lf 1810587) (lf 1810587)) (node (lf 141303956283609) (lf 792708305234821128) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10847144912193109418018) (lf 138551552344094) (lf 9003074054247129382960) (lf 10847144912193109418018)) (node (lf 1646665) (lf 7822338305145354944536) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 9150503904843137646664) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 747687700647411724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 8560081961807954444302) (lf 11208351879)) (node (lf 167133284016174) (lf 1135030264486920288) (lf 9003056050843736145988) (lf 167133284016174)) (node (lf 113813078204559) (lf 1135020364117164062) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 950360687853895722) (lf 16846250155) (lf 16846250155))) (node (node (lf 113259362508938) (lf 3244397) (lf 7674728330355460833316) (lf 113259362508938)) (node (lf 35737953558553) (lf 136349106503726) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 112161729380398) (lf 974919) (lf 974919)) (node (lf 68727597867093) (lf 1044909887320064008) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563877013) (lf 92369177567256) (lf 8560226092389193351210) (lf 14563877013)) (node (lf 12953575601) (lf 927833892416241688) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 7379562420672666271798) (lf 15101305037) (lf 15101305037)) (node (lf 1007723) (lf 7231952413996934955016) (lf 1007723) (lf 1007723))) (node (node (lf 101716705222823) (lf 11544059950) (lf 1044936275599523896) (lf 101716705222823)) (node (lf 128107132035271) (lf 9298167903037351002136) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 9298113888429124780108) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 140748897206284) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3522841) (lf 114354578489356) (lf 1106053)) (node (lf 8560118009301034123400) (lf 112163272884270) (lf 1153049060304551992) (lf 8560118009301034123400)) (node (lf 5302214667) (lf 116559775957022) (lf 5302214667) (lf 5302214667)) (node (lf 16040911015) (lf 116009886015530) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 3408201) (lf 8781587005880947834894) (lf 92919001325701)) (node (lf 12013838485) (lf 11275468830) (lf 12013838485) (lf 12013838485)) (node (lf 12396716473473078755400) (lf 109962437656622) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1135037413930598572) (lf 950360688390766642) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 3408249) (lf 1153018272770555942) (lf 1220629)) (node (lf 16711622825) (lf 954873081829687368) (lf 16711622825) (lf 16711622825)) (node (lf 6510288969) (lf 1135012670757371968) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 6125057697579801018376) (lf 16980549845) (lf 16980549845))) (node (node (lf 1581209) (lf 954870333587488792) (lf 855780690384879664) (lf 1581209)) (node (lf 46734412128261) (lf 954846689523777560) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821457) (lf 7822320312737077985344) (lf 17248821457) (lf 17248821457)) (node (lf 1153060609606975708) (lf 1153025967338799112) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 872488965) (lf 3260711) (lf 140753058463756) (lf 872488965)) (node (lf 1062946280693907620) (lf 954870336271843392) (lf 1062963868517138492) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 900819985864507422) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196226605860028488) (lf 134154579509260) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885804043) (lf 3473749) (lf 1044916484390223892) (lf 2885804043)) (node (lf 34638441930791) (lf 105564391735360) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 105564391473216) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 129756532932668) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 136352529055779) (lf 8781713119864653971494) (lf 14295408773)) (node (lf 8389140541) (lf 1008922874427998292) (lf 8389140541) (lf 8389140541)) (node (lf 9150593986187708924056) (lf 1135043457082949752) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16577781943) (lf 6494019600652427411464) (lf 16577781943) (lf 16577781943))) (node (node (lf 160535408844834) (lf 105564055535646) (lf 8781532981377116962864) (lf 160535408844834)) (node (lf 5302198343) (lf 7822284261949826400280) (lf 5302198343) (lf 5302198343)) (node (lf 1876163) (lf 954868681635692608) (lf 1876163) (lf 1876163)) (node (lf 137455464202430) (lf 1153052355618258952) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 882795696851320965) (lf 3227955) (lf 6494001589552452780046) (lf 882795696851320965)) (node (lf 61026049810471) (lf 1117004870861127756) (lf 8560226103384309628990) (lf 61026049810471)) (node (lf 1695823) (lf 1008916274136809502) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 950356289404665892) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789794827) (lf 3162467) (lf 8781442902787499622436) (lf 43432789794827)) (node (lf 105015642841239) (lf 123156846215264) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 1135020367070330958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 1099008065611399276) (lf 1990771) (lf 1990771))) (node (node (lf 31337759301641) (lf 112163273441356) (lf 936842186350624810) (lf 31337759301641)) (node (lf 35738356260921) (lf 927825091356770328) (lf 35738356260921) (lf 35738356260921)) (node (lf 2056395) (lf 1008918473160097838) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 8560081958509419560968) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 100616656707719) (lf 107214598897718) (lf 1062947375842558002) (lf 100616656707719)) (node (lf 57729259986953) (lf 9298077831044803428376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 9298086864632337252424) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1044925280483049484) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7674647253467540111374) (lf 7305658333200028598407)) (node (lf 97318390276241) (lf 138551552344176) (lf 1153052359644790852) (lf 97318390276241)) (node (lf 1071971074416656526) (lf 123152819290142) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 68727060930667) (lf 950373881993625642) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316511015049) (lf 3162479) (lf 8707800041680603316260) (lf 97316511015049)) (node (lf 1405158271937331224) (lf 918834389206007862) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777875) (lf 138550008840238) (lf 1777875) (lf 1777875)) (node (lf 13724918087124272316500) (lf 6051171642093026263048) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7969822186296669536392) (lf 107212584632344) (lf 1153049059365027882) (lf 7969822186296669536392)) (node (lf 141300197695665) (lf 1116985076766146584) (lf 141300197695665) (lf 141300197695665)) (node (lf 16980353237) (lf 864791191529979958) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 8781478916191355863048) (lf 2056435) (lf 2056435))) (node (node (lf 128105521160359) (lf 105564659540032) (lf 7674701319752812838968) (lf 128105521160359)) (node (lf 128107668906181) (lf 11544100894) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1117004865827897420) (lf 15369543845) (lf 15369543845)) (node (lf 3260685) (lf 882802288551657484) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 17180360716) (lf 1597573)) (node (lf 129204227498123) (lf 136352529055790) (lf 936853181466918972) (lf 129204227498123)) (node (lf 15772278987) (lf 138550008840222) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 950360685572194312) (lf 1908841) (lf 1908841))) (node (node (lf 110512261243017) (lf 3391821) (lf 1153049057485979662) (lf 110512261243017)) (node (lf 16443187365) (lf 105562780467230) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573321) (lf 123156577386542) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135037413527748780) (lf 1071972721737187378) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1243039678052057092) (lf 3539321) (lf 936839987327369254) (lf 1243039678052057092)) (node (lf 9150449853405433495704) (lf 1135017066924834888) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973286937) (lf 112161729675340) (lf 5973286937) (lf 5973286937)) (node (lf 8121147507) (lf 7010501413119470108680) (lf 8121147507) (lf 8121147507))) (node (node (lf 1843393) (lf 1116999920173121560) (lf 1062946276330930224) (lf 1843393)) (node (lf 117111747322053) (lf 1134990677302951960) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 9298059838636526469184) (lf 942181) (lf 942181)) (node (lf 17249034479) (lf 1153029265873731592) (lf 17249034479) (lf 17249034479)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 140753461166092) (lf 1409392645)) (node (lf 26941189349415) (lf 107215269527616) (lf 1071984262045827132) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 1135007169977434142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899593) (lf 950356287928270862) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3490135) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 34638307680295) (lf 116559508013140) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 927851485676027976) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 17181597756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 107212585435160) (lf 792726996932493354) (lf 3691192343)) (node (lf 4362592303) (lf 123154966904928) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 900825483422728238) (lf 761883) (lf 761883)) (node (lf 66528306077753) (lf 7010528434717234380808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95119098552453) (lf 113262784528414) (lf 8781587024572645507120) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 9298023787849274884120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 9150593972437638709312) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 882783596853706764) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 1153012773601722382) (lf 4764803079)) (node (lf 34637770711055) (lf 1135020368882270286) (lf 8781695118660283990078) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 954875276826345502) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7181262891) (lf 950352991003951142) (lf 7181262891) (lf 7181262891))) (node (node (lf 9961593097067773902854) (lf 3342691) (lf 936838887815741476) (lf 9961593097067773902854)) (node (lf 135802505322663) (lf 100065222246446) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 123156577517664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 738665108095467528) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 10939924592) (lf 140748897353770) (lf 10330573028832560988180)) (node (lf 11806208975238779568176) (lf 1116976278524903448) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1810525) (lf 1008922871206674478) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 1153018270757289992) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1035927981128999074) (lf 107215269986368) (lf 8781505960878864318514) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 9150512885654113337368) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9298167929425630068808) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 91263491948556) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 882783596854083598) (lf 1188963496369373188)) (node (lf 97318323159184) (lf 94568201715736) (lf 1153049061915164752) (lf 97318323159184)) (node (lf 44535523156041) (lf 138546787516446) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408036) (lf 1098994318964588586) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114910844559503) (lf 3457393) (lf 1153049058962374692) (lf 114910844559503)) (node (lf 12416639145) (lf 1116992772810670134) (lf 12416639145) (lf 12416639145)) (node (lf 1728711) (lf 954863188104085558) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 7231763262812585050120) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 253979) (lf 864780748853870616) (lf 7010564485504485965872) (lf 253979)) (node (lf 1597507) (lf 864785696656195608) (lf 1597507) (lf 1597507)) (node (lf 2072797) (lf 8265060179407863906358) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347548) (lf 882780298319200264) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289445) (lf 112163273670732) (lf 1153025970560024632) (lf 128104984289445)) (node (lf 119311039013001) (lf 109962437656606) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274567) (lf 9150593980134220103758) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 1071953475719790604) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 882806686598234124) (lf 90117)) (node (lf 128105521225897) (lf 136350985904248) (lf 1153029269094957112) (lf 128105521225897)) (node (lf 8560262138234951729288) (lf 136350717116446) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 9298167936022699835476) (lf 6912794663) (lf 6912794663))) (node (node (lf 1188989885655097348) (lf 3178821) (lf 7674701296663068655630) (lf 1188989885655097348)) (node (lf 12282388627) (lf 918817896531591192) (lf 1153051262549065832) (lf 12282388627)) (node (lf 62128917192783) (lf 112161730134092) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127639725) (lf 950363986791481392) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936845489248256136) (lf 3195253) (lf 1153014974235623462) (lf 936845489248256136)) (node (lf 101717107875993) (lf 954868683783176256) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023575) (lf 900825490133680192) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 6272559592575707807752) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14765211796) (lf 918817891968114712) (lf 1153019372953288752) (lf 14765211796)) (node (lf 1630403) (lf 1008900884732313624) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 954863184077553718) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088509751603462204) (lf 1098953083654209544) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1204363) (lf 3227941) (lf 936856480001851404) (lf 1204363)) (node (lf 128654337392778) (lf 1008913531129298998) (lf 936856480001851452) (lf 128654337392778)) (node (lf 59928551710789) (lf 113254932529182) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454227529) (lf 936823495659749384) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454317793767399558) (lf 3457359) (lf 8560054943508725055508) (lf 7379454317793767399558)) (node (lf 134152768077972) (lf 123154966773790) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085556881) (lf 1008906383364194358) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856700463) (lf 1062965522885083192) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1253525) (lf 3416479) (lf 8560145025396877279270) (lf 1253525)) (node (lf 8254890035) (lf 1117004867438575692) (lf 8254890035) (lf 8254890035)) (node (lf 14564368537) (lf 116559776186452) (lf 14564368537) (lf 14564368537)) (node (lf 2040055) (lf 1153011673687425032) (lf 2040055) (lf 2040055))) (node (node (lf 417827) (lf 13087604766) (lf 8560145030894435418160) (lf 417827)) (node (lf 117111747289221) (lf 7822239225953552613400) (lf 117111747289221) (lf 117111747289221)) (node (lf 942187) (lf 9298077853035035983936) (lf 942187) (lf 942187)) (node (lf 16846348479) (lf 1153035862943596552) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 6493992582353198022670) (lf 4630814725)) (node (lf 26941189316623) (lf 1008916280780783688) (lf 140753326932028) (lf 26941189316623)) (node (lf 130306960629957) (lf 1008911876090232862) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425576) (lf 936826794194632718) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1207006482449645572) (lf 3375457) (lf 7231871364596804927524) (lf 1207006482449645572)) (node (lf 101717107957927) (lf 11543904302) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045589) (lf 954875282463555660) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129454063665) (lf 1062957271447396420) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 107214598701110) (lf 7010564482205951082538) (lf 10268893319)) (node (lf 4228309039) (lf 1135043455203901560) (lf 4228309039) (lf 4228309039)) (node (lf 1810643) (lf 105560632983598) (lf 1810643) (lf 1810643)) (node (lf 13872496542763149099064) (lf 1153014972222357512) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412490009117514285188) (lf 13087146014) (lf 9003056039848619868208) (lf 8412490009117514285188)) (node (lf 13893165191) (lf 900803495874592792) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 7822338331533634011208) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 882786895388639244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 792711603769704462) (lf 11208302727)) (node (lf 62126769446959) (lf 123158389456992) (lf 8781587035567761784900) (lf 62126769446959)) (node (lf 131405666967751) (lf 1008919572671741982) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846282987) (lf 1062965521677123622) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 3309929) (lf 7674701308757696561188) (lf 113809185431687)) (node (lf 9076653869361651826838) (lf 116557896908846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 1135043456814514296) (lf 680007) (lf 680007)) (node (lf 68727597867123) (lf 855758700151930888) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12416393367) (lf 138551552508028) (lf 1153025969620500522) (lf 12416393367)) (node (lf 1441187618913452080) (lf 864783497632940056) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389369941) (lf 136347495825454) (lf 8389369941) (lf 8389369941)) (node (lf 8389615731) (lf 8781451894593591590920) (lf 8389615731) (lf 8389615731))) (node (node (lf 101716168335525) (lf 136352529449080) (lf 855785088431390776) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 9298113859841822457880) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 8265096220299510841420) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 882798990016725004) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3408153) (lf 140749836845068) (lf 155659)) (node (lf 8560118009301034123428) (lf 105557613084718) (lf 9002947957855609290808) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 105564659515422) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 1135030259722092640) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 3293509) (lf 1153029266276384782) (lf 110511187370119)) (node (lf 12416606373) (lf 83572548304920) (lf 1153055660864077932) (lf 12416606373)) (node (lf 62128917192777) (lf 136350985945208) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307497500845) (lf 1062965522348212272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10134659219) (lf 3252619) (lf 7674638259462424887334) (lf 10134659219)) (node (lf 12953526425) (lf 1135012668878323776) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1008911881190768704) (lf 5973385289) (lf 5973385289)) (node (lf 16712114389) (lf 7231790284410349322248) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777367054) (lf 954846689523687448) (lf 8560118009296671146032) (lf 10551960982613777367054)) (node (lf 42336097181701) (lf 864774695634190360) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457315920) (lf 1135007169977909302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 8560145008904202862600) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1071971067906097164) (lf 1597587)) (node (lf 130304007577765) (lf 918841539252813888) (lf 1098986069003108412) (lf 130304007577765)) (node (lf 59928820162573) (lf 136347495284766) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 116010825220108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1812045835) (lf 3293521) (lf 1153018271562596372) (lf 1812045835)) (node (lf 34638441930803) (lf 11544101008) (lf 34638441930803) (lf 34638441930803)) (node (lf 1008921229322190992) (lf 927847087629516864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040943823) (lf 116011630624828) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220741) (lf 3539325) (lf 1153029267886997542) (lf 1220741)) (node (lf 11585104751533025017882) (lf 113259362254926) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 16711885001) (lf 1117015864433901664) (lf 16711885001) (lf 16711885001)) (node (lf 16577880247) (lf 7010510420318724866056) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 13086605342) (lf 7674728336952530599984) (lf 1466531)) (node (lf 8412670170696942895236) (lf 7379562404179991855128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892581) (lf 9150512907644345892928) (lf 1892581) (lf 1892581)) (node (lf 140754267586750) (lf 8781713103371979554824) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 11074183301) (lf 3326257) (lf 8707601871202370748430) (lf 11074183301)) (node (lf 61026184060943) (lf 954875284275494988) (lf 8560172060188781084734) (lf 61026184060943)) (node (lf 1062970472298815690) (lf 918844280247222302) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1117020815994978472) (lf 116008409333780) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 147339658502148) (lf 3490145) (lf 7231916400593078714404) (lf 147339658502148)) (node (lf 101717107859607) (lf 112161729937484) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1135019267558703180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 140753059340392) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 819738705199775878) (lf 107215269789760) (lf 7010591503803715354666) (lf 819738705199775878)) (node (lf 12953575607) (lf 864774695634059288) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 954873077803057198) (lf 1728715) (lf 1728715)) (node (lf 141303956283577) (lf 7010555456314998652936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10847144907794593103878) (lf 11275624494) (lf 1153051258790969392) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 8265060162915189489688) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 8265069196502723313736) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 792723697592205324) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3195197) (lf 8707655914397899292686) (lf 13355835527)) (node (lf 1369155863667154990) (lf 136350381572208) (lf 1153049061109858372) (lf 1369155863667154990)) (node (lf 131405532717199) (lf 1008922871206674462) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 116009885728810) (lf 15772246187) (lf 15772246187))) (node (node (lf 113259362508934) (lf 3260781) (lf 8781532974780047196196) (lf 113259362508934)) (node (lf 66524816023607) (lf 138548129792046) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 116559775957038) (lf 581655) (lf 581655)) (node (lf 66528306045013) (lf 1062924286097981448) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416393353) (lf 92369177829400) (lf 8707800044979138199594) (lf 12416393353)) (node (lf 141300197744817) (lf 954855490180513816) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980386013) (lf 7600923349557583544374) (lf 16980386013) (lf 16980386013)) (node (lf 2072827) (lf 7674674271766769500168) (lf 2072827) (lf 2072827))) (node (node (lf 97318121824393) (lf 100067102187574) (lf 1062950674377441336) (lf 97318121824393)) (node (lf 128106595147913) (lf 1116976278525575192) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 1008918474234003532) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 828759092217905164) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 127550328635404) (lf 1138821)) (node (lf 8560118009301034107016) (lf 116561319460910) (lf 1153051259327840312) (lf 8560118009301034107016)) (node (lf 13893214411) (lf 123156845821982) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 950352988990685192) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 3424585) (lf 9002947934765865107470) (lf 110511187370117)) (node (lf 16443138213) (lf 11543904286) (lf 16443138213) (lf 16443138213)) (node (lf 114912858317001) (lf 112161460944942) (lf 114912858317001) (lf 114912858317001)) (node (lf 1067481769849749676) (lf 950363986925699122) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46730922074131) (lf 3424633) (lf 801731997163995174) (lf 46730922074131)) (node (lf 16711622809) (lf 1008916277358231624) (lf 16711622809) (lf 16711622809)) (node (lf 8120967257) (lf 109962706419784) (lf 8120967257) (lf 8120967257)) (node (lf 16443547861) (lf 6493992579054663139336) (lf 16443547861) (lf 16443547861))) (node (node (lf 1843353) (lf 1008895936929988632) (lf 882802288551755824) (lf 1843353)) (node (lf 97926681079912863791333380) (lf 1008889885857529880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214430691536) (lf 8265042170506912530496) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1153060609606910172) (lf 7674728314962298044424) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1071986461069115404) (lf 1409359877)) (node (lf 129754184655018) (lf 1008911880586788928) (lf 1071971067906097212) (lf 129754184655018)) (node (lf 100344827939109294114947140) (lf 1008906378532012062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 17181597708) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033287691) (lf 3490133) (lf 1062930883168141332) (lf 5033287691)) (node (lf 65425170178103) (lf 109962438246472) (lf 65425170178103) (lf 65425170178103)) (node (lf 696403) (lf 1116998271979421760) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 130856044576828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 83572547674136) (lf 1153051258119880742) (lf 1237015)) (node (lf 173731159212093) (lf 116557897138260) (lf 173731159212093) (lf 173731159212093)) (node (lf 761939) (lf 864791188308672558) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 6567806576947399835656) (lf 2039929) (lf 2039929))) (node (node (lf 1315106069256880132) (lf 107215269134366) (lf 1153029268558086192) (lf 1315106069256880132)) (node (lf 6912811079) (lf 8265006119719660945432) (lf 6912811079) (lf 6912811079)) (node (lf 1876131) (lf 9150539929242110165056) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 738668406630367244) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3359031) (lf 747675607495917582) (lf 1105927)) (node (lf 34637770743823) (lf 1135019269370642508) (lf 8707800055974254477374) (lf 34637770743823)) (node (lf 61028331806735) (lf 109958679560222) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 116009483075620) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789794823) (lf 3228003) (lf 1153018272636338212) (lf 43432789794823)) (node (lf 135802505322675) (lf 11543904368) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 1008922876038611028) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 140753327775852) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 113262785069134) (lf 1044928579018129450) (lf 31337759285257)) (node (lf 35738356260913) (lf 954846689523646488) (lf 35738356260913) (lf 35738356260913)) (node (lf 1663131) (lf 1135019264605519918) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 8707655911099364409352) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 127005875314855) (lf 105564391079971) (lf 140749434224690) (lf 127005875314855)) (node (lf 57729796874309) (lf 7822347312344609701912) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 8265096218100487585864) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1062939679260966924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7231952417295469838350) (lf 1122313)) (node (lf 106114751766673) (lf 1135043458626453624) (lf 8707908152260916215888) (lf 106114751766673)) (node (lf 1071971074416623758) (lf 1117015860944044062) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129722712141) (lf 1044951123436044330) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 114908697059465) (lf 3285391) (lf 8781587017975575740452) (lf 114908697059465)) (node (lf 1405189058732695606) (lf 954863186225037366) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1777863) (lf 864791195556511798) (lf 1777863) (lf 1777863)) (node (lf 13724936101522781798484) (lf 6272532570977943535624) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 819738698689306648) (lf 1153051258388316202) (lf 1269787)) (node (lf 17248559289) (lf 1134999475275661336) (lf 17248559289) (lf 17248559289)) (node (lf 1810645) (lf 7527172402059630149686) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 9002839845076273135624) (lf 2056427) (lf 2056427))) (node (node (lf 128104447402121) (lf 107215270019136) (lf 8560145035292481929272) (lf 128104447402121)) (node (lf 119310502109321) (lf 11274666014) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 1135019264605814860) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 936845484885409804) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 882809985133166604) (lf 1138823)) (node (lf 94569476931722) (lf 138551552344110) (lf 1044939574134423612) (lf 94569476931722)) (node (lf 13893197963) (lf 100059182383134) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 828737104602660872) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6198790635083801870468) (lf 3457357) (lf 8781713106670514438158) (lf 6198790635083801870468)) (node (lf 16443187349) (lf 109960827043870) (lf 16443187349) (lf 16443187349)) (node (lf 114912858284177) (lf 11275206702) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 1098994319501459506) (lf 1957999) (lf 1957999))) (node (node (lf 1243039678253408260) (lf 3187075) (lf 1044926379994873894) (lf 1243039678253408260)) (node (lf 4228358195) (lf 927853683088670796) (lf 4228358195) (lf 4228358195)) (node (lf 8120901657) (lf 1117004869317623884) (lf 8120901657) (lf 8120901657)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495))) (node (node (lf 123158188458128) (lf 1134996726496591896) (lf 1071953475719888944) (lf 123158188458128)) (node (lf 125907840344261) (lf 7084369463003828371480) (lf 125907840344261) (lf 125907840344261)) (node (lf 827427) (lf 7822338327135587500096) (lf 827427) (lf 827427)) (node (lf 17249034431) (lf 8560226073697495678984) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 140753863868428) (lf 2483134469)) (node (lf 34637904994347) (lf 1116999922857476160) (lf 1099005860212703292) (lf 34637904994347)) (node (lf 130306155323595) (lf 900825483422728222) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899561) (lf 950357387439915022) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3359067) (lf 8781587009179482718228) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 123156577779808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 1008916278968844360) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 17180647484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080563219) (lf 10939924510) (lf 7231916403891613597738) (lf 2080563219)) (node (lf 4362592287) (lf 1117015862554853472) (lf 4362592287) (lf 4362592287)) (node (lf 1007691) (lf 918839882200645678) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 7231889363602151653384) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11342749829) (lf 116561319460894) (lf 9002947953457562779696) (lf 11342749829)) (node (lf 13893181639) (lf 7527172385566955733016) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 9298167925027583557696) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 936826793187459084) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 6494019603950962294798) (lf 2617368583)) (node (lf 61027123585063) (lf 1008922877850550356) (lf 1153049060707205182) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 1008918473160097822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 950357389050527782) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3178857) (lf 1044925280483246116) (lf 9961593105863866925062)) (node (lf 7010591510958326464662) (lf 105562780467246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729171) (lf 1117015864165466208) (lf 729171) (lf 729171)) (node (lf 16846348531) (lf 765686706262343688) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028832560988168) (lf 13087408240) (lf 7231979454286396899370) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 1134990677302820888) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321749) (lf 116555749425198) (lf 6510321749) (lf 6510321749)) (node (lf 9187586568371679461560) (lf 6789203534629336137736) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1035920284480454790) (lf 109964250382408) (lf 1153025970157371442) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 9298086838244058185752) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1117002666804641864) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 855775192826560524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3473729) (lf 1044913185855340558) (lf 9740205143286557491204)) (node (lf 105564995944592) (lf 83572547764248) (lf 8781713142954398154832) (lf 105564995944592)) (node (lf 53331750412365) (lf 11544100910) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 140751649718314) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11879456905) (lf 3482023) (lf 8781713118765142343716) (lf 11879456905)) (node (lf 12416639129) (lf 1135007171320184886) (lf 12416639129) (lf 12416639129)) (node (lf 2023635) (lf 1008906383632629814) (lf 2023635) (lf 2023635)) (node (lf 16712114419) (lf 7674485120582419595272) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269907) (lf 878307490654584856) (lf 7231925414389403238448) (lf 1269907)) (node (lf 565315) (lf 900814493675225112) (lf 565315) (lf 565315)) (node (lf 794719) (lf 918834387058524214) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 936823494652952584) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101716168319113) (lf 123158389948512) (lf 7674728341350577111096) (lf 101716168319113)) (node (lf 128107132035209) (lf 112161460944926) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 9298167932724164952142) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 1098975073886666764) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 936849882931986444) (lf 90119)) (node (lf 128104984289417) (lf 136350985551939) (lf 8560226100085774745656) (lf 128104984289417)) (node (lf 8560262142083443769480) (lf 138549740404766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1135023662652325972) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454791) (lf 3195205) (lf 1153025967741452302) (lf 92918464454791)) (node (lf 16308953267) (lf 927825095786348568) (lf 1153052362060709992) (lf 16308953267)) (node (lf 53331750395977) (lf 116559776645204) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 950367285326413872) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 3228021) (lf 792724797909237798) (lf 1204243)) (node (lf 136901614297257) (lf 1008911879311720512) (lf 136901614297257) (lf 136901614297257)) (node (lf 1108004269683425430) (lf 918839888643194944) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 139104933028053) (lf 6493920521460625080328) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960965571011592206) (lf 918841536568459288) (lf 7010591507102250238000) (lf 10551960965571011592206)) (node (lf 1663171) (lf 94568201453592) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1008906379606097974) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224768237) (lf 140746615652360) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1335435) (lf 3260709) (lf 1071964470836232204) (lf 1335435)) (node (lf 97318390292645) (lf 1116999922186387510) (lf 1044942872669356092) (lf 97318390292645)) (node (lf 42336231399437) (lf 116553870065694) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 116009885581324) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793767399556) (lf 3490127) (lf 7231916391796985692180) (lf 7379454317793767399556)) (node (lf 134152365310100) (lf 9664593950) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085524113) (lf 1116992774421282870) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503521126143666995246) (lf 1071972722139840568) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14295441557) (lf 3441021) (lf 8781505954281794551846) (lf 14295441557)) (node (lf 4093992987) (lf 1135019265948090444) (lf 4093992987) (lf 4093992987)) (node (lf 15101272265) (lf 1117009267364134996) (lf 15101272265) (lf 15101272265)) (node (lf 16712130791) (lf 6272640657369000624136) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351843) (lf 11544059934) (lf 8707718983484380266544) (lf 1351843)) (node (lf 8412670172896167502018) (lf 8264961083723387158552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 7822347334334842257472) (lf 876611) (lf 876611)) (node (lf 16846282943) (lf 8707908112678497615880) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 7010501416418004992014) (lf 10000343173)) (node (lf 61026184060967) (lf 109964249923656) (lf 140753461166140) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 105560632983582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 1062965520066510862) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1207006482449645572) (lf 3408225) (lf 7674593222366639472676) (lf 1207006482449645572)) (node (lf 105015777091751) (lf 100067102031926) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1008918477992099916) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 1098994320709419076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12282175639) (lf 105562780467235) (lf 8560090984400371990570) (lf 12282175639)) (node (lf 4228309023) (lf 92369177526296) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 1116998268757737518) (lf 1810635) (lf 1810635)) (node (lf 141303956300009) (lf 6567833598545164107784) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1368103) (lf 136350381572126) (lf 1153049059767681072) (lf 1368103)) (node (lf 15503777927) (lf 9150485864056349065240) (lf 15503777927) (lf 15503777927)) (node (lf 1990819) (lf 8265060189303468556360) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1044916484389896204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 7231916388498450808846) (lf 13355786375)) (node (lf 167130062790702) (lf 1117015863829921888) (lf 1153035866970128452) (lf 167130062790702)) (node (lf 114912858267791) (lf 113257214492702) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 950356289807319082) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174434898054) (lf 3342697) (lf 8560145024297365651492) (lf 79174434898054)) (node (lf 9076653868811560468630) (lf 123154966773806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 105564659515438) (lf 974931) (lf 974931)) (node (lf 66528306159701) (lf 882780298318807048) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268876937) (lf 89620398456856) (lf 7674728333653995716650) (lf 10268876937)) (node (lf 106115691389105) (lf 900812294651969560) (lf 106115691389105) (lf 106115691389105)) (node (lf 8389369933) (lf 138546787516462) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 828737102253850632) (lf 1024123) (lf 1024123))) (node (node (lf 92919941079177) (lf 138549740724348) (lf 882806686598266936) (lf 92919941079177)) (node (lf 128106595147973) (lf 1008889886931681304) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 954875278705459276) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 936842186350477324) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3424537) (lf 104457765879820) (lf 548875)) (node (lf 8560081976655523119240) (lf 107215269134382) (lf 1153035866164822072) (lf 8560081976655523119240)) (node (lf 7181279307) (lf 109962706092062) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 9298276029010826690656) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454789) (lf 3342661) (lf 8560226076996030562318) (lf 92918464454789)) (node (lf 12416606357) (lf 1116976280136253464) (lf 12416606357) (lf 12416606357)) (node (lf 12396716465226540220488) (lf 138550009200764) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104127393965) (lf 1098994319367241776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 3277175) (lf 8707655927592038826022) (lf 12013707411)) (node (lf 16711688377) (lf 918844284810657864) (lf 16711688377) (lf 16711688377)) (node (lf 8120901717) (lf 105564659908672) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 7674512142180183867400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572064459407374) (lf 954852741401444376) (lf 8781478938181588418608) (lf 86441664369572064459407374)) (node (lf 55531042054213) (lf 900803493190025240) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 7527172407557188288576) (lf 15101272273) (lf 15101272273)) (node (lf 9445872513900345131228) (lf 8781505937789120135176) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 140751447654412) (lf 7158066364012550996100)) (node (lf 96768634470564) (lf 927848738507571264) (lf 140750642249788) (lf 96768634470564)) (node (lf 59929625468997) (lf 138546786975774) (lf 59929625468997) (lf 59929625468997)) (node (lf 13282196222757368004680) (lf 14160461836) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885787659) (lf 3391829) (lf 882786895388966932) (lf 2885787659)) (node (lf 31339772796967) (lf 11275468846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229322158224) (lf 954868685393788992) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16040911055) (lf 116012436029500) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 3383707) (lf 1153035864956862502) (lf 14295408773)) (node (lf 11585104751533024952346) (lf 1117005966950203470) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 14564270233) (lf 1135030262943416416) (lf 14564270233) (lf 14564270233)) (node (lf 2023655) (lf 7674593206973476683784) (lf 2023655) (lf 2023655))) (node (node (lf 1351717) (lf 100066497314846) (lf 8560172052492199690288) (lf 1351717)) (node (lf 8412670172895966150788) (lf 7527136356769936703512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 9298086860234290741312) (lf 1925349) (lf 1925349)) (node (lf 140754267521214) (lf 1153051256106614792) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 13221666949) (lf 3162419) (lf 8781388847497343172622) (lf 13221666949)) (node (lf 34637770743847) (lf 1008918479804039244) (lf 8781532989073698357310) (lf 34637770743847)) (node (lf 1062970472097464516) (lf 927851479636181022) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1925227) (lf 936830091924209684) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3514795) (lf 7674638258362913259556) (lf 1171471)) (node (lf 135802102669479) (lf 113261241565262) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 954876381975183438) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488242360368) (lf 1071986467847127148) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253401) (lf 109964250185800) (lf 855777391849996330) (lf 1253401)) (node (lf 12886466742) (lf 900803493189894168) (lf 12886466742) (lf 12886466742)) (node (lf 2056403) (lf 1117002666804314158) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 7231916385199915925512) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10847144912192639614982) (lf 100066832859171) (lf 1153052358302613552) (lf 10847144912192639614982)) (node (lf 40136939708425) (lf 918817894384107544) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 927851481917931592) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 882795691481792524) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 8781442890692871716878) (lf 11208417415)) (node (lf 167133284139057) (lf 136352529055856) (lf 9003074065242245660740) (lf 167133284139057)) (node (lf 1071971074416656582) (lf 116555749425182) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224444023324234301610) (lf 950363986388828202) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113259295359110) (lf 3309933) (lf 1153029267752779812) (lf 113259295359110)) (node (lf 66524279136281) (lf 864791193677463606) (lf 66524279136281) (lf 66524279136281)) (node (lf 974871) (lf 123156845821998) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 1071931485486940168) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14563877001) (lf 94568939978776) (lf 1153035865225297962) (lf 14563877001)) (node (lf 17248559295) (lf 1008898685709058072) (lf 17248559295) (lf 17248559295)) (node (lf 1843421) (lf 7822284278442500816950) (lf 1843421) (lf 1843421)) (node (lf 16980599027) (lf 8560117987306438590472) (lf 16980599027) (lf 16980599027))) (node (node (lf 128104984289447) (lf 105564659515427) (lf 140749836877880) (lf 128104984289447)) (node (lf 128107132035269) (lf 1134990677303492632) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 9150593979034708475980) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 96761050169356) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 129749620326412) (lf 1204357)) (node (lf 1400875) (lf 123158389325870) (lf 1153052358839484472) (lf 1400875)) (node (lf 15772262603) (lf 11543642142) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 950357387037261832) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187435657) (lf 3457353) (lf 1153035863346249742) (lf 110511187435657)) (node (lf 16443138197) (lf 9664053278) (lf 16443138197) (lf 16443138197)) (node (lf 123709085573325) (lf 113260972589102) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135037413930401964) (lf 950367285460631602) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46730922074117) (lf 3449251) (lf 8781478932684030279718) (lf 46730922074117)) (node (lf 136902151184553) (lf 109960827371592) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288921) (lf 1117002670294368328) (lf 6510288921) (lf 6510288921)) (node (lf 9298276040563618513108) (lf 6789140484234552836104) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1581201) (lf 1008913529116033048) (lf 936845484885508144) (lf 1581201)) (node (lf 97926681115941660810297348) (lf 83570400280600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 900825486107148352) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 8560172030501967134728) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 1099008059235991564) (lf 2483101701)) (node (lf 129753983303844) (lf 1008913531800387648) (lf 140751447654460) (lf 129753983303844)) (node (lf 100344827885064449117683724) (lf 100063074762782) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136904835915945) (lf 950350790370050062) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403045515) (lf 3359063) (lf 140747420958740) (lf 10403045515)) (node (lf 31339772698647) (lf 112161461502028) (lf 31339772698647) (lf 31339772698647)) (node (lf 942163) (lf 1135012670488936512) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 134154579509308) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 89620399390744) (lf 1153052357631524902) (lf 2080579607)) (node (lf 1564735) (lf 1117009265485086804) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 954863182198259758) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 6789167505832317108232) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1315106069256880132) (lf 109964249595934) (lf 8560226095687728234544) (lf 1315106069256880132)) (node (lf 4899528711) (lf 864774698855563288) (lf 4899528711) (lf 4899528711)) (node (lf 1925351) (lf 9298113881832055013440) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 747675606019325964) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 7674593210272011567118) (lf 1006706695)) (node (lf 61027123585067) (lf 1008919579315667022) (lf 8781587032269226901566) (lf 61027123585067)) (node (lf 61028197523471) (lf 1117002666804314142) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960491) (lf 950363985986175012) (lf 7449960491) (lf 7449960491))) (node (node (lf 43433863667727) (lf 3260771) (lf 7674674287159932289060) (lf 43433863667727)) (node (lf 135801968418983) (lf 136350985748600) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 116559507750996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 140753864646772) (lf 7852679219) (lf 7852679219))) (node (node (lf 48932092846089) (lf 123156242235488) (lf 1062942977796046890) (lf 48932092846089)) (node (lf 35738356228145) (lf 1008889885857398808) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056347) (lf 1008919572671741998) (lf 2056347) (lf 2056347)) (node (lf 9445854497302812360920) (lf 8781442887394336833544) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 127005875298439) (lf 105564391891008) (lf 7674701316454277955634) (lf 127005875298439)) (node (lf 44535120437257) (lf 8265069170114444247064) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 9298113886230101524552) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 1071946878649925644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 1153022669206519822) (lf 40133852209159)) (node (lf 106114751733905) (lf 83572547633176) (lf 8781695128555888640080) (lf 106114751733905)) (node (lf 1071970524325265550) (lf 1135030259721961502) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727060930661) (lf 1062965521945559082) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11879456911) (lf 3342703) (lf 9002947946860493013028) (lf 11879456911)) (node (lf 1405189058262908952) (lf 1008906381753581622) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 2023641) (lf 900819992575541302) (lf 2023641) (lf 2023641)) (node (lf 13724936103172250566740) (lf 6493893499862860808200) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 2080595987) (lf 819738699561877528) (lf 6789203556619568693296) (lf 2080595987)) (node (lf 17248559281) (lf 94568200912920) (lf 17248559281) (lf 17248559281)) (node (lf 16980353229) (lf 9150485880549023481910) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1153022668803866632) (lf 2072701) (lf 2072701))) (node (node (lf 101716705222821) (lf 109964250415176) (lf 8707718987882426777656) (lf 101716705222821)) (node (lf 128106595131529) (lf 100066832859166) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 9298276018015710412876) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 1044931877552914444) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 936853181466918924) (lf 1204359)) (node (lf 128654404575394) (lf 864791194952532022) (lf 1062953972912341052) (lf 128654404575394)) (node (lf 8634004080183119200394) (lf 105557411610654) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129454243913) (lf 116007604027400) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7379382255801213173892) (lf 3490125) (lf 1153051256509267982) (lf 7379382255801213173892)) (node (lf 16443023509) (lf 112159850332190) (lf 16443023509) (lf 16443023509)) (node (lf 123709085573265) (lf 138549740404782) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856929871) (lf 116010825252920) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220755) (lf 3219847) (lf 1062940778772791334) (lf 1220755)) (node (lf 4228358187) (lf 954875280852942924) (lf 4228358187) (lf 4228358187)) (node (lf 15101272277) (lf 113261241303118) (lf 15101272277) (lf 15101272277)) (node (lf 8121147447) (lf 7674584199774221926408) (lf 8121147447) (lf 8121147447))) (node (node (lf 303139) (lf 1135014318682636312) (lf 140749300006960) (lf 303139)) (node (lf 112713432342661) (lf 7379517368183718068248) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 8265060184905422045248) (lf 876647) (lf 876647)) (node (lf 17249001711) (lf 8707800026287440527368) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7674512145478718750734) (lf 4630618117)) (node (lf 26941189349391) (lf 1135014321366990912) (lf 140753058463804) (lf 26941189349391)) (node (lf 130305886871749) (lf 918839882200645662) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 950360685974847502) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 3391835) (lf 9002947938064399990804) (lf 13624500363)) (node (lf 93696104703966975552176150) (lf 11275468912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990867) (lf 109962437984328) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 950373883335802942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563207) (lf 13087408158) (lf 7674638261661448142890) (lf 2080563207)) (node (lf 35738356211759) (lf 1135030261064368224) (lf 35738356211759) (lf 35738356211759)) (node (lf 614427) (lf 927847081589604398) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 7674611221371986198536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15369314469) (lf 123156241842206) (lf 1153035865627951152) (lf 15369314469)) (node (lf 15503794375) (lf 7600959361861928157208) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 1116998268758130752) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1044913185854963724) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617434119) (lf 3211577) (lf 765690006005432334) (lf 2617434119)) (node (lf 61026049777679) (lf 116561319690324) (lf 1153051259730493502) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 112157702848542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 950360687585460262) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105864873598986) (lf 3211625) (lf 1062939679261163556) (lf 9961593105864873598986)) (node (lf 9076653869361651925158) (lf 109960827043886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 1135030262674980960) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 792708304429219848) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893333) (lf 136350381768824) (lf 7674701312056231444522) (lf 10268893333)) (node (lf 1441187619047702584) (lf 94569275523096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 1135023662652096558) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302006923448) (lf 801715504489578504) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8486322021408760414342) (lf 116561320149076) (lf 1153035865762168882) (lf 8486322021408760414342)) (node (lf 99135754527527676485877828) (lf 8265096191712208519192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1135017065582559304) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1062940778772611084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989884648439812) (lf 3506497) (lf 1062927584633257998) (lf 1188989884648439812)) (node (lf 105564995911824) (lf 819738704729260056) (lf 1153051260938453072) (lf 105564995911824)) (node (lf 62127843434573) (lf 100067102228534) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788191944845590604) (lf 950357389721616432) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026940553) (lf 3506545) (lf 1153052357497307172) (lf 14026940553)) (node (lf 16711622839) (lf 900825488254632000) (lf 16711622839) (lf 16711622839)) (node (lf 1728663) (lf 100067101769782) (lf 1728663) (lf 1728663)) (node (lf 139104664576213) (lf 8707502788712033533960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269899) (lf 900809545872900120) (lf 7674647272159237783600) (lf 1269899)) (node (lf 581699) (lf 918828892184739864) (lf 581699) (lf 581699)) (node (lf 778319) (lf 9298077847537477845046) (lf 778319) (lf 778319)) (node (lf 14020088513050675216444) (lf 1044909887320457224) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521160357) (lf 11544060016) (lf 8707746009480191049784) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 116559507521566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 1117005965339525198) (lf 7449927751) (lf 7449927751)) (node (lf 3293455) (lf 140749299908620) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 1062950674377408524) (lf 155655)) (node (lf 128105521160329) (lf 136352529481848) (lf 8707800052675719594040) (lf 128105521160329)) (node (lf 8560262142083443753096) (lf 11543101470) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 9298276022413756923988) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499207) (lf 3227973) (lf 7674728318260832927758) (lf 110510650499207)) (node (lf 133602945163411) (lf 954846693550620696) (lf 1153055660595642472) (lf 133602945163411)) (node (lf 62127843418185) (lf 123156846411872) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 936845485086998576) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3277173) (lf 7010555472807673069606) (lf 3422724115)) (node (lf 136901614297241) (lf 105562780860480) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777753) (lf 927847087897952320) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 666607515668217864) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 927831143637172248) (lf 7231952435987167510576) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1116987275789402136) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 9150593966940080570422) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245805) (lf 7231979435594699227144) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3309861) (lf 140750642249740) (lf 1597579)) (node (lf 130304007577771) (lf 900825489529700416) (lf 1062957271447273532) (lf 130304007577771)) (node (lf 59928820162629) (lf 123151745138718) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642313) (lf 116010288283660) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3539279) (lf 7674638249566820237332) (lf 1138699)) (node (lf 134152767963284) (lf 136349106503710) (lf 134152767963284) (lf 134152767963284)) (node (lf 1008921229322191048) (lf 1135007172930797622) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 110620845065368920025317422) (lf 1098994319904112696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876933) (lf 3473789) (lf 1153025969352065062) (lf 10268876933)) (node (lf 8254890027) (lf 954876380364570702) (lf 8254890027) (lf 8254890027)) (node (lf 16711950553) (lf 1135023665873649748) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 6494001586253917896712) (lf 16712130743) (lf 16712130743))) (node (node (lf 1368227) (lf 13087637534) (lf 8781505959779352690736) (lf 1368227)) (node (lf 7822338331541218279556) (lf 819738702581776408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 8265069192104676802624) (lf 942147) (lf 942147)) (node (lf 16577847487) (lf 8781695088973470040072) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 7231862345302922264590) (lf 11074084997)) (node (lf 34637904994319) (lf 1117002671837872200) (lf 140753863868476) (lf 34637904994319)) (node (lf 990906280989769924) (lf 1116998268757737502) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150634525732254580904) (lf 140751649488910) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 147339658502154) (lf 3440993) (lf 1153012775078117412) (lf 147339658502154)) (node (lf 105015777091735) (lf 105564660170816) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 112161461239884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 140751649931332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 105564056191040) (lf 8707664936990316838954) (lf 12282159251)) (node (lf 4228243487) (lf 94568200781848) (lf 4228243487) (lf 4228243487)) (node (lf 2056413) (lf 1135012667535654958) (lf 2056413) (lf 2056413)) (node (lf 141303956283625) (lf 6789194527430081380360) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10846928735012479320070) (lf 136352529055774) (lf 8781713125362212110384) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 9298059816646293913624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 918844282663174216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195139) (lf 140747420631052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 7674638246268285353998) (lf 10134610055)) (node (lf 1369155863667154990) (lf 1117015865977405536) (lf 8781695121958818873412) (lf 1369155863667154990)) (node (lf 131405666967695) (lf 1117005965339246622) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 950357389318963242) (lf 16040943787) (lf 16040943787))) (node (node (lf 927820697673220230) (lf 3178861) (lf 1153025969217847332) (lf 927820697673220230)) (node (lf 1515577) (lf 9664593966) (lf 1515577) (lf 1515577)) (node (lf 679959) (lf 109962706092078) (lf 679959) (lf 679959)) (node (lf 68727329415253) (lf 936823494652559368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12416393365) (lf 107212584501272) (lf 8560172049193664806954) (lf 12416393365)) (node (lf 12953575609) (lf 918826693161484312) (lf 12953575609) (lf 12953575609)) (node (lf 15101305045) (lf 1135043453861691438) (lf 15101305045) (lf 15101305045)) (node (lf 1007731) (lf 7010591485112017682440) (lf 1007731) (lf 1007731))) (node (node (lf 128104447402149) (lf 138551552704636) (lf 936849882932019256) (lf 128104447402149)) (node (lf 110514274869385) (lf 9150593950447406153752) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 9150539935839179931724) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 1044928579017981964) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 107756703416332) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 109964249595950) (lf 8781695115361749106744) (lf 8560118005452542083208)) (node (lf 5167996939) (lf 112161729380382) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 1135043453861691504) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 3162439) (lf 8707800029585975410702) (lf 110510650499205)) (node (lf 16443187379) (lf 1134990678645768216) (lf 16443187379) (lf 16443187379)) (node (lf 12396716473473078771784) (lf 105564391079982) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1135037413930598604) (lf 140751649767472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 8781442903887011250214) (lf 7748434236364146507923)) (node (lf 12416524441) (lf 927851484065415240) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 1116998272247857216) (lf 5973385241) (lf 5973385241)) (node (lf 16980549861) (lf 8781316786604770230280) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253521) (lf 954846689523949592) (lf 1153022671488221232) (lf 1253521)) (node (lf 55531042086981) (lf 918817891967942680) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821465) (lf 7600959383852160712768) (lf 17248821465) (lf 17248821465)) (node (lf 1153060609606975724) (lf 9002866866674037407752) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1099005860212703244) (lf 1089541)) (node (lf 1062946280693907620) (lf 954868685058244672) (lf 1044949469739221052) (lf 1062946280693907620)) (node (lf 51132458639373) (lf 864791188308672542) (lf 51132458639373) (lf 51132458639373)) (node (lf 13282196226605860044872) (lf 116011227922444) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5033271307) (lf 3424597) (lf 936830091722719252) (lf 5033271307)) (node (lf 65424767508531) (lf 100066833596470) (lf 65424767508531) (lf 65424767508531)) (node (lf 1008921229187940496) (lf 1008911880922333248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 131407344877774) (lf 127557509644348) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1745045) (lf 107215269134371) (lf 1153049059096592422) (lf 1745045)) (node (lf 11585104751532353863706) (lf 1135020365459718222) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16711884953) (lf 136350985551984) (lf 16711884953) (lf 16711884953)) (node (lf 2023607) (lf 1153012773199069192) (lf 2023607) (lf 2023607))) (node (node (lf 160531180961796) (lf 107214597963806) (lf 8707746005082144538672) (lf 160531180961796)) (node (lf 1630279) (lf 7600923333064909127704) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885)) (node (lf 140753999085758) (lf 9003083039456151584776) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 13221798021) (lf 3195187) (lf 1153011674090078222) (lf 13221798021)) (node (lf 25841409253391) (lf 112163273179212) (lf 1153029269497610302) (lf 25841409253391)) (node (lf 1062970472298815684) (lf 954873077803057182) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449976939) (lf 950352990869733412) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603750411) (lf 3539297) (lf 8560081973902582349860) (lf 25840603750411)) (node (lf 105015642841255) (lf 116559776448596) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 1008919577503727694) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312604388730732592) (lf 1099008059235991635) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13745439023113) (lf 112161125957708) (lf 882798990016872490) (lf 13745439023113)) (node (lf 1581121) (lf 918817891967811608) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 954875276826345518) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 7674638242969750470664) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88859811120685952352403462) (lf 100066833752118) (lf 1044932977064640562) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 9150503878454858579992) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 9150512912042392404040) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 936838887815544844) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 1153018271159943182) (lf 13356032135)) (node (lf 106114751766697) (lf 138546787516483) (lf 1153051260133146692) (lf 106114751766697)) (node (lf 936862535504150670) (lf 1135023662652096542) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1941613) (lf 950367284923760682) (lf 1941613) (lf 1941613))) (node (node (lf 9731956873) (lf 3342701) (lf 8560226089090658467876) (lf 9731956873)) (node (lf 66524816023577) (lf 900819990696493110) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038938879508502) (lf 136350985551918) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724936103172250681444) (lf 140746615259144) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139161) (lf 107213927677976) (lf 9003056036550084984874) (lf 14564139161)) (node (lf 12953526449) (lf 92369178198040) (lf 12953526449) (lf 12953526449)) (node (lf 14832804045) (lf 8265006136212335362102) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 8707691939896383438856) (lf 16980599019) (lf 16980599019))) (node (node (lf 101716168335497) (lf 105564660326464) (lf 7231979461982978293816) (lf 101716168335497)) (node (lf 114912455598217) (lf 9298275989428408090648) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 9298167931624653324364) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 855780690384781324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 130849266171916) (lf 1335429)) (node (lf 10994736874783047434250) (lf 13087146030) (lf 882809985133166652) (lf 10994736874783047434250)) (node (lf 13758980235) (lf 136350985551902) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 828737103797354504) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261177481) (lf 3490121) (lf 8781695092272004923406) (lf 110512261177481)) (node (lf 12416491669) (lf 100065222246430) (lf 12416491669) (lf 12416491669)) (node (lf 114912858316945) (lf 116559507521582) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298226494919463764140) (lf 1062965522482430002) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1243006692703223812) (lf 3506553) (lf 855775192826740774) (lf 1243006692703223812)) (node (lf 136901614182553) (lf 1117002668415320136) (lf 136901614182553) (lf 136901614182553)) (node (lf 8120901705) (lf 954875282731991116) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 738665109706276872) (lf 2023543) (lf 2023543))) (node (node (lf 1843345) (lf 107212585173016) (lf 1044931877553012784) (lf 1843345)) (node (lf 97926681115943859833552900) (lf 1116976278525034520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 9150485886046581620800) (lf 876645) (lf 876645)) (node (lf 1153060609204256988) (lf 8781532959386884407304) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 140753326931980) (lf 4630585349)) (node (lf 129754184655012) (lf 105564055928896) (lf 1062977062656868412) (lf 129754184655012)) (node (lf 100344827939109294114947084) (lf 1116992771199516702) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 950352989393338382) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 3424599) (lf 1153025968144105492) (lf 11476787339)) (node (lf 65424767508519) (lf 113260973129806) (lf 65424767508519) (lf 65424767508519)) (node (lf 679955) (lf 918844286421270600) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 17180549180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910023) (lf 83572547936280) (lf 6789194546121779052586) (lf 1677910023)) (node (lf 4362592311) (lf 1135023663994601556) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 1008906378532012078) (lf 1007709) (lf 1007709)) (node (lf 66528440393785) (lf 765686707470549000) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11611218085) (lf 112163272884254) (lf 8707800048277673082928) (lf 11611218085)) (node (lf 5302181895) (lf 9150449835259330035736) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 1008911877164236864) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 792711602964119564) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8707610878401625505806) (lf 2617319431)) (node (lf 61026049810447) (lf 1117005970372755534) (lf 1153035866567475262) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 1135017065582231582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255266859) (lf 140751649669156) (lf 8255266859) (lf 8255266859))) (node (node (lf 9961448981879698046982) (lf 3309923) (lf 9002839860469435924516) (lf 9961448981879698046982)) (node (lf 105015642742935) (lf 138550009004156) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 1135023665605214292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 639585914816921608) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 123158389719136) (lf 1071950177185005610) (lf 10330573011789929414664)) (node (lf 35738222010417) (lf 83570400149528) (lf 35738222010417) (lf 35738222010417)) (node (lf 1126020867216195738) (lf 1135020364117164078) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 9445854497302812360888) (lf 9002803816279254106120) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 819747502366670982) (lf 105564391104576) (lf 8707718984583891894322) (lf 819747502366670982)) (node (lf 57730333745221) (lf 927825093638864920) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693605) (lf 9150593976835685220424) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 792724797103849484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 855761998687207438) (lf 40133852209157)) (node (lf 105564995944616) (lf 92369178460184) (lf 9003056057440805912656) (lf 105564995944616)) (node (lf 1712209) (lf 136347495825438) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 1071972721200316458) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14026940559) (lf 3375473) (lf 1153035864822644772) (lf 14026940559)) (node (lf 12953526455) (lf 100065222721590) (lf 12953526455) (lf 12953526455)) (node (lf 1777815) (lf 918834391085056054) (lf 1777815) (lf 1777815)) (node (lf 139104933028083) (lf 6789041405042750504968) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080595979) (lf 878301993096364056) (lf 801737494722134064) (lf 2080595979)) (node (lf 1153027620231119024) (lf 819749700382408728) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810637) (lf 9298059833138968330294) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 855758700152324104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121808009) (lf 112161730093132) (lf 8781505964177399201848) (lf 97318121808009)) (node (lf 128107668971721) (lf 105564391079966) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986815079) (lf 9298113889528636407886) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 1062946276330831884) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1044939574134423564) (lf 1335431)) (node (lf 1053936882281627786) (lf 878307492667850806) (lf 1071961172301299772) (lf 1053936882281627786)) (node (lf 1679437) (lf 109955994992670) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 936823494854443016) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454313395251101828) (lf 3359055) (lf 1153052356020912142) (lf 7379454313395251101828)) (node (lf 101167016476820) (lf 113259361976350) (lf 101167016476820) (lf 101167016476820)) (node (lf 123709085556937) (lf 864791195288076342) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856897103) (lf 950363987328352312) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295408787) (lf 3375485) (lf 140748628918310) (lf 14295408787)) (node (lf 4094058539) (lf 1008918476381487180) (lf 4094058539) (lf 4094058539)) (node (lf 14564368585) (lf 1117005968829251662) (lf 14564368585) (lf 14564368585)) (node (lf 13798705064518622167094) (lf 8707601867903835865096) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 319523) (lf 11275624478) (lf 7231979457584931782704) (lf 319523)) (node (lf 117111478853765) (lf 7527091320773662916632) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 918839884616663104) (lf 942183) (lf 942183)) (node (lf 17249001663) (lf 8781587002582412951560) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 1153002877996924942) (lf 2483200005)) (node (lf 61026184060971) (lf 918844288233209928) (lf 1071986461069115452) (lf 61026184060971)) (node (lf 130306155323589) (lf 927847081589604382) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 116008006680590) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 909820593553129611) (lf 3440987) (lf 1153035863748902932) (lf 909820593553129611)) (node (lf 93696104730989123407757334) (lf 136350717313144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728659) (lf 1117002670025932872) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1044951124778221630) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 10939924526) (lf 8560081977201117233194) (lf 3691241495)) (node (lf 35738356211743) (lf 136349106503792) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 954868679756480558) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 8560054936911655288840) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11611185285) (lf 123158389325854) (lf 8707908134668730171440) (lf 11611185285)) (node (lf 13490512007) (lf 7822320290746845429784) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1135012667536048192) (lf 1925315) (lf 1925315)) (node (lf 141304224751841) (lf 1071934784021839884) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 8560054940210190172174) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1117009268907638868) (lf 1153055657777070142) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1117004865827602462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 116009617293350) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105864873598982) (lf 3228009) (lf 140748494700580) (lf 9961593105864873598982)) (node (lf 9076653869361651925142) (lf 112159850332206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 136350717116528) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 828737101985054728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 136352529252472) (lf 8560145027595900534826) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 92369177657368) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389402717) (lf 1117015860944044078) (lf 8389402717) (lf 8389402717)) (node (lf 9445854496202495295672) (lf 7010564463514253410312) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1035927981061849222) (lf 123158389915744) (lf 1153049059901898802) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 954846691403137048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 9298276015816687157320) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 140748628738060) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 3522881) (lf 1071934784022216718) (lf 9740205143286557491204)) (node (lf 1466419) (lf 864774701003046936) (lf 1153052360450097232) (lf 1466419)) (node (lf 53331750412361) (lf 105564660367424) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429788193594314358860) (lf 950360688256548912) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 114910844559497) (lf 3539313) (lf 765703200144965670) (lf 114910844559497)) (node (lf 106115288719529) (lf 918839886764146752) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023623) (lf 1116992774689718326) (lf 2023623) (lf 2023623)) (node (lf 16980549875) (lf 8781289765007005958152) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269909) (lf 900827138058944536) (lf 8560090987698906873904) (lf 1269909)) (node (lf 614467) (lf 927836091439497240) (lf 614467) (lf 614467)) (node (lf 778271) (lf 9150512902146787754038) (lf 778271) (lf 778271)) (node (lf 14020088513050138345532) (lf 1062924286098374664) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104447385737) (lf 13087637616) (lf 8781532985775163473976) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 123156577386526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1008922872280514644) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 855781789896425484) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p39382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c354842d1f251aa61c0804f0be20ea2216c44f1e1a0f246bf92ff25e63dac39c85cd0dc2388c70f8e2106f60e1c02083d707960e5c27788b5116e1f7c3ec88c311424c5c98c86a91f3a10b42c18d271f461efc69046a991e217ec71185eb0d26193432d86611f3e3cf496492e10d52102c22c5319a5fe349298bc4d909ae15642b885670a4216147064883883e113c7868ee70072220c08c530f9f464bee3d08f9e9aff13042628f9311c30e0402785f10755200697f92f31ed61ce42e6844f1e1a23743e487ed100221ac48186f5098213147c98381009e17c41d68f7b083e3b9c19980391ed60ba408b88838016030a34ccf2d033e113c78692ff25e63dac34c81f91f36173439c85fb110613042628f930702013c2f883ab079218b446d88e10f8a1f44415885f080e016c98b8efa91073cb434c81f91f3617ec97f92f31ed61ce42e6930f1ec21b842278f0d034a38844418f930702013c2f892fb0c5218b41e483ab075215bc26a84f309ea148428e8d7f05e621743e489030dea1dd47d183750f8135fe7bd83811e5a3e6c2fd8f6b0e721734370819f069e3e8c1a887c11f121dd43cd87a10dea1e547cf8617120210f495087c508da0a144158d7f0d46072297dc19f11b623743e287c9105620042038001000e0462441c44f1e1a01041c3837b0d3207e47cd85fb25fe4bcc7b587390b9a067c44187c510560724203805b1df64c5c42e87c9110a240c1ca92fb0de94c5e7b582f3069e320a97dd2ff0eea4bec7ce87771ef54bee2f586910cb61984964488386f6173444188db12020e5c31486f5083e19dc3ba93188d33113c78692ff25e63dac9788f9306f6176402084c50d323e6c39c85fb25f61bd43ba931710561f1444188db072e18a420f867726331a547ce5317833e101c02d8efb01ea09e298ac7d5100d4bee48187c910ba0bcc1a782768d33113c78692ff25e23e4c26285d9261e3d8437081a50bca070c0098ee71a2e088498a8f3d0eea02b434c841f25f5345e7738f931c423e7422484311a2e15cc26c5315a5fe4bc47c9844f1e1a13142f2930f1ec206940e18ee7002617640cf82211e7a02b497d841f0d2616d4326865b0c863e7c39982510dea085c4809313923620da110c66104414c3e0cf844f1e1a4bfc9798f6b020e1b541568281109a1f144418901261e4bc47c9837b0bb2010426286f1072a4c4639987390792192c7cd530fa5fe4bcc7b582ad033e1b542278f0d020e0a0442787c9105a21343e2885b03f23e6c39c840705e6016c1a78efb190703d413d444fa5fe0694025844f1f3a17ac0e181f905220a747cd8f7b1ec23e842e68c830eea1a44330930d863e3cf267bc1a3000e014c14082a903b9320e36a81a325fe4bcc6418f6a889f3b9c02592ff25e63dac148829d1ef63d847d0877703461b542e9844f25e2320e0f081f91e5a3e6c15687390dde24043e2882b109a101c0038280889f3e847b0866f25fe4bcc7b581a51f261124218844f038607840fc8f2d1f360ab439c8cf71a361c9c17084f70eb5113e97f81bd19051126227854508914c1e95c8182a5ff4bfc7c985f104563e747bd8ee7044a3cf40df9301063e3d841498fa10ba63e843bb8f0d007202b43298e21260e4c2e33e80c9261323b43f9c8c10fe54c1e1c0841f07520eb4982c51f260715cc26a530185224bf297fcee7044a3cf4056822b1f3a3dec2ea843125f64bf618f8f60a5cf4b9c41b52fb807a0dec14882931e1a3e8426280c9072e4be63f792f79216221a973c7c525cd4bce0d292f300260a2c7b08f7b063e086c79e52f5815a0322979c1f5034a070c14585ad1ec23dec18f821d1e794bc60d2804f0be2070a674c0ad1dcd27de67489f704a2097479e8efb016e086a977c8e925db242c41152eb8bae00fc0da52e98cd602f411052e78fd60322469c7cd11a616a2972c667043d1a5634a85ad0d314b860d0805b049e072a075c92d102503a6074801b01d511e697292e1090e11e459552e5a5c22c5423e8b0ea5c70bac1778b609f4b4a1439c92149f2b3e547d284311dd14b8658d8b2109022c3296fc0570bf6072a96ecce119be1ba466a4f25a5ba3c9479882411e714b7696e8f2b04763c9a96ec24d04723d2a96dc64103f2177c11a52d9837e04ac15352d782fa02f42ab52d589e202d405c8556a5a702dc3308222a5a30d84967c913122a21e2966c58f0b1a1ea42a8846ca58f4b1c5fc489591f62252965cf2d1e9e08e479e52c9a59209447cf83d31f2d4b2679e83d31e754b1e60186271801192e32585ab0c914b1624a841308dd0f961f883e50a094b0e33386aea5830a242de8222880f17ec0e64401880e13cc20052bf8702133c2f683aca57b19943318556a57714b40b852b982f605f401652b7918a18c649188ac8c5f18c42ca862ea56b248c46248a5883611d23d1c5050f46155a3edc7db11494ace3d08592a5630c3c0948170a55f0eec209849308dd4ab61dd8472a5570eec24c846ea553127c2b48592a54f199c11152a5902624b440448a9910a247445446a78bea195435352a38bc21902950c6810d0e171a94fc6830d12171a94ec51b05da1cfa94dc33f25294a6635b86b3246d4a5e2bd85090ab6161a94ac13f030d4a4e7cf8f9d0d6a3d3a948c5150b054a3e0ce81b2a51b4a3401d80351dc94a367e680311e35) (ReplayFast.packedGroup 6 0x1ddc33e532b907620bc97053258eee3e723e1c7c3001d4c5e9888f3d05161f2298ac3571ef54c4698081cf1e9e069498880b702063bec561824b1f3e199c10e5311a6024c5a986c24704c94c060db826aa5ff20ac97ec91b108609923e3c7c7001d3d862f58690920b242c43649038cd2155a426c905121623a2408c903123a23723eec37b0bb213141cb459b8a3e1352221c443087a155a135c26b1ef6004c2cd8f6b037e0a2c7b0831f262e3cf23e8c91b10991e5e0ad878f8fba2042135cfa304d63e842cd8f6b0f1e1b543cb478f8b363dac3c7879785163d823c7d2fd0fa209ac7d08f7b1f3a1ddc2e981cf1e9e068c18d8f890f1e17942f88f9b1f261afc1bd879725f51e3e7bd878f1e1a041c1358fa125fa3e743bb85d31dce00e448484c1098a3e4c1c083ad0aea1e542a8844a92131bcc08c931512114bf62cd8f6b1ef606942f581c304520a2c537d2fd1e7923ae428890b10751f467bd826b1f42073c7a78f9d0eee1f447cd86bf19c1221e20f88868f2f193c2fa87968fa309ac7d08f7b1f3a1ddc2e9859b1ed6073c2f287510c860a2c2f986051ec23e7c94981a30daa193c53787978cf216a4473891b11a11e3e2cd82971ed5169e3c785470f2d166e7bd826b1f423b9c47585a70b2e166c2ec8f9325e208a479e92ff015a085c41b87c50fd61f449808f0c8fa33b9c05687cd807203022d3ce2104d63e842d3804b1e1a013c7c984c50f9a1dd4475804b009e06fc64286950ade13622d3cf7b11d6169c1148f3d26023b9c47585a704523cf405681a125fe3dec7868039063a1f4410b8d17906e1f144774887898213143f8c3ad1f251f467c48fa30caa4bea3e6c8eb0bd63b9c0e78f4f1ef60d5c1358fa11a2e221c2d3822905223cf497f8f0d034202b401c833310d221b443787c50f9a1f4441b89050fe2085c06485a3083e1bcc26084c51f264b261c083ac910f073c7a78f7b06ae09ac7d0802f009e012c7c98f0d06f61314199886d0f9a221c482839526221bd268bc2e704d63d8468b85a700960a8a68bc8eb1ef608a498649f780de1412475d2c9009e0e040e78f4f1ef60d5c1358fa11f3a1ddc68b81c10ba623ac20f83ad0d52130428f932505223d8436a89f70de54c96710930291d7073c7a78f7b06ae09ac7d08f9d0eee345c0e085d3066621b443787cd0fa22414475867d0cfe168c99253298ee21b7a993c6050c894b267c98ee71f3a10c41358fa1039e3d3c7bd835725923c341488f6108920c6c7c48fa306da32a2992c6ef0d7e4a4c3998f9b263b1814321531b91124c664798906a59310c401e837b0eee174c2628333072e4bdc4364d1784d63e8497885a71f26012c78684c51a2d27de48287cd10da0cca2d3c1cf1e9e06940e185e50bd63e6c7ce86bf191109ae7bd931d039e17bc2d3931904524b247a781a504d602dc95382231f3e16d49918f2d033e17fc14c82931ed63d841ab931b13ed4c8e03481da84d73b9c0e78f4f1df602a414e82991e1a3dac01c8357018209ac990c7ed123a211298ec5a7039e3d3c0d293211e5a4c740ed801b00d24a9c77d824b1f3d4c860e78f4f034a0914121931f9f3e3bec05b92a6a63b073c7a781a50b6a18441118f9f016e092c77d531b85520ab479681d703b2006c2da8222a633169c2f781a50386004c98bc1a50435169e2d38f7aa5ff3cf40e78f4f259608f497f80691df54bfe79e81cf1e9e0694965823f03b618447cf48ef8fd603023ebc7d711dd27de4fb8266a5e7246c41552c99f3a3d3c35f92931f363e8c6bfc6050e8e190a641c41f019127de42381c9105f1f3441748d98b521f5c46c49018f423e8a441c68f109f197432f8556900f20ac48d88429003171c01681d50b8e00b439887df82920b8a3ecc84304d1113e41682b5923a20e20e7d2ff034a073c0f087d51e7a113c7c482b5038600440eb82cf0f933d8418f8f7a889f1f240e742b5889e3c342f78fa125fe073c0f092f10bca10046bf92f31ed63e6c39c85c90b561f5479e87d91f2601041bd81a503b2076c02980691df602c434c8f89059e3d8408386d5001e1bc415a87c28fab07840d287d48fb3078497f81a503423cf43eac7d5038616b410e47d58022004c0ed85b5043d1f260f092ff034a1a6479e821d043616b400981c28d330c747bd42b59236240213bc60b0c85073e7bd81cf1f1209dc7d0831b0569073e13b8fa11ef6073c2d3cf3d05264bf20e7c2771f42073c2f78f2d033e113c78692ff25e63dac0d28699038607e41498f9b1ec2041c156821b014e02dc77d8ee700b600e4203882d0f921f1c427800f0b4e0a0234ccf9d034a004c027821f1dce3e4c2248667086227dc7cf442d909a246c42d41cf9e5a09dc7d08fa30bde067c97f92f31ed60dac3c486910c9a196c3308f9f1e7a17fc1288c831df602c402d821710721f2441681cf055a0ad61498f6084ef3cb497f92f31ed61a641588f89056a3e6c0fc8fa306d609da15bd3130fd50ad697f92f31ed60ac47c48f7b033e17ec15a87750eee3e747d185eb06d61a44326865b0cc23e7c79e825119063bec05892e1105a1f2441c8216856b4bfc9798f6b0bf61ce42e6844f1e1a200431683c91afe1bd448087c510564bfc9798f6b0e7217342278f0d0bf6200431683c91afe1bd448487d5100e241c3e88889120a1f343f782b7056a)) (q (ReplayFast.packedGroup 6 0x21a47c4400d85523b9c7bd81cf1e3a06741138f9d0bae00ec0da881f123620ac411890b0fde06ac11192a70cd23e7c36e8f89001a3cb416a87b0801b06ac2ff800c8dbb0aa40e78f1d007606741678f2d0bfe073433fc005018119ce0e78f1d033a089c7ce85d71dce00ec7bd81b5103e246c415882511e6241c411890b11d206ac08682951f421ddc33f888b1f12237479686dd05520a143398223254e16fc7cf802d0bfe014c0e64673839e3c740ce82271f3a175c773803b036a208c48588e9103e246c41581ab004e086433985f30b3a17ec2e3867d1f3610c42f18f928dbb04340d58e2105124b0436886dd017a02ec37785570e663e8c2bc856d06d61f0246ec1ab059e0a2496085b70036077a445c777039e3c740ce85d7007600247b581b51046242c4368351066521a60ce825b039119fe0e78f1d0bae004c0268f93086219f432682228cf302dc10f46498af21e421cbc37b08620e5a261d313103d0a36460888a80bb4bcc40f400d839e3c740ce882b03920c7412d8f3d254e3e7a004c05d1dce0024146800d1e590a360d582c3051200740eb400d9dce00241468f0d00ba073c78e819d051e3e842ed803f036a208c48587ef103e246c41581ab001a130c33985f30bf617fc7cd8f9f2586088c20d8023016e11bc14483bb05fa1922339c1ab039e3c740ce8223004602dc1448efb0552016c0e644c39dce3cf405680c0880f0d9413e400d9dce0a347868f7b00ba073c78e819d051e3e842ed803f036a209447988051046242c3f788e9103e246c415800d083e03042df85ad039e3c7401f81ab033a001400580ad02323cf426084c50cce3e4c7cf83ad0bfe00540e682a90511003632681cf1e3a176c06480ad1e7a19849964009851a3c347bd805d039e3c740ce828f1f42176c01f81b5104a23cc402882312161fbc410891d11ba207c48d88d1098606ac10181e905f23e6c79682890bf600540158105023213042628f93001216b432683ad0756107c1e480c90c5a003437285a8801313147c984c10bf6073c78e819d0bb600fc0da882312161fbc410891d11ba19cc064841f075a0e9c2f483c91f3a18b431587770dca00247d1405d839e3c740ce828f1f42176c1468f0d007e06d4411890b0fde3dec26185af0b7a170c36892cb040607a47cd8f2d1f46101c7ce805d0eea387a02ec1ab09860a347868f7b051e3e842d785bd0b861b4496582031f3607a47968fa3080e3e740e78f1d033a176c01f81b51046242c3f7881f123620dc41582e704fe3b9c33980c9083e1a4c1138f3d064e0c741928f8900ba094497d4673814e02b49884407839e3c740ce85db007e06d4411890b11d217ec41288f3120e208448e88dd0eee1bcc26084c51f2619fc7738009839e3c740ce803f036a208c48588e90cf23e7c2fd886d0fde207c48d88d110560ccc2038009000a16a433980c8880f073c78e819d080e0cdc434467f8c5619fc1e4841f074919e63588678a597130c1468f0d1ef60a3c7d092cb0e660a140e78f1d033a176c01f81b51046242c41288f31f460dc418c814d100a1fbc9928ee6a65f0efc0165325822e002c06052cb8da216f42d781cf1e3a06742ed803f036a209447989071046242c3f786ef0eea1ddc7ce8e1f8d1e1a4420f82271dce4bd479e4ce986f613141ca44c389860b0c7a781ab25964c5c1118f3d19d216dc0ec83091ef60c741a68f8899d34b2c0d582c3262e088c79e8e1f051200740eb81df19d207c42f98611103e3e6c7cf891b0d72195447886a4a62f06ac2da85bd03be007414452cb8586388e0d58e229c3f06ac70f8e238036008c0ef85b70511387e0d58e1f03be007403482891df616f411e93109c3f16d430882231f3e08fc79e44c39e9e06ac79684c304864b2c122931e8987130c48d881f19d3073c78e85a3051e3e8242ac1cf1e3a00ec77345a3833a176c0d844c39e5a06ac146828f1e1a3dec7d093171e7a0c747c48fa30f423e7c2ff8655266d01760e78f1d033a00fc0d7882511e6241c2ed8e231c3e33a410b859d0b4619640e481cb0dde1bcc02e871d09860aec2a08855124622f298bc1cf1e3a06747bd803f035e208c48588e90bb64cbc3338661264a4c5a997c1cf1e3a067401f81af1046242c3f78ee7262a3bec05b8222a62f3e747cf92930cf3193c33c531581520302988c2231e794c0628f8504a57f073c4808f1c94df00ec480c19d035d1f1601d875f833a17440da475780de077234cc04d257d09ae18e8f88839f09ac3e281e71f36073c2fa932e84cf1d5c27a875e839f3dec13587c503ce3e6c0f18f6b039e3d3c1ab8a6f05263e842e687390d323e24167930112023e7c35c82670c52211c46fc90b11bd4c063e293111e7a073c7a781a526011a6698886991e7929be9888a6ea60308fc11e8f9f1df618443e4c06903bd1f1698b93111e7a1f249888f3d0f8a4bf634c8f888f8b073c7b58f4f262a4ccc98881cf25963cb479e8f7b05263e8497e8f9d0ca61ddc3e29336a5fb09ac0e782110bca4bf432d93010d221e9434985750f421e4297ed333039e3dac98892cb1e5a3cf47a78f9f0caa4cd497e9337834220ac41b81cb000a085a99ac1cf262a3d3a3f6c91d0fd94cce79685ff265f3e7c9888f3d0d324cba434c7a11f111f163e2886906654cc69878f88a65f24047c4532d9f3a) (q (ReplayFast.packedGroup 6 0x3212451c8fb11454e063b587aaa6ff1c442b88790a6fb189c33b9236a6f7145c9bcc6270e81160e288848b0b054dde3058644a6eb13a41f053738ae213529a3c87510fa24b4466881311964d1c0c3530fa61e04d44678187103b220440e4857922a215a9b8c8c726db2454406533f8cee4a2a98fc7250e42171a95fc11f00593c367868186990b4c7c1ae4c8190ea21f449688cd1026232c0c385390b0d2aae95f8723155631fc3dd936d0eb214bc29085270a562d746428c871902156c2bd93712522230c496881317e204d499f5371891632229b7c139068a4daa99bc57b02f21614461892d026a0d1c99b536d95560c3463f5339a672204a9b5c5150af605e49a78186a6d3119c35753578ee61dc42e35329897a4ca240dc81b263e0d7a646c257233531f625c856f09a92aae63e87b3191a1ee4643855f15564afc9ab818f11862fc45ae9367925a04d440992caa6cb15dc0c1536389721352268c39909a14d5e2bd92970b0e32142838515097215cc9ab53618aee125c2098446a6bf04fc965535d8abe15ec43a88c3123e0d7c2c486c10efd4d6e204844ca69b12e42684c7d95561c8c95f934d0eb20b9c63e87ab2662321c9ad864919194d6e2bd8c89066a157c63d8263031e0d845ae887d0a2a23344658586a6b3233446553538af21e3263ec76b191a2aac9a68547032e321c2af857b0662153495f87230eb20b9c9a98c7d066e0d7443e88cd1196161c94b8515190a4d5e5ae9355824a13529a9d2bf0e464d4617e8758a69b14bc5ae8521190a149c9a68c86a69f4a940ac534da52e230c496881317e2029609a92ca8147028c00880a4a69718149a4c5df0c894afe55592bf031e2d729a3c4e10b0d4cd6131919ca6670ce463d52bfa6664afc2ad855f26694afe28a857b0b0e23144918921257e4d0463f86e126794d1637d87090b8d4d0e1318360a6830654555533f82f215fc0c3834718f54cf63b283310ef94cee2bc8792a67324b446153379026061a99acc850e0a3232405c50f0966202a999cc872663065c555532da52e0d74992c8cb263f233443e53118136100a987c5150b0d4bf6496887506b94bee1dd8404a59b248c49052cb8afe0cec0bc8186a58322cc46689290ef922b6456892311214afe3838c8c915f245445752b5896614242659293a56e4a5a405c4cb02b222b4491880a9f4318143d44f9d8efa161c7cdd2b512413e4e0c78aaa8e071bdc38185c69e5b233440d4f1d9196233448b4f0d86ba3bee409892d10e938863858e1f8a421d620d9c0430365241e28f857309a524162b7839909a523c6177851b02b5237620d92aa90d308f4841483780fa20ae415891b0fc1184e30a86130a09203e39787aa8eaf069c30a875686d7245c16ac8cd101d0a262ef8642801b17843214009801a3cf497e8009001a3cb40d7881f12363cf416a930e801b0a2477d80091e5a06bc40f891b11e200347a781ab016e4b4c11192a7252619347cf82450bfe1a92144c0091e5a06bc40f891b1056073c78e800d1e9e0674121883900b63cf40e582890bfe4cc2004c1af103e246c41b800d001206ac0e78f1d033a0dac7c482cf262e388c43482231df63cf4135930e90d301a43e4821303ad0dae0048f6b001a3d3c1aa828906d63cf2144c0091ed600347a78355051200347a781ab0492091c98f47f1856217fc43447c98c161f221b5c23b051306bc410891d108a0992006c1af103e246c415800d1e7a0dac7d1400d8fe200340d581cf1e3a067410d821d004602dc2de86670512237477d8f9f05523cb412e805b038d0dae3f8836b035e207c48d8837039e3c74006819d04f603d477d826b25f502ee05d855690472414411488b8a5614123f8cf89001a00247b58f7b06a21fc46728347181521be330821c8fe30dd47d143ad8bbe182c0f6864285ab19541d6426b8caa095c0588216801b06ac3f88f2d05aa01a40068f3d1ef621bc138888b04d6077a445c06910de16dc0e9888700460392443c1ab051121be0d581d704d70b3c13548558c1607b499142d5801a3cf477d82d504a6095c99842d5801a3cf405887f11e5a073c78e819d1ef609ac16781af103e246c41b82170caa3e7c30882d504de0d320d7c1cf1e3a06740d747f1801a3cf43f892fc9073016c127819d1072072c2ca859d0362130c2664839833a20ac416891b123a207c41c81b10b2e13320d7c855035d1fc63f8800d1e7a4c3c0e78f1d033a195412885ff075a072448d882d103e247441c821700064afa3f8c36905520d32377c0670a091b7627984f525991b46479886e8ce71dac3c844cd8162093c10b43ad84a217fc99b42d583560b3c0ec4219859e4c5a0dac727020b14ac31f875a801b00240d581cf1e3a06741138f7b1f3a3b9c2eb803b036a208c412890b11e623a440286731e1a08640068289004600540158105054e088c95381190b5a19347cf84c105aa19f433d87750d621c547d187471f350b5620f84310fe108660e78f1d033a175c01d81b5104a23cc483882312161fbc0d585af0b7a170c36886d904463e8400980a70eee1bcc44380c8801b0aa477381cf1e3a06741138f9d0bae00ec00481b51046242c3f7881f123620ac0d58e21001a004c01380a704320324153841f08623e4c2f683ad0752171c26685f30e620ef420285050c1618141688f2d1f3e) (ReplayFast.packedGroup 6 0x23ec159c69f0d3a16a438f88b905661f4c0ba93b6a0472aac5bc89f113da054c08987c306221fac42180c304ca3faa640cc8109aa06be5bc81971a1614546058135155627c44f68d090ab64f7c94888c705ce224c9b681570222044c08a81af1a0a0024077808d012e0e9c681838907be408c84383b5876a4ad698a80a90f961fba004c009039e0a7a0d7c9ef13e6107c2bb81af1dcf02140469306835f06bc7738cf7904e1fcc0654c81832e342c60584d516f214545558d090ab64f7c46188c501d6227c3188c811a0633dc68283890992131c08881530dc20c448fd92b18d520a9a67bcb791902340c03b8075026a107c67b84c9070e0f349b08d07257e23ca67bcb79026a2aac4f889ed02a6044c188900501961fbc3e5817701520612640c07316f204d455589f113da0f24295863f27a610142008d07075e0e1c47984c901a2034c496c033022601f4491c7c70fc5224623b83e31122224c44c88c70b0a342c251849d27a12476022804909a5246e0a4891580ca1412489c5670b252436370866f0ef1242e0a3802c91f715f49d748f5a5b6192a479c57d27a923962bd8c8091af15ec9a348d5834e33da468c515266d23362ad92b4836717740d9486f835221ba266c19f09990e5e2ea83969183067497548818a464ac20c4c57f0311071e0cf81c68b1715ec2c5428183460a020e5c19f039507260cf81c8842f068410b439386f60e4a1cac37b072906c60ce81b088b315f422c44cb8966132a263c4b3098d16262bd8588831b15fc0c641858afe06120c5c57f0315117e2be845e88bb15f422e44578afa115a22dc57d08b5219e44088668f9f23343e74897919a225a3e5c90b0f95200e48588028fcb242c3f247c7923a1f1a442c91d110921ae48e886a90432474410489b91f6226a277c91509dd22fe48a8912911f248c44748999246226245bc92d116d2186496886090e721cc47a48bd90e62392446c873111922ae46088aa8ffb23043fe47e791821f9a38fc8f30e3d217e479885e900b23cc40248bb923622ea1dcc91b07711f0e48d87c28fef246c3fb471f921a1c7a2d4c8d50b5122ee46885a89173235c2d44541917e150245bc8bb0a81223e45e854089df22dc27747cf917213ba1dcc88f0771003e3e7800e8f971f2c00753e38bf607360cf81cc8b0715ec2c153e1827e061e2bf8186a7bf14542c2c57b0b09134628f856f09a14a7638e929ca53715fc94d49078972241a3eec0410fb91f260d387c884d706841354679835219e20dac30503694c8e0d39322a5a706a496953dd8c224b0a953c1a9254d0e961c083a487570e041d546df897a1b7a087c4bf021d070e0d281c283bb069c0ee41df834e077a10dc1a90435076e0d381da83b3069c0ec41d7834e075a26cc4b909b1134e25c84d289af12e426b441d870a10721d3c381074d0ea61c083a8878f0e0c1e342238352088a10ec1a90439087e0d4821e9f271dac7c9539f86964e7a994c729265121560d38854a5d306a497447d5844a1f52954c525255113562908573097204bc26a53db877a14129eccd0d1a223e8c2508d050d2a19dc7d653d7891219dc93e53cb82224f2c0ac53d5830a14f422c53d38776126c20253d19a0a341c33b840b0865135638584d4a52314542bd815b26e24a423cbc5150f2e4a5a9e7c41308951e5e3cb88cea6d704d49b553cd8af21c1c3b587b30f214f2e09a8c0aa79315cc370812f09a94f1e09c82be9f431cb47d053998ae612e40979398a78b0eec28253c390c620521f5c3eb0a094f06494889d919a22729dfc8b312514ef634d86c4a777179432248ad915a0f722c3c57b0b0d11162b4849508894ee63aa878d0c3219bc36453b78afe04d40c353b589161b329d9c11126c51dbe3b7876d0b8d4ec62aa879491272454449480d901a245443c835c90a3242c42853518e4e1c1c9a847578eae14129d7c6c508ae4d6e337935aa75b1cbc1a653ab8e3a1d02644c5231911132625984c8a72b15fc9ca53a989da1d029d3c65b26bd204e409892d121e1d02645c52119154e960d282a0a7471ecc9c2c7230eb14dce244848b0906341468192af1a0d1f4e00788c10fa54c3e2bf930e99131c4464452e583524b929aac5df0b8d4d0609a8158a66712cc08884caa6634a5467252bf81aa339294ac57f06924a52459c8cd1165227e496889e844306a41104c8b8972322a268c4b909a1241625c890491f323ec47c4f938f663c3639187aa8b3712e42b887110b35322e3829372991312e42b893549083220442049218afe3c3216ec2dd1241321e19d813506ba3bec9654c7fa59a21da555d33126822aaa098c131257d31ee2b8879497e3104c2ab4aab990e31fc9998bf1155631ea5aec4b90ae64e12555caab1916144c2bd8f9316ba0bbc09a8c8106c2098c64442dd9246244216dc2db0a060b729d0c13510154e7e397939d8f6e4e029cdc4b30dd2132a9ccc71109a94e5e198835ca72b061c77d8360a727119c07453918c6224427cec57b0a26157c7ce530589724c12431c92310c54e3e2598389098d214e4968852a71b244439f538b876222d649688b509dd4d7e394872d0b8d321619f8c8526bd4e2613f82baa70f4c941b046738af219ca981c4b926054e16092852309a94e0e370873ea5fb14942c94c8590260cc497e487f910221fa465c8cb0662)))) (q (q (ReplayFast.packedGroup 6 0x15e4975c12f03050f8e28c86e109b20e1c1f192eb07bd4f4e2a8844ca7a3074c3988616a7074e0c9b153cb80be02729e4c7ab0f520cd434d818b08b64ece4518818a6671b8499953af8c320f829d5c51f025e24129c8c4ed0e7d4e3627f875ca6e710542e353478e560a1436f53378a3a4e62489c51d12250dae31884c6828f42bc1b59290821f051c0875331816e4b9233ac6750ef100260048ac6a5d713ac39c815aa57f0e1c22452b78dc24eca958d2bd08d61072948c2ed275542fe1dd846ea17b147c9cc4d0b8dc2342a85cc417088d42be09c82ed02b542ae02483a69a1b179c3484d0b870e131a485c149121500260cb80089a0f149c3df85929a0b03ac46185869a071b843ca49f38ab61ba494b89efa56e131a004cd0b001234349b984831a0e11dc2448d050826122c68183bb08da038407189ef13e615dc9b0844b073a0e6c32d802d25721a4425f90a18ed6155a83ac4c90c6223142c3503f8aee4c1a44dc389099210cc44d88b09f8f07141064f95899218c44628584915b15841c488ad09911f6e3ed88fc9df304bc38a42838a2a162a087c283021d3b9e2f683a89c9b4e442634d11882611b2687c6a308b9202e28786e90ac6132c405863109da4e32684c40b08b133ce2c292b70995302e30881de96f34af435749f1a5621362191c323116d27b63b587ac91231f4c45c486b8f6a4baa3efc5e307510ece0e887de871b4afc39d40758cee1b12004cb7900ea343c28d81971816342c09a800901ee03f4080838d1a1215cc77c88c71192224c9b688f90766055c0888d0d10d61c449cc84d90a3e0e1c681886d8c4e0f8a435cd0b1a22157c6878d0d0f824f647808f591dde340c05480390182189c3f787f311224bdc424839704ca092c36243b396f201d468781971a16002477c88c301d60e346848573020203dc605813507660b9c0a9812f10d61c449cc84d90a3e060c15385550d5210fc3ca486b93e227b43e090ab207e3f1c02a8031015221b406043b396f201d468781971a160e3468483b310d5339645f8f95256a0e1c37084d8876715cc28d812f1df21c449cc83b3118d21ae5bc80751a1e146c6058135032e342c688855f0b0e231c9b681590066230c075838d0012040407b8aab13e227b44358cf305f21f048c7907520164c5402a80a910db1fbc3f987cb109205d41328247030d21ae28d855f0b0e231c9b68d09279622fc2b984b9253a1b849e483b389b2147c1c38d031f2a34321c6cb79032e342c2ad8c0b11a233920d7c6e92539002655589ef13e606bc2b9838d076604bc773800887670e340d78b79181604d42bf81971a1601d4687851b155621ac0a982ed025e3be446183b30e221f0485f43b3825e39342b98d0f217a4d8c39b87390a3e22d485c90bf1a0601641d987c10eea42bc153833303ce21b4850882f039921ae1c681af16f2065c68580751a1e146c0978ef910d61c443e0920c90d7231c449857326c6482c26c851f070e340c43584e90e6a0f721c6cb79181604d40cb8d0b00ea343c28d82e725220e340ac529196f2343c28d936d25214bae3979380a5b73c742c552bf89d20f7295ac6270e854a46463858aa0e703ac461858a9f2b224c45f862707ba13a43a0438d835e04441c68d0305ce2de40cb8d0b00ea343c28d8aab05f233cc38e886b1df3146c2c5486b918e22fc435874099031dac3d4486b8c4e34321c6c573032e342c5bc80751a1e146c28f890526c63414370855d0b0a231c45f838c876b102c22b438d95562de417c929d19e506be5bc8c0b026a15fc0cb8d0b00ea343c28d8aab1a1206bc259855b00e6161446188c5118e18c445f936d071a0ed426484cb02b20e1c01b86e90e6e0bb445a8cf3075e01641e6807d1a061f8c20083ff104221ac27a84f712020ccc86c90af11e70a440f382e0876b01cc684855b16f2146c555815300660ed437084c7070e23cc68183d90e8523ce20086190e850ed60888d0924161ba426291fb23ce0a9c19985a910e2107c3f980cb20090e365bc80751a1e146c0cb8d0b1a12156c2c288c726da22fc46180eb096606bc60581350afe2aac173815905f233cc38e88b500b20e341e88740871b2de44f889ed125a05dc99842b3809a0ea203bc43b0aad01d65558b7913e227b40cb8c0b1a1604d428a8c8101ee03f408084d51a1201d42ad93df2522230c46288c705ce03ac44f863111264db40ab8113022a01dc68292bf0566340c1c48ee51df20ed41ef42b39a0a1ccc4f889ed0792126c295863f0806343468384ff075e102c3ad88f308ae1b8438380d301a21a7c26386950f860e3c7ca88db0c5901de4f889ed083e128424b8d031a0e0ec447980d301aa03443e187eb1086030c1328edc80eb2de428a8aab13e227b4684855b27be230c46288c70c624db41c68d05257e0acc681807500ee0e24264815302260c4483992b520050ace44f80eb09662de409a857f0e662aac4f889ed0792126c295863f0806343468383af081623cc45a845700aa034449684c9099605641c783910da60aca95fcaab062216a4109863f2047178c1d245a9837a06ec964438d96f2156c9ef88c911f2231c9b688c50c62230c44f80eb0966145409a857f0e6627c44f6841f0aee128424b8d031a0e343403a8077076223cc45a80d501a2408c26484cb02b20e1c1c683d90da6) (ReplayFast.packedGroup 6 0x5102368c7b70ed64cec36882b912ee09d45554977a73a1cb43db876b0f5a1b4432d86af04fe0ae427a82790612288434985752a2206449ce87b70ed61eb436882b904f20c241308f9312ed28860de870f054125de396865b0d5e19bc13f869b0e521c5c27f84fb09ea1dac9cf94630af24e64370870f0d26448c209855702e605fc0be829f01ca0694957846f287e52bc23b94472a0e51a451089770ab626bc1569518aa0f299c3138a4292ef4edc9f08976a8d353c440c544794c6270c52e899728d2285a988c1650135448e00f802126bd431e0bf85568da30ae43db944706ed0ae69ce872d0e5213fc27a87b70ed61eb47c9939f0eea0d3c2bc87930f22196c344868d0e22541c964951f2a420a24a9381a9044e4a7c1bb830b0da2274415c90c7004227844f18627032a4c444ed50c7a1ca486c92585dd294d1b469cf939d0e521cb43db876b0af21e4ca9095231f260a2436891230636446a368c76b0f6e15e43c88793273a1cb4394939f2a42548ca8f8775069e431ca9488250da20ccc88f55298ba206c2a93d39f273a1ca439687b70ed615e43c995212a46549ca94952ba2020c6c87f55298f26458c15c89cf13a24a7aa93c7b7063e0ca49105525863e0ca488b5523834e0774010929eaa430c241378376aa3f08ac14c8376aa3b0c7c8b1551baa3654745228489147d54762458485149d546e5318a4309022952a8cd4a1138d288651093ed137533ce2848cf2aa2f0ca418d9158aa2b544c194831b22a5544e90d831f22bd52562849494aa2312542c9550fa90a190aa86d1db055a449aa85c66704395426044802caa0f005c00c935ea80b1844a0255058a26161aa81c45b0a6a1612a80c7ad0f5e1cb49ab54ff8aba1612a7ec55d09121612a7dc61929b153e6025804f09a553de2dc85bf0d5d53d62d686aea9e7077c39686110f614de62b9934ca56f22fc9b692b6a5b7144c24592db26f10af60cf81a3057953c647c86caa95752ac46254ef8abe1612a76c805023153ae28d8158a56f146c94e92b702b14e0e38e851b27da05e440b934f117e04449c154e9883600b2482c51f1209539e30c8740a9cb05f40bd94e3811a021401654e18eca1df2a6fc5150b0d537631594db917a20a2a6cc4f70a02100aa6bd47927c153561e180e308dd3f1e30c8fc6a9a715d4a68c68d0f25533e315807d11c71f9c47154cd88ce12aaa65c40b08b51f3e3e78740a99314942528404a71715f49c553bd8cde4ef2a63c6770eca1dfaa62c07307fd1e064338780a907520c0c6534f827e4d3c9f054c38ee61ec2a60d2ed0fdd52fe11692d3046d52f6085814aa743156c9d054b78a2652daa5dc135269e4edaa5cc04d259152de286851b17b952d62b084ca87d30fdc1f48504a96718243038504a963156c26554afa95e52b4289851b0a2e2f02a57c5090a1e142c5e054ad97c2145470054ab913210daa42c5e1290952a62498446a94f06c4411c8230665529609c8158a9470e2426454a18e7e3c742c2549f8a3622fc9b6874109da0562a4ec013043d526e1378236856b0ad442249078942040a1cfc39f025a241aa3fd47f07f952663eb867aa92f4c4c10b5495a67251eaa49c40b01aa4f22a48d36d118e4a5aa47c6e90e7d523630581dea9174b3440a489b8a16226aa44c0b70059521e2ec8890a90b177c2d34f618cc23d82a41d3b308b9520637088bf253951fe02492c8a8fb0e142ab41af835e3c7494b547b8ab61612a3cd339252d51060048199288151de31a876ea8eb18ec13354738eba1eac3d7870928e318149ab546f86021eac3d7945d0eba1dcc3b8946d8c0a17842e3546b854e06ec81f54698ab62342a26d297288b0d140bc88c301d64f82a20c009288a0024a20944ca8a305e41a38188a8830024a208009032a4a5c46180eb0012512c0bc9451276d519e0de820a8c7b18dc31e85c6a8cb2ddc94b88c3168e2dd4075817925294e9ea31876b0f6e15e43c985e7273a4e9c3d654638f6e19caa30c5e728bf196c2e3545d8f764e12a2dc8b9051a0e4aa2cc013207d515e97c8392a8ab06ec02854538c7e1d72a28c3471585513e2bb844ca89b065453c544b832a2a4aa24d4491702145469054498a1e14245c1544786122aaaa22c19515a1510e947888d105151060ca8acea87f1ab435585c6a87b17a41d4481d8f521eac34d8335103a11721e3c3c70a0950ee1c4926ea8731a8c3655437924a1de2a1ac91f0ef150ce3b288b6903b229c40e81888f9f1f3c48b5431870e11321b5c36b102950be2f683a490cf0cac433892aa85b1ee49c2542b882e1132a14c81d1231509e9ac8586a84b13fc2025423877611b2a10c56f18fa134c37083870719507e29d8436a83b22fc449838ca7b319dc9ec8432a83711d407b846ca83324a49ac8588a82f02240a193f2a82b102c45b54138e421b7aa08c5530895503e2f683aaa81b156c284848507123e52a05c0e3005950262bb93610826501e1d585e90895501603481dea8074f4c3ca54018e461d729ffd3390b094ff63d9876b27f71c8c3d453f989e614040b853f78c76171a9fac41308e94fce297831702e14fc62f892c8a7df228c4644ac788f60ed2004c009031e2b1a9f6c34502f24f829f5c3bb09554fa630c86cea7cf196c34953e58c0a1aba30dc7d30c3622e29efd3bf0ef14f6629d8778a7ab)) (q (ReplayFast.packedGroup 6 0x1d0aa19c179286553ee2638743070e53eab00c50d2c0126be153829f0db2221a4d6c9ad135e00b2b12c125260542fe24d90beac471b8432456218dc2587e2b6961ea77f15943748389267a4efc263561f8a3a04bc9b155dd8ac2528aaedc62716c955ee0d3957aa98f1594a6341478a36051a958c545256122b628588aca56b144495a552f8cc25772a56c3092bb53786a978de09aff17846bf5311808a4c42679c55b19e54a46a5b94ac93e714244f950af8a364a421dcc51b215d0df61be83b8899f17b426755118c0a0a22a16c5692a21057e030815e843702dc10d50b98aee42e20d9c527285906760ce81b2872f00f41cb4f958a12156c7ca54738a3a51ca683c56b1a0d587640d8188a9d311cc23883c329d1586e2c1848b1192586647c86cea60312e4980445788fe0ec422b561781d615fc3b292cb02f2139c45b52b181724ac2b0ac2a7053e1b6438a5613870215cc269c12f09a5584625d83830a5e1c8c282560f8662531a1aad21906aa479ab04c475094d27fe1c083830b7216c428f960893f327e433b89feac1b15dcaff560ba89e29329a6d2cd0ef109d62b98274888b0e041c284448acf14742b3934c894b0e041c185b90b621494252960987fa0ffc04b8642ac0f1ba49435605894257a2b01c38104e9580637493deabff0e041c2844cabfb0264af855fba4e646d435a9274abf3128422355f783ee070aafac5550f2557ce4cc862712fd25de2ae8976aa0f541c53155f187020e0c2968402abdf12ec1c195df8e5e577aaf6d19320f208f48a742758a4609d2af5c55d08f6102ca55947aabd30e041c180950a5a0ffaaf3c5212bcb15cc26955e38a42134aaf0c52f09760e0c39395df828a1412a4ad495030d57761138692abb706dc1378212a7471c1c29783132745576617794eaabaf038420d846eabab54ac347865d0f514f7e2b193df099551ce2b384d2899f133c1d553f78c6a4fda331c6050cc6171a3c1c5270f721c8ca39942c8ef71dec29b8782aba72b3406a8ac2a7070d141769382aba314dc29f930eab9f32cc65686e9196903b6008801301d94b7e0cf92deab9b041c01989098daa2422ae5c063013557264728360ab8f082455555c581ea03a2ae1c60b03b157062ed95bf80765692adec60b058a0762addc7e5107556e60bc93b6ab671794ad955b7905a56d63f680c4ab6707fc02381c2ab63209c3f38078ab5f56ac53755ad80fa56ae3f38826ab5316d434955a7807602a4ad2d57f251d568e01e931483bb182c0ee44c389864a3aad0c653042d21c630881d886670ccc06087f310e1525e32a8251292d567e03481d6ab3b193c33d46a788a61a9aacdc24b1715566603181daab2f018c0eb559580c6564e30581daab23015403e558f80aa01e2ac6d2ed14dd562e3a38714ab130f24253558780ba557a191c3210645561601d957f14dd560e01d8a6f2b0302a4abfd579104d55f6091819aaaf7076c01085c6aaf31fcc060557785220b7aabac29305c155ce02b955aaae307acab7c0632adb18440ed556b84a602c410b556980ae0732ab3c3db0c55559632a8216a9bb174435c85f529ba06c2ab1c6b90bea18aaab0c00500f9557e02d825d2ab55576031802caab717fc0e555598d0a171aa9bc05b2a6d555e05b92a6aaab0a5c0c15553853a060aa3dc50928f54ffe2ae93fe856b02c411e82b504c955463089322aa9f02dca5ec06901d9057e0af94bcaa9b00f41c992f90185552e01a928eaa9301bc034846eaa8f19841138678a5df175caa092ef0cf5550e2fa9542aa8b02b4a9e55438ba25374aa053698cb618449b4554180764a3aa9fc3ef0d5154f632a823f04d20ad615a8216aa73016ca9c553b84d24c8406255398bf654de1218269100e072aa9ac5950b3a19eaa99c07d2a6322343f4552d815a08e410b4de1aa5a371c23f8de0aa5f1224241848b1b8154b623d84851b9954ae32d868eaa5303cc25746d180c2057c36855278a4215c4382934caa4b0fd42f180490755548e2ef85e70ea9547e288847f0b09546628894eeaa2f14442c5551389ba13ac2c29339030d507628b86272839087611b821ca9e718ec3ad53a78092178c1fa83a8a73b19842f582290d254cee3138cba939703f422342738f6e1dac99d8579032209ca13ac12509a509ce13a876b0f6e1e444e593a7273a1cb427f84f51f2606643d6838100320e142df80270b620084349951f2a420a24a79827301361abc0728403095e11baa79c5bf004e53c6111822ca8d31dac3db937e84eb272c9d385bf004e1a3410f8274939f144c4e7858aa24723e4464427593964e9c9ce802b0e524e7c4438274939f53c4464427584ea1edc8a491d3063a476a4e5c9cf13d609bc4e549eb8352069411649e9879219024e7c1ab04ea1edc8ed939f13d60d0c4f449cba73e273c4e581ab04ea1edc8ed49cb8686272a510c5e90bda169a368c04501410ae6153810d110d09d63db876b0f5a51a432d8275057209fc9ce872d273e542c36881d929e60c24510912292ef144c24494a08da35494a95427585721edc3b587ad04ea542ca8b42758da251a43db876b0f5a4dfc15c89772a1609d4a42951284eb4e743db876b0f5a196c89182b90e5a13ec7c986930aea5454144864104ea1abc20992af0aae52be05a80e4a8d31edca23c76b267525de1a783770616) (q (ReplayFast.packedGroup 6 0xdca6c0c50d27350dce9368373206a19dc0888d810eca5a9a6c0d26d069e3604b3894409b030dcc81a926d23ea0c240ca86770aca1dd420f869504de526c1b6841f0eea19dc088856521ae360439796750bd6177c10980730eca52dcb00877917ba24a409a82d502ad435e20f87750d2a19dc088856524160f240db96bf21ae17a4900921510162a22a4dc26f06125b128fac775069e107c39991f5053a526ca2056a7ac02334a6c0d6a70eca58046c056a785da1d94b008bdca67717a432f868ea4db04bc1b9520b883e12bc905525d8ee2155a90ac0430bba510c1ca520bad4e482a909c6610d1d47862da868ea06b0d3cb5b4fa58cc2088a1b9c19906e53b3e02f809a99f7069415247ad8696203a23cc5ad0b7a1c521b9c7ad0aca0d3c6b28677032a0dcc17383092d820bdc5b68ca30e3a5af21b9c373069e359433b87ad0aca1dd420f847919f60a9c6ac928b24261ba439c928303f2334a6acc22b0d2933ee0ca8377054e33ecb60928a99f71dd43998695045217ac0db868f2a5616d414492152d721ba439c8fa51ab2471411f917088f31eb40ca96c1069e1eb46b28677032a0dcc20f836d08f20a9c2b28ecf28824b640e092c9286a49b4212903488f31dd42d786950e660a9c15192d9045217ac0db92c90d1e54ac2da865f0cba0a243d884f509fe1cbc443801d0046026c07293eb08ea12bc99d847922d248bc18e925086e70d3c6b286770f5a1dd420f873323ea33ec1b983672486478492e4cfb8f5a0d3c6b296c30e66107c3ba91f50dc233eab62d6b906ed5b0e0ca8abb069e1eb4399877506ea510420f91f5036e5854b61822ea903082ca408212ad8716b410e56c18dd22cc2b53c487162547d62d7969e8f5b06643d642d185a60b4428247ad869e359433b91f5083e1eb4b5392430e660d9c92e830923c24c1499d864b25054786147831b23c15a9e3ba85732d761a3c330869522e60dbc11651738ae60a64b3447ada3ea0d3c6b28573083e27c437087130f5a33ee33b921324861594b5c925d063a0d1c8b98cfb2a42326267dd6a719f55ae619a834b0eca1de448f80eb2b724fb45d254358eca50cca1a4cfb99f62e0a3d6c7750d2a54ac34785b50cc21974b5c83690f595ae63998377045a06dc144921506965b0290ad18f242a1ae490851f586e606541a78d6506da0dd420f85650ae619dc4f886e10e265afc8fa8ad12d861d943bc891f01d64fb40c182370aaa05f40db96c52d722e92b62c72f254e1ec2b61c22f0526451a67dc2ed19f547d633b91f5068e2b92b5fc7750d2a54ac34787730cc21ec438b872f045a06dcb5f96c1ad722db2b5fca892d7b146c3b282dcad77179c2f484d88b5f16bc2de868ead730bb465156b783323592a19c57f28655ad628685171ba55ace37094b4ad6311eca7f56afa96e4e6c5ee42dd85ba1cfab56c0e128155aae3378232ad53074c10856a78e5e542c3d756a58686309ab51c19516795a862b99669a60a59a2b4fc5e70e295a76176871d117e215c94e82bb0dc209fc151569b878611d2b4cc573260a136413f86a905495a5e3b58792ad2b065455156938ae6155ab48c19515115a3e1e180e30aa611bab46c57309b14e2642b9388ad1715e43c896898aaa060ab43c55d0b0d59ee1a395b88e571cac2e2967a821f05ec0875685890a2bbab41c29323a54fae20193eb08013596b418d65031e2c1ab41cd651b6e31145da965d118603acb40d5b9068e350a6b2c1911ac959fe2f494b8acfb0eecaeb566b83d65996031809e81074b3431885650a1a1ba4263966b010527be242838913de16126b2cd652cc959ee1dd93c52bae242a6b2cd652cdd59e62388475077612bab3bc5e72ceb54aca61868eacdf065459c4d659aca59bcb39c195151559c60db949aacdf06542b285130b0e230c0759363ab720d1c57349f193e24d8ab36c4af08d959ae211877893e3147c4f8548180c6077a6b2d48118f235940c88bec9acb382cb2e88c301d656e41a38d64acd31aa426c548183225202b33c1a5053d59862428b14a9035984638855d16ae52049cf8c34a903146c2c39481118d59869cf966117ca15745f28513174e51142c35661a73e5982b32c19515495986b308d852cc74fb440b9481a902518ab30d65d04e60cd4b2d565f8af204bc38889f0acbb1574a6f565b918603acadc5659a682595e9b894deacab19bc681565384c62baab28c8f910f5593e06a9646ac9b098c5ba564b8662321ab24c35b18fe1deab23c6a32c8a1f6c36556458d46532ab21cc7f06bd5906008801301c958fe292849925f558f637082a6ac771b8413f82a4a83f05e419d93948a6f14dca0f56398cee1dea952d2430b2248c2478c33b026a56e495288f089a715b428e84d2ac6f146c1778740ac6b10c48d551d78f6a4e0216ec2dd0ef147462438afca2c322dc47b5147a28e45848eb831f2439451e8e891550636451a8e8c329063a4742b19c383097614122d4d4d90b52084aad4c2890bbe56a2b18c2750a463b9cb12562fa406484c218900a9fd73fac2149188a9f7143440a88170c6222fca7d562da406402c214920cac5705f420d80beac5306ac0d382e0ac4f0efc03851dd8bc64b22594d16d23ba0c7c91a4743891211f4594408389661584447408181020004041473d8e7a137c3a14e4d8ac2143431383891c9a) (ReplayFast.packedGroup 6 0x65c3da876b0f221b8439e862715b9256609a91d1259623c403982ef05aa4f0499b8525032e15b44ac895b16662b4c3da876b0ac2164c324879315ce1264370870f0dfe1a0c59580e929f64a7c9af80d51c8e4f6a9e0d1d1026a4b2c40a863105aa146c0cb93370f6a1dac32486e116662c542b0938ea69b12641dd852528fe58fa8e8c2d5026a15b49e082ed0f6a1dac3c8870f0dfe065c58393c905da04d48e8934d0ed61ed44a3894b15da1cbc26954378dc25a8a9e0c2d5026a15b43da876b266e19243708197160e48549e093c98a4a164c23b8499269b1dac3da8aed16021cbc205934ca7832c0c7268afca69b4f2406a8ada9dcf1fb43f142d585aa3b9c1778135283e065c960d65316813b9eb6882d4929321e41b048d38682098c1b0939510ee14fc9a6462585f20d3216ac2d5032e2c2a16ac2d5032e189409a81790aca2c0c58384b30dd25b0433b8815286a0614204840b019a4aac58046258a361892457ce2f2b7118963b285651606234c37488af124a18943bc48d38aca2c0c57e86e9271d134ea1f87a885ab587c26982d505da065c370876511a5251633b877891a70e1c1c0851d097215944a2839f160e19dc3bc93c111a525161c3856515fa2c1c33b91d1283a50da469c94715da2c1c72a8b01081611f421942d5832e0b523fdc72f0f510b56b0f82d509a50b76447881485ab1b8490a87650702147425c85650a3615b44a38aed05aa0e7c72a8b07160219dc20582dd09ca50d216ac6e10a3a107c773891d05aa189633b8b0685ab25243b281790aca04d428d877905ba247c494892509ca1c6c38c80eb05aa22fca1993b7030a056c39e840b081a103c1a380550c32251458080db2c7e1fec57e862511a549b63518d3e9cab1cbc2b693c5077612640a4890b0b264ae420d85570f3211b271cc0cd255538be1a38d3e974b0444b004a338e3a0bac39f478194662f943c08ba5027e0dcc5d982eb02f25b5c9ca82631725264e2ef86408f0338bc51983732dae2ecc5c9878117d22f941318b6d151206dc3b585791726264c4ca96c304e22f74095811d045a08dc01692b925a602f42ab84f91d1e3a0c71c87a101aa22945ea4bdd85f206dc138926c8f0338bc519817906e65b5c5d9856506621d945448e5517ba0b9c5b681b704e20a7c153823704fe1b84337878097bb28cc2b2837317660cc43b28e5502f25b5c2bf841f06ba248443a887710f213842768861010622fc39f832b17ba1b84b4c4e55822204bc5ee96af0dd24b02717ca33170535be96f8057106d28ceb728d6f14660dccb6c834d0ed65bb41778135283e15e4130941b036e08b411b86830446526c053817d0aae38bcac28e54adcb35bc51983732db20bbc09a941f2596205c9b695d90222506cb61819aa837506c64c56c38e5e0be4b6156d994665b561778135283e5a2667682631a5158562a39688a837098c66c534f854e179cb0a4d6f94660bbc09a964b283e35841318e0a94670dcc6a096d9269e04d4b6a81791aca06346d395b9102a18c458282ed1ade32bc51a8a330a365b94088812f025604746d796df0ac2528c070841b28355b961768d6f0e5e32bc17380092d871dac2bc81b704e25b0c0c18237045a1ea42a786832dc55b0e0db82712d860a9ab6fd6e500595b661b98dbb269e0dcc3b2856505ce107cb6a95b9102a4b34b608daf0ae604bcb7a53898af2060a9a7c51b2db20dcc0bc81350e664e246b7871d27da48549a788170dc2044442b969d05760c6413f82a5036e0022a0dd0bf1b254e261b98d410a364e24b6c8179026a56e440a88170c6222fc9b6815902b635940888073031a369c0048b05146628d46b2876b0af2060c2a996df0dc21e549a38689253e50fc1e0941aadbf146c39e96f7195e5b7c6d756f98aa6060ab7bc5611c9a131c39e8d93070e186424d8400ad43038c1e18505217e14c29c4c3731b765bdc9c48d6ea5d715cc9755389868a1c7409a8373083e4fb490a881727121b843748daf025e5a8415256f786e636ec1b996d52b722054b608daf0ae604bcb7b82f9195d5bdeb608daf259a1d942b2841f2deb27c437087792de719dc6db56f1812e5bbe24d827102055bb61a0833f1a6d5bae38686890f295ba624d92acadcf11f406a9644adcb242c0e8808501c60f0c038418d88fa03540c693b32c895b8e953949b2dc305f42ab56df8c32189c6c9849b0a3e0eec04b8404adbb1b8498256db8816227c45b84e307695b661b996d4adaf0cec5d956d586765b4e1a38d40a853242ca1456d185de592a1b9c19106e55b3e2a58474ad9b077c1e0861108e95b2e2d885b90c855b262a78504a3c316ac8f056c78b6216e432056c5a9661902b61c789046d5b062bf81790eca020ab5fc05f01c90dce0cc8372a7e3013c9f856bd874e0e9435480490bc6084a2a0c4ef0a81543e7d0950ead230d9c1394373ad2206541b9939f28c61b8490a8af4ad7305ec44356b78342068c19756a3836e0a9a15cc2b905410dce1b996a2ad4f15cc0c152098d724822b0cc573025e27c20ebc1d703b201b4309549b817a088aa14c3bf260149b604281d1041110e63db8792886b10d429a8438a42b4a74905d42927d948060db822ca3eb1edcb4b50d78426082430592a286e706641b95035ac32249a1b9d26d06e61ba40ca8b308fbf0fb43ef43738332))))) (q (q (q (ReplayFast.packedGroup 6 0x23eabadc4831b1d5d66a598642aeaf4fb46b8575589da1c74ba88186aea72ebc06a8b8aaea30d1c699574f8d1a5c8a69cc3471a7136a623f8da8ad6706ac0d2829f05420444b59574d91a234faba5c5e92591367e6b28d9eae930d1c5c55747a6824db4463973d252e366aba2cb6305da327aba1c2d51b395d067d0899325461e32a05c4132bae502c237573f889a133e02684ceae7b597416a573b8916145c2b88ce4ae7300dc0678923924601e2b26d64d17095cde43e93592a2d5cd646b835eae67122c2c556578f6a1922a5dd4bb268214e4b2b480784d2201c0e353b58c4e4ed2b98c48509b55cbe16a8cc4a753230c46380eb117e4ea40c35427a84e21f2b96c5750d1a5bfa950d34725421e52a04c49728115cae2ed8cf7251d56160758853117e5612b94c13f067e062ab93d1230d99589e0df822c96d32d7c06a8b68a9970744b134ac78906144c09a88c726da056c9a088c3113e2b1ca65805901a224b2510ca21259131ee3888c7aae4b0d049a14b6585de2d923edc4810762035435187daa90712041d880d529055c8e0db8271046d1f3e28d82ed0e3a1f3ab90d48b0efd5c7e1a38c8eae3b56e4b8dc3471a8d5c661a2930ea9070d1c35194829a1f0ec468757178aee154c95c83a3088d1bbe03586eeae2b1c049a3530f8abe4c3ab89c0872c4d59662af9658ae234fb46b453c3a7860cb2b87c3471a7522b624388aca91f1434a47570d8dd2528a9ecc56527b15c2e59b8b1907122c92a03d407088d4e5619f813f27295c26670881184c63272379c6f3102218aab83c33b02f24a6cadc8ba8ae0b51e4adc57038ac61ba499e46e3990a1b8a30fc61f11215c0638983a109b11b8e289963f119e21fc46292cd11862184075855f02f20cec19886e2adff104c24b844aadfb122c67256018222527a371c765267a585c965832d03120d7c195877f0dc6194409d80b1047a580414056fb85aa2a0ab7bc5dd251d5bd603480e49037206c0c356ed86820354131961cadcb0d7cb6cca7b04c62a2ab6bc5132c7d36062b18d80ad870e6413a56af8732147c570808707fd50a61cc8905217250a2b4cc563267932de6638627196d594e17794baac9f0bbc6434c8585d632122b3c3a10acd50a61cf94290261216638e813f057621649ac8f2d2c9d245e519890f122e03ac9ac964fa53614e42c3563f8abe161aa50c513294158b643c88bf0e791f6e36687db08b958961a0826327294e462709390ac47118c282560191d6085aac2c71d05d60cfc09f82bf0e820d84a9c818aa9cf15943bf853b0865528e243838c9a1311ec6844ca185d63282a1ac3e9097a18f21b9c26315c50b5616a819306e54f6e1c492d0871b15841c4862707194efe18796a2a5a314342b084c6a4571cc49ed43e782460f9c13a4e558f823b5248ec5730a4658c448e8170926715cc29181252c622474726437385aa0dcc20f8933160a395491592d115ea2aec0918b310a1a026418792bb027e0bac38e93ed283e205c13088bf29ce16a2968c2d51caa24cc0918937157548ae499922b15750f9e0a2872f05f64c041f392baa4570b5472a839f024a15cc499895712aa02644408143260d39564998e551575408e2f483a49cab39544998b1306e62c1416a841f19122cc41c4922b15ea0bac1878b39095e189c2439205204647ea915c30302462b945898b3107121584582841f167212bc313848704c60e3437082a70d5206dc13d91aa871b145c1c64e5592662aec4998b3d1626145c1b98b051caa4efc5984e5592662c4c28b8373160a0b5420f85730a460494b1296310dc224747268af50e3a0bac39f8911259a2272726c145060605c263fcc7f06b538e61c4922a926f051404c8303257524ce0c782d49173063c589489d8aca4cf23c0c70f0dfe171a26dc5170ac20e24263873907b9134eb2a873a85ab0dcc3c084db05aa15b444e84d3032e2a143b587b5151611f43c98a7b0cde22e2493c0d514f5234e41787ee9173098cb2744d389b60b540cb8a8b0ada1dac3da9337150e134c45c87d31501134e3b58939126a0bac53e86490e5e1e4c2f386ff09a522e6b118e4c913b0dcca51878089b70b5426d8197151d225608882a68fa7149424c8592871b131c4588631112a24441c644e5a5a21cfa20ec66b0839136e0cb94a305aa24dc49984e5150e1ba43e98a8509b62a2a3e9c2d5124e065c2728a8729462a2c33b86e9096615940bc833b2d8250d440a84091c720622272c19729460b544698a852c42065c5458933126e136e23e8677081615942bf81790eca4cf4a1a891f1252249426d84e309ca12d425b889f2db6227445f873b08b21a7c34e8433086e188406880d3117200f43e948d3924e0e7c25c82d5032e24e449a85250aca528c54586771caa29f4175813f2c3e29ec37088d2924f5614a5182d5032e19dc2b28a81090e583c5408627124e23e4367826314f5561616a94fb832e2a2aa51c2d5032e29faa3fc34115cd4f2623b962ca65f189c85751d18a4a0eec24c83fe9c8f06dc18c4ae187064cba456c5610c4e528c456863109d224449bd495985f20eca16ad1d105de0b5409a851b0ada4b2ca0f8817103222fc451895904c6391c0cb85250f6a1dac3c885930dc211dc24c873f0e7a13a435c83b515c14f0637092149c8f04d4177941f04c64b2c40b88bf0ada) (ReplayFast.packedGroup 6 0x122cb7e942105ce13d427b8cf5165e2ee450f8008965f58a409785772b720cd41a382e31a8e1c4426c8b2f054d33d63998a370916189c09785810eea1f0400493650aaa05f43d492a70d361b3436282612d5528de09789050c41216620984709027160417f819b10b2204c94b8db09027230c07582ff102528764578bb091cb156c318851328d1216651c851310b258fc2c5847711ca28dc6df8da927aa104c48bd4d52e2d239609789051b29216646180eb10275a045da46f3ae3a2ee2310cbab1a7256e2299c68d0f290d2650e8349079f0f3c1758513027e0cfc47283610e3a51142c3858b0a721b0c409929a879f144c48b82eb067e216436a813f11ca1b8c38e857f2b0a161c94b858b0a7214cc94d8817117e13bc3a083cf0b9a17e43794349943a0bfc1a4818f160e1884a22929716051886091851319122414a22963f2e6636621a4ca1d05fe16040cd8621022204bc67e851305da4d04a5d936d0692231c94b8d3e8c4315dc67a862119f233f6a268bb099f315dc38e851305da4b6ca2292970b1628c45178d9108ee120c6d2818326c2104c1dd95d702f60e74a6a802c8c43144c482862117564fb442bd3392e651886260871d027e0bb49ff971102f248541a2936f102e4c3c45f936d10ae42bc1dc82bb0c42573267ac71d027e144cbab8bb5102e03ac1768179242a0d1445f936d10ae230c9b787410b9a4c3c1dc82bb19434a5cae64a1da722063c17f851319ea2874088817f025e33e43718cfd1a6a2314463863126da34045d48ba30d1a1cdc2ad8477257e132250eccf52722063c50e8d6b19425dbc6b48d349ad7144c4828a1f2ede35a4b1f97331aed35a646180eb0dc65c1a50fc7112761287667a936502e64e440c782ff173628746b69777252d28765cd8a1d143e35c49b285770e6624146b493ff05ce5d14a728271036e435c1534cf5a722063c17f8cf5022204bc67c8cfd1ad634d62898587252e14e45d1813505de589469a4d6b99f2231c9b68b771a0304d4aec4cfd974e360c09a94912bb133e620f85131ae22e6c6b6855b252e230c46288c70c624db426584c900b20e1c24193611ad533d69c8818f05fe144c6808cfd2ef24a5cb998cf5217a33e2bbcd391031e5de446180eb067656e45bb577985fe4e440c78d010a2635c4bbc92972e6635b485e8d68aef30bfc9c88577031e2e6c0c181732eef230c0759751276d34060048b772da23402bb8c76519e7157cb1f8f9b0efd1cde34685770e6e33cc2a88d02aedb4f049b253918b020bfc0cd81232ee23224bb68ac5194315dc289868d27624d949e086e10dfe05cc2a9817b070e221c22584770b16230c46288c701d618c445f833b030e4e44173829f036e5dd46504889900a2222bbac55b098d5dce25f84bd110d5dc617f8aed0dc62beabb7c6e31b155db617f8aecab0b230cac288c6aec3230c0759677a7da2bb2b00c099257551a6374975e924f249c5424ad9868e0d1456c54318aa2151c22553ff8a26189cb99848b118e580467253c18aee4f029d8c5770d1a4ec49b253c18aa61132597c577165e15549b24b2f87021e54950868d03a64bc239bc68d26ca15dc08894311f29138e27f807080b31bac25981350a2615fc9a081571f2a1cdc01b88b5079a0164a99839289a34a5c7024439852a060a1d0c11126c90bfe0c881950a260bfc5458439151e157cb1f87651186231407592cd27da29f41d08a832d8219dcb3b8a868743144c21c8a8f2c7e230c07593ed14fa157c46292cd05ee231c449876502f22a2c1d087790cde29e4b388a76874315dc2af89351272144c2bf86e10dd22a1c268812f150231f426c82a30c4e122c279838707420a141ee84eb09c60ec40c2888f150a0334204943f08e910e69cf8a7d27da03aca3488c3252e2a1a17fc19505fe2cbc21c93c10a265d84a3182730dc20cd490a95b927fe2bc2bb0cafb164a4fb49ffc48927fd4f0617f8195165e10e49cf8b250aba12244688aea965f2d049cf946327822bda21cc577032a5d84597876b28c610e4370868d242a2b12597c513165e511457d5761832a144c9cf976d165f4a5c2c59733166e11dc2418b19165e104cbb0576da73e05e446180eb276e24fe1a38aea85ff06541a78581127e0bfc982cd6516410bfe49f85132c7e231496688c301d6231c2af81950eca4fb417f8af12d8219dc57987790ae604bc37089f1260a0b9cb7e8aee85ff144cb1f88c301d604d4adc8347066a157c46292cd0eca231c9b6819505fe1b84374961915c50bfe0ca87790cee2ad417f8aca927f144cb1f88c301d656e41a383350abe231496693ed032a2b643b281952eda1b843748aad05ee1cbc49f576d832a1de43378ac32ce22ab249fc3b3128224fcbb68ae2acef1de43709618821f047408742ff8e5e09ccb38967705fe1cbca3181b72ce20a9cb3a81110bbe055c03994acac330bdcb0c576d825e51aabb5c347261d5da6209849328455cfe20985790d1a1e4c2d3844b09265cfabb3c2e726815cfe2aa85512e7e060a22dc7a90f561a6c19a9503031214e429e858527de116abb2c5390b095d8e397834b0f5d5d862bb8399088d540e40c80eb1146230ca81575f8aee131c265838702225d76b7c8446ad4f04bc9bf85552d4d36a62458da8a4db189cb0d48fb8a2e15d46d88da50c4e0ec41ee838724da)) (q (ReplayFast.packedGroup 6 0x2c2c2898907118603ac4628aff2cee0f9cb608b0287cf0bec0a283e71239241eb1f85870aba368a343c2ef27fd134e04893f88693105c05f405980b20d24289810f120e05e419d84d3031e1a1c94b858b08ee25b4088812f0256594c4c6899117be5ccc2418bbf17a60eeca05496d8a26162c23b92970ed615dc0c185530896111c340868d070225b4b99848313fa098c67e8a37131a2efc5e98a270d5a5da251bc5770306154c2238381217a0e8c4be8bbd29aa4c1a4fecceb217a339a4b6c4770aee154c223838108961a340be810f13fa348c55590bd07465b7c689847f1a391a1e02c890709a6063c19d81790ed615dc28988c3118a03ac31895b903121a1c088812f12da0354593855b2962132437083870f2a4d843468b7e92db2dd45c8868d1a0652c2343c0590676230c07595b9120e134c0c78687034a06a44b6899b8d1a08d2343c059119e21fc19d8577120e134c0c783490306154c0bc88c301d60624adc88c50c62144c343855b146e266c4b78b7506c203541738b7f1556125ca6a975f0dc251aa343c5770306154c0668b1101aa2c9c50f896f0d0d2c9e5c0974f16d51a1e3b5857727321c4450f84f30f2a4d1c5bf84750d0e50fa588cb75143e2e42513d2a10dfe3332269c90706921cbc17f85130b02066c0a281231912134c94b858b26ca153c599973309062c44593852d2789134e2c082ff0336048c9b28a270ab605e402c833b118603ac0c480cd259613b446388bf118a18c42c0890705fe066c091876b0aee144c51b8ac315a6574c13192af09a62b2251bc68d2762342c9e04a2782f2016419d88c301d6062406688c70b020d2448382ff033632240918acf0d1a4d949d893c10dc20e1c64b80d5166628dc5138b10992f356c64b8a27126e352a666c5c70e1e4a824cdd64d06764eda269c62709a649b248bc4bb28f9241e02c834905fe245c0c78733120e1b8c17d81230b021f043978ad726ca15540be87a9254e2b040db934f0469245e17f858106920164289819b02f20cec3718917022204bcb298be30ab64a5c46188c501d618c40c484c9070e4d8467a49178dc61ccc2c087c10e5e15dc28981830aa615540be87a9254e33e494b858b08ee111c22583810bd2196c3488cfb19fa266c5f18917199933f609a82ef283d33ee13092012e1133e62bb81830aa60cec0bc87331186233c075887f2b7206244ce899b17da2e64b9280d517120b9c5ed8b73092e53540db844b2e2e4d3a67acbdb01aa2e62666cbe317b6241423f8bc6965f157c3bf4907828a1cbc17d9629024615dc25c852304ea580c4834a37926e4abc6664a2fa52e2cda513c48b2839246e30786ae91cb189c3624813889a112420984ac901f02247264737a782060a02cc2ff0a2601640c788e5101e0d2402c82fb0246063c2bb82ff0a26230c46380eb117e224c39b81791236189c245894b128e2c2c409876b0ab6060c2a98adb068e06240c39513019a035427683e116021cec03986e127f24a843568474923701640c782ff160d1cde02c818f06920bfc2bb873705f60514091872f2c52252c58184b90a4609d4483c1710746246c81f48fb8356599a472d63f252e204e5858c891605203e1a4805905f60514091818f0aee0bfc0c1817d1026203c17f8059031e2bf2409c2fb028a1cbcb148123021e2bf42968ae12d92060a407c09325751cde3b2855f118a4b3446184b30dd227cca198779070e4d6a363c08b257501661a4810f05fe144c2c0819b1026289c02c92970b165ccc5178a311b2211dc2418da526c2104c1dd94d52bae0e74016405985fe0d242c0819b1026289c46188c5118e2324318889326da23e440786c7091601645d88bb911ca04440bf87370011239617f88c3069216040cd8813144e231431888c7117e224c9b688c911f2203c36380591772189c0bc80eb0a265d240c384ed0e761b849d8800880b3122c1e4889f01d6107cadc8335068e2394088812b2812016447d8db480b3144c2ad805891cb122c31385770a261cbc6a3876b03061ec42a9869b0d8a19bc225844d0f2a125c1c386e12eea23ea363c80f118a18c417f83490b02066c4098a270aee144c3638bab17622ee43b584a10ab65d7c37087950d1a0022363c80f118605e446488f9118e4db4462863101d60bfc1a485810336204c51385770a2604d4adc8185066a0d1c0668d4711ca04449a0815700e61cbc3b587b10d3634e448382611a7e156c26586e10e721e5433786c691cb160417f85770692066c40988c3101e03acadc83471a8e23143188a270a26060c2a98d3f0ab634e4250975f088e1b841c08b2f035633ea407c8c3118a18c407582ff069216040cd8813144e144c2af8a370916203c088939b2e9a2ec2407c2ff069216040cd8813118a230c075855f259a002439987750f821d945138577030615540be880f17621cbc3d488e50dd24a9c08096ab0ef1203eadc8335101d28de5138a3719ea56e251bcbab146e2ec267ac3471a7212844728d3e80b301642654b2f918a18c42ad84a12ebe1b8409a88c301d615dc0c181730aa615540be93b7030a111c9508335019a0e7439687b1260e242c3089712946f12844724a278a2604bc4828a372c7e162cb998d9908ee120c5148a2727aa5c5cb478d8e946f15dc09785131186231c46480eb117e224c47c8a370c4e) (q (ReplayFast.packedGroup 6 0xf3c3b585790a260df40bc833b086a15742c388c3118a231c0758861113218c444992cb2b72062427584ed027a04ec22a848506fe134c5b7838d16d5134e17c965f17be263c4c58b910c4e033c1ee83e10716248a22ac513079e0df421a855d0b0e230c075833b2b72232447c88c50c6205e446b8bc309122dec22a8b652bb64ea222ac97d12fe0f3c1be85790a260be45ee8271036e597c11b822d177e2e34337868304c65c9411186cf00261ce49838111296110d619d81790a2610d422a8cb709a64ea4b998cc689a70bbc5b34455886a144c17c965f08aa4a5cb998de488ab0cec0bc85131186231c0758893259656e40c484eb027a04ec4c18981179a122c3138b8f07ba5ce41f044359776371c67e82631a91103e90183d924210df63b585790a2605e419d837d0aba161c46188c5118e03ac43088990c62224c96595b909d613b409e813b173a0dfc5d38ba3071b4b6c173965e86fb35cc5cf95b910ae35ea17fc3e706660bfc2bc80590b02066c091837d0a5a103c0a282fb2bde23ec1c692ba881f0df46448123079e2bcc94b88c301d64b2c0998aaf081b0c3cb00437d8ed615e4289858106fa15742c388c3118a231c0758861113e2264318889302f20cec965818909d604f409d80cd08aa134c26d837f890a1574289838913de10cc372853b06fe103420796b70869136e09182fb118603ac96584ed118e22fc6448ab916662b3c31381b72c7a1cea269c123021e12bc58a8ac91566253417d88fb036e2b7415396e70e1e1bfc587943f08e6134ca7444558a260df42ae8587118603ac96584ed09d6231c44988c50c620f3c644968515e62bbc26d92db15ed0df664481230a260df417d8b1d161a4a5c46188c7164203ac45f862715964b2c276873b286e2ad221ac55b0a265dd426483df07ba1bac019861e88674b44b2a843286fb0f3c578433385fe0f9c2bc805906fa063c0918c8915fe1154397814505f658a4199852d257657bc1c6c08b01264c1a199c581095e367c24485130aba161c4638893118a22643b585790eea0e343ca866f20462c0c57e86f30712503401984350866488c2078332871b1b84581838d15f917f629695ee88ab0bfc289805906fa063c57f855d2ec2161a1bec3e70ed60bfc2bc80590a2616040cd886d0aba161c46288c70c624db445790bd120e12cc499811102fe52d426489170dc20e443ca8d9f06fa25e4bb396b286fb1b841e481110cde0df49a3872f091204ac08e85130aba161c46488f91186227c075817908aa17f436286cf0d361ec419a93b72b3606222fec5130e725d1c5b144558912025c22a8335276e061c0c48b8b02660334b7394cb175e00b42d4c49b2cf9115617c872f0cde1ec434d865b139e18f413085a92aee084a1bec4890a2615742c388c911f2231c9b688c301d615fc0bc93ed2eaa2e6c09a934102ae061445a873900aa01f436287e108aa17f41be4933915e241c289855d0b0e16044998d9f143a25b447d82f913a925b62bc818302e642f4289855d0b0e231431888c301d61dac4b6808f131a5c7c9db8b62931b0be40dd8051054e0e1c37092d092db1cbc0c1817d0aa6153c0b983c9118603ac399858112164c1cb50896d276e5d4c0c4496d8e5e0cd43d8869b068e282c5c58a091a7a2b1c17383b3191d24ce2bc818302e6144c2ae8587118603ac49993b727c22e6a483d0bd0a2615744fe48af8a2615742c388c301d626344838111115e503431048af8a26161c46180eb115e25b250ec8c301d625ecb3d8a0c920f15e40c181730b02144c4c68d9f091215742c388c911f2231c449876b143a2c9c39789070c4e0e244f783dd0dc2544c3ca83350cde289c3d8490782e6230c0758906964f1224289855d0b0e231c44988c50c62230c07597552e224b6c379940d2e62054ca8983451735287628989fd8b0e230c0758a1c931b144c2ae8587118603ac4638581025e4f54b2f817305ce367cb9d8907975634e49db486d85fe0f9c02c8bad10da42f4483486d8b02367c2898d8d10da5cca483cd9b252e21b646180eb2e1e56e2379c38910d91b8e29694d902e10f9e37986e307ce044402c82ff0a261604091812f0336263446188c5118e03ac318936d1a022f445f18179067657740c48bc7019a2e6406a8b7317b65bc45c446f385fe1b8c2898059120e230c07583e702461bca4c6c587252e15746f446e38dc60f9c2af8513022258fc46286312736230c075805905fe04bc4b68d9b13fa56e24b6c123025e2ec21f3c3e712da0f3c4c6818f00b22c9c5d48b8916e609c417c81b7054e08dc11686610bce1a3a593c135164e5cf45e9c8c301d64b2a593c2ef026a354c0bc96251be52c461a0818a946f0be40db829e931b1b8c4b6c3e7031e016417f8513120e230c07586f30abe144c17f8059120e232447c88c5118603ac1f3818f0e6616044b6872f131a596c5d68b8b02f25b040c481871762033406a84e70ae62ebca1981830812155485f8bab0f82367c24287a90cee289e34d88e4931b0bfc02c83e7031e144c48388c301d625b43978733066a58544c649fdad8238ba4c6c5810f821eaa4b6c9332b724fb45cd4933a7da5d4248ec6e90ef10f9e02c82ff0b02066c1f3891d0a262c942ae858715822314318830f079e2bec49b8b1912662cdc9ed86e12d462b5a48ec6e307cf) (ReplayFast.packedGroup 6 0x17fc32a825117b54ac6979931325c2167426652a18406191284bd09721120f6477f52999f624a141ec92709e7b45941ec8f3ca51b00dc946525580b20b52915c5df0d1d480e922915904a2447a900c33110cd41ce97486610176087a81fc79b0aad3cb63298d38856f0adc10b4f1d84c62ba2741ca9905aa2bfa717c33b066e0ce460d4e2387b255326f9c143122936c6218954c9a1b175cad2447988f234326d4c5db2a9534ce60e83451a65246e28292bd123536960a2834c99db33b40cb8ac29b3f181ca5983e507561484325488b8c8a190c393888a9ad735ac94c922f0d6248c26b5d23324721af491f4b37a48e1ce491e4b3180862c0ea21839295c71daca87442d85ea10b464b4acf82de058c282405d80ba4a3a550c5d72a812a1e24485888c37186c49442bf84720afa1bec37d16620dcc0cc8b0286fb2b8c5508179066a2b3c54393b726721454b2e8d9f06f92b8e1b98b0304e62cdc2af8aa103222a1ca6f88c301d659ec5714b3582f25daa567c37303222c0a1b9c373166a2b3c6b54d7ba84e0d7a58ec33106720d721b9cacf069e0dcc0cd4acf9af62cdc3da876b154216045678b1d05aa2cd438386489af736941988aa1067605e409a8d7b103536960c98a869b3f2b3c58e4d99892a21626cac06f03b52f5e2af8515284e2f5a433c26306720d7a3bec76510ce1df2599c31702090dce0c98b3127462ccc59b8aa10abe05e419d833111ae0dcc1af4d83867e4fb43b2833101d64d726bdc37316651efe29387bf26a135ce288848b0d9e23f49ac973282b304e41768158959f15e43b58d73166a1ecca688ace9ae72b3c3b585790d1a1e4c3da8d6b9ad62cc26b6ce830f423a3a6b5c059154135a60a6819a9ab71c242ef82669aa70deca2d4d39a656133269ac7230f5d3476305932299d317646744d0b8bc60eaa681c42707aa0e4a674c4c519d24c6c37a4d01828a14b49154cfb87ea191a67cd587251d33ae2ff953699cf11d42544ce5845256ca666c6b52b39331e359959c9987176494784c5196f53b44124c978daa0a025d4c037175201f263ec0b104d6036c3fe883c97430ab45d04bdd906a20fc5edc1cb000a085a5ebc2e9144d2f3617494a48c8f178c323439f89420e7c48283992172047cb5781309793041c08b4bc397764fac2574bbf9f0a0f649164bbb8a56149c2574baf883211d25d5c6b90d7e4a225d4d5ab03392e8e205847b0cee52ac2c44ba1a5e61f44ab4859f05011ceea9883928b07144c31385831e3a1cea5cfcb9f238a1adc8de4b9f8d761ae493c4b9d80aa2e6e018807c972b08040b5809a972302dc11143e189c213ac1f041518a3213ac0a883e0971f144c2c5473f8a360bbc39f4b7f86961cbc3dd852128dd2df6293856d0b252dde2368471078603925bac01b03b52dbe297875896d302a40624b6780b6090c0e54b6580c6079405043c78c260f1a593c76b2cad2c462be855d28292bce19e9342958f1cbc3d84ab98e5e088c33487a8945f0f641c94a27866e4e5a33cc6610cf1287603181eb03b50f8e088815307c50b7e0a482de941705e419d818893fb051439389fc8a6715dc2994a09869a3e4a4fec3072c51263e31c863326ad26360c5818909c25d924c5c8192a06228c26e845c9307157c2c44981868e351200fc01f004a03924bed0732b7125e623e964492eb154c95849738a1252c24b7c5092ee925b628996b492d710f499d49698a165772335c66b293524ce1678e23262e088a491c8fb28d5241e17692b691e7145c67248af8aca583a448c399073e241428f90b90222047c57094c502ad21b6279938c90af495492986b124a11da605b96f48ecf07b413e46f3aa4a01241d585ed0eb5116e06a845a8dd7184435746e58e4a1d72371c6330eb918f62f281e726ed0e3617e838c8c3f0354588461ba6b258fa1c8c80926da03ac463839088b34fbc22c453b878211ba276c4132d35139e24180d50d46540c0c544d3832a002222ac4551b52365222ac48b2eb510d62af855b1c0d10ce9ac8f2d0723537c29c93b6871f148463e438d8e4e0a8413387590bca13dc29582e111e64dda1bfc5152cb10df6b1f8a2e86670084013838301ca11ba17fc135031504f628a963e819f0264371405987ce15e402c851306660bfc0c7837d217a05e419d837f071a15742c388c3118a232407588990c6223e496595b90312139c09e813b16de122406681790ed615fc4b48b6b12d62d7c5b48263019e42fcb7484090d3610cc45b86cd07220e3c3b487670c350e3619d8b672e0a330a1bfc33b02f242f41e7876b0af2144c04b837f0aba161c46188c5119203ac44f88990c6223e496595b9031204cc27384eb027a04ec06684350912115439782f92c52134c13196e709da09c40db8237071a084a276c10f12de2dfc1dd849b217e575c2a996df09b704ac0c144d3812e2dd44b88271036e040c11b82130d0650d222ac489019a227c2ae809702f242f42bc857f16ee25d44b98ba304e206dc0818237093619bc5d0840b076a0344af58433116e1a7434f803d071e1d9c4484435819a025c5ca80d5170a5bbc5eb437f867605e41e7837f086a4a5c5e4813505de58946a74435812e0cec0bc88c3119203ac47c95b903122e7c0668b7d05f209c40db8b8f020608dc109826308ee0e3633793e886ff3794b828bcc86fb)))) (q (q (ReplayFast.packedGroup 6 0x26441c284bb0ed6155c0b9893907620e0428c893d0676029440b88bf1126257c4ad82ef2ca6189c240811107ba1cf4a3984c506e5264649c895f12c65b4449e497b825e5a32497c56f2c0512d64a584b5032e28d225ac0d109691a7e28f96128d3b1ba451844b5896a28ea25bc179290512d602c89b288b71474b0943158a560c54a2942af8a1227ba068c0d108b6264449c8953127a255c28a895b0906162c46180eb2cf62502068c1951322116c1578953146a25ec4a580d1145211fc5258a3d0abe283446889b281a31c8c4c882af12f6116c51a8515125e254c1c083790b7e16c42959633147204cc2418a4b147a1d942af8585118623149668a5714561a3c33b8779136619dc075855f0eca120c2be8179030a03440698b112db62e8c25a84b71d861a7434f803d290d295e1c083850aee57e2525d4f727f928b60ca89409447466c18f91809393449415691f6932306444c84995a9ae0df24c8c18f055e252a426c0990c7e57c229ac7bb1a69116e1578199032e252a157c2af1446116c0cb893888b7064c157c2af144626540c78956855f254c22d82af0a6a4e8c4e4453592a6116c15783812c2204cc965881901d6228c46192970a6a34b42c49527145914d61c085350aba09d4530837d14964ff4b02869b08ae2902157d61102660e0c25d852f2bbe1c8c2af83310eca1ccc2be8381003200ac0138021109a26b419b8991118623144678861113e4b3443f877f267a0d7c1ae86e1134604a459989c3137626d435a84b30a120ec422b88b50a7a0abc19549918abe547c2c489b508ee57a449e484d8abe0cc43b2833b02f24b2c40a80eb10c64b34461935d06560cb43bf933d252e162436a86530ba611ec378884d0cf5116e511895312ce116c2af899114ae16224c8c1790676230c075818901aa25c222dca2312ce254c1c0899d14b2549c4c885090e461ecc3b5845b12e134b64a9951f1492162423b84832bd22d0252cc95314af120c4cb4a2d89062972511c9530afa0e041c28a2d0eca0cc4511833b014a05e46438815261e0b9c9668a5709aa296c2598563111e1dfc205866f2c15295e0cb81b30dc25a6426a837294471c8c5168a2314b226fc26a82fd137606cc370969914ae24aa52cc5152c7e233c52bc87f135648044e14a23829a006401580270042052c7648a23135a2f5c4df4a2386620cec0bc8c87261e0ba45114a5582f2535a516d3cd139204d496580eb11861354530929714d2065c4b149b990ce284a4c4c6e12d31254e4c4819712a526264c48a57266e29524c4ca5513724b6c4c48d2d145a05e419d930f279a29629a9d2cd2d314cde02c89b8a5b7063c4a941298a4604a2764c5272c6534b60ca89529a4f15342824d1f8a9257d2678c56b0b253066439883e95e7149c3dc8754959708949c64ac98ca654b2501c2990ea9244609c82ed29d64dc4a8248d9833e17fc46c47cf8412523410947bf85d22bca0a3c19916f61efc0a384d6879b1c143c841478326065c5698c19158a160439980090afe15ac09f871d05d61ed43b58acb14f24aa428d8a031592189c9bd81471d92243c48887cf01d618c499b8649079a4a6c1be86e10a72131a60cd3cd15a925264a4815a96f7065c5494a038ed65d023dfc19709ae1ed43b587fb273e1efc004827b15a6064c3da858119da15ac1318a0316f614942c9939309324fa48374b7b981a33f45bd4a038ed61ccc1e48627238a27de7d0899325464d4a3dfc58119da15ac9cf87b50ed6064c00487fb0d361efc5c38a071406305cb3d881911f22e2432489f71a5e1e4c38792a904c619bca1f8d150d96120468f4b898dfe4b6a56bc197032629e226bc4d7286a34b226bcc1909ae2e2456b8cf109aa349c698d4792cf52b5e698805918310c061a5872f06021eeca0587aa89af063c56b41298252135aa1ac19715ad4c0e290930295972b2c16a8ad4a7ab305460b8627181927de324870f27a90f1e4fb83c6a84f2b2c2428ac8a8431c9c282541d83e6565240ec18d08fa13ac40e4a2f806e28baa0ac0210056052cb19540b8e4614ac4c7875ca807048c47d54018942112a9f5c7231a6a51c43d553e9aba62a4a9edd10520c6093c89c53d5a7ce1e4a9d8c2c510e14ea603988f0a7374dc45e640b5816a2ddc074407f82a600cc03f53998bea18ac46d92f304a24b7a9cbc1a1016201543e14ba1820e2e82444c7dd00821314444539183da4dda9c6c0472bed4dbe024943ca6b700c42148a2ea59f10a458648899112046a484c10712110f9e3ba83e6944f14343748a27259e28ca483c139120d4d463d99400a6833e7c1ec9262a67714ac393830528a5229e0bc833110350496092852302e1210642088a6a6575cdc1b0531b85d6289a746ce810eee3a3296dc76d268d362e290870b061a51721c7c70b071d3626297831302e136160488170986b52cc3224ba7866a0d7a1acc3591df6029257bcaf71869169e38385a70c92356ca3b826695ef4b6c57b8d8500b236245d38d8b0e0e19ca96dcaf71b0a2e9c6c587b300b2362257bc19715ed35c6097930292934db44a44ba795ee4b6c6b8818f032e2e9c61a8d8502f20cec987531782f24c3a974c52b27894b6e0ca8af6a5a315d43469402a57f14ac20252bd8bca5d6295bc1ab034e0b6a517c5cf145d167e0058005055a0a042cf81cc97b7) (q (ReplayFast.packedGroup 6 0x1a343e04a0f879250f2506c5690ad654aa227c65504a2113a4d5c65504a202b4227d573089e085a4b8d43f27f92506068897112822844094c49507020e140944941928231f450c494192e203443dc8a0d141e26ac5098941122528360688381070a009c95591d101de5afa4d5c9710f72285c4d58a1b0cee16c42df841f0d1e0e04a1d49ab92e2285c06883810ad61dac3da891702e6283439193fd1a0e149ca938f931d921a6c23b849d093226ac50983350266283c2b0850b030e0e2440a88190c6223e426386e103664ee4b488ba2941b25c43da8a170b7216c450c8a15142628b46788525141928b650c8a15142625c450b80d10b7216c424c8a0d941e19043138389141928564b8856b0ed6245c1c0817f28e528364b887b5070249aa4a0c49d128125c650a8941145a2834068838119d203344d58d0312e24d845088cb72cb9340e0c7894099d32504674818f12e133a650b8941145a283450a89ab01a20e1485f8a0f13ea4d9c4614cc3a59a22ba65bc8c301d6282a63ed25513552e8e4a5895b04c625025cac0d1070a0e0c080846e96cb0f641ca482390464a3a020c04119d12c7612b8c7c962338bc6994b03807e330a579c03b1a1929a602c8cec9373010c4dc4a638062563a0acc51b02b1296e05b96be94b317546814a5781f62e521cfca57073d295685e965e855f15741574a07804e281a526c2291ec1292e3918af2948701cc9464a41808e2d924bac1f12b790cce1c28332883b152c4ba40bd817a1072222c44501a128d609c969c92470be44914801a56e2002512c6672dc51cae25e872a91e7122c47948ad8a1a22b250fc47d2c8d226e2b0889a940f0094a2c4333866603424fdc12f143d27d6288973293df04bc8b949e3aa1a47e24f0c1f32b31276e0bc855f06625cd24ddc5770ae64b224dcc5dd160526b6294852f0f81269e2eb928e932f08f405895a092ff25fc4c8d4c1154125fe01d842b018925b623d8b2a92a7175caa54945889612b41ce844c926324c4898824b20ad24c61228243213524b67eb8ff904ba3eda39ad10d238e09748354595a51e16545b3469f989231043748c468bfb06dc1878208831303541a081888afb1ba41be44e98e3a04e445a44df85220a4c26c437986f2290225ac5150f7e4c94a7e441188f6157426f84e90b0a4fbc1da42bd8ade578a094c569088d034615e812901a206544af43738eca251215ec2bd00b20dcc094819512ad0ede52e86e914e10de63748a4886e706640944323a31a08e488a42bd8252065449e4129857a0dcc09484b501a20c8c4df84a512790c8e1c0838305aa0c8c29284a512a2127c0c983ff275224e2191c95714ae293215ec37312a6144c2fe82bd12da162c461893d01d64fb44a142bd8bfa0dcc28984b50252254c02c8a57031e0af45c796b10906293a15ec3c9057a1a7c4dd42bd86f2006401580270042259c4d682ef0ab612cc463936d1186214c289857d0e3a0cdc09c83b9179a22d499682bd05760edc1918411125917f609485fd126224e41b98513096a254c4b6858b118603ac17780a50e6925b6241895a8e6b270c1b98513096a254c24187350b1524c61b98513096a04a402c896705de295c4e189b729fa1cd6467887f13560ce49a146718a5a577a1b9c0d1096a0dcc53381290ce2266434f8a5f252e230c07580a5138d19c634f8a5f0a5a299caf78a25138e187619b8a5486e703440cb895e825304a41ee837287bf26fc16a8a4c87bb04bc2b883810e2213621b9c3730c3a546c25384b507ba25b406896c712a615f41c08671148a298c52e8a4f076212cca3d855b281a0e244f788c3118e498439a8739112622d48fd83df13c2053c18789968ce30dcc30e951b094e12d41ee80d12d8e254c33886a3141e0e04313926114220e24509467181a2546c25396c70ce2189ca7b92748ce3546c5218a41147e51ec461889f12a6283cb7389b48c3b12d41b9812907ba187402c960d0d1a269a30ec12906e6583434689fa87bb03444a98a6714da297c241947b118603ac4e38a0b01aa2862094c37301a25b1c25a895306f21f0409483dd1322299c4988a47086a29cc52f84832a321d9419888c5259a4cf43bf86ed0dce19c4503897f0c3a1ac44f188bb036e207c0d894f721f926462e185b106e6034425a87c102521c54b6389912a0e29a4b038a5a9323170c2d8837312a6034425a87c102520f7438a96c70702120c4c88a4914c2189ca3d926b250e231c26290c102462674177949e9323254c06884b506e61f0409483dd090625b4198855f0b0a231446792cd10fe4cf437489b887bb29145368a6314e2297423f947b0dd24d4c462412981a2254c1c083dd148a29b45318a7108fe157ca8c88c5119e4b3443f933d0dc204a44cb82ef163a285a1eec0d112a60f745338a4714e6120ca8c87650662157c46292cd115e1dfc528866f0ade57fa1eec57307ba0344b6396032be626744bfc33124790f7626080d12d8e0e04177857312fe1d94198812f09b21b844c883dd242126467ce950692ff0bbc53493ff14910f761ee838124d6170c2d88ef9051e0a6486091df21f201040838cb7251d0f761c0926b0bb21774943829921f10dce2c084b501a20dcc52383dd136a0b5451f89db13ea5d3c4a643dd832625fc5238a492da226d21b9c4b5032e064c2b680d112a6) (ReplayFast.packedGroup 6 0x1ce41e483db07b239e47388e6f285e133c21f8e4902e208d40a98b8487d30fa47364461883e10a473880fd0f4510e61ec8cbe874f07acaca4317897211a441387e7062e17742ed85d11cde39e473995251c4a384c01d805700fa01e41e48153099e392218bce2508d20c5c7378043104a217c23081ad074e39ac21c8e790ab20aa436e84b905e60bc439c814d1ce639eca20836d045a03ec102827c8ab311a4413881f25e61f4418b8e6f008612fc25e87f30ab2221c733443988d2207c97987d1104e1fcc18b8e6f00861564733854f0a8610e236ec3571cca39ec0128e3719f217b63d08e768ab3167c06043a788d20c5c7378043104e1f9c3f98461038a0b9c709805700fa384c1ea8e71008606b425c83a7020200941be8e3707122da21d3c22d2b8d0c5e41488bd104e1f9c3f981ad0972389401d83170ab2384c02b807d07920e9c20f80ca8ab312f425c95251ce617ec2ac8e71091a0f24315862d0d7a1ccc39c8e7b1cea39e43c4969e891b152c25c854309191566735854d0972150c1f783a7281e10fc73c8e75046a142e3ca877709ad0c5e024804d1c26392402b8316891b501c1d3446994de3892232c03b1c4911867358e6d09f60b9c27e81c505c612f425f888707d30c6c733436b86ea39ea1b4ce6d0f4239ea18bc03502a656c494741df872622a4246416d88a60496aaf810590661ff406d4025804a57140b681050f425da2082d5c502da009409280f506d204140cd84990b1e1e8436e4105ab8a05b41dd8105004a049407a964106d2064c296827d1b4a0264201879f2602349c964974b0bda2ccc3ca87c082db077c0b640b588da02d423441df820a009407a96412b8a0da4209831703be066c3cf879b04f61f04299868d0896113423285ed075612e42918da50a09077eae28413020a125401280f50f4202d40ef4317804a1ee41b4810501ea066c297834d1b4a0c1c50c416d86d205b41a641dfab8a00943cd84690f4203d42c8846d0a9611820b6c105004a03d409283692b8a1e843cd83170336051413d827d095e0c0c0ef8123036e285c0b6820e862f00941b4879b0f42041409280f52c8257142c8819304f609f40ef93cb05f206dc10741df81ea01a4b7a94af017211a42364105804a049407a964106d2571406685590ada15dc2bc81810ae6066c0ef827b04fa1cbc3e089ad126e39340fb8303020a1d6c3798a5b046a1b84337831706d62c7c1be8b1316722c141c484870662488a1b5ce0318ea36ec6f78dd90a16282c1c4836a862f0df494b88c50c624b344b7970b0eca1de20efc36901ea15b40cd85730af215dc2ac8545004a0494b2095c5019a1e7c3d0810508da2ddca1184f3078201ac05b83a703be09f43e083170eb61b841f48b1f16260df459c8ae50712121c894926304a245921f4c3e914ae161c94b85111b85295e46180eb153a2bc4b948afe87d30df428483e8820b06042bc85770ada150c07a846504fa2b3c25787c1019e04142f689ba804b0da4012834c942b070411a416989725a4a012c0f5004a4e4c3fd836901ea09f4ae2802508ca03d49c9858d024a4f440b481a5037a4d5a2c6c021004e03920b4d5c5004a11940928a5702d22ae410782d705b2349a0b4ca57024a03d401285472c820da42c6819b060605a450a820e94af009407a964106d2571402f8cb702da03d4ae283692c82009402f8cb702ca051452b8547142d32de0cd8499013931f6285938e95730b1c1648d268dbb508c97d841b2d7d18962bb9406804b03d4b2083692b8a18940cd81230dba151c2a887a5004a2dda36ec33302460d349d68da514260bec35686ab2aae58a413d827d036e0a9c14f82850b8e179c11a4625824a57141b480f50ada09ec13e8593036e1b743d292d52d7e5bd4312820e884f109c8139265085649ba516c3d5259d11a627c84690aad286e2a5846c9433048c50b4427884e49f42149036884f109c218902c942f59040b880252d7d285601296f488d74014235900694271fec1a64a11882623d62bb844a88d7109c801446188c2106c072412586d203d413e81f904f65714092818102fe11ac1a688f5046a177c508854b0aa2104c20d87fb110603943da93fd00ce066c0b48a129423177c1a6817f0302048c0cd86dd142213e42a68a149423155c508879b285923d605b866b15722ddc2c8957c88c3019c03586dd08c11e8e2c884ae88d704940bf818106d203d4ae2846b0f4a155c2788a172af904961b480f504fa080c10295c5024a13c42a184fd09f2152c2a68171033628641a641258f4604941b480f504fa08140cd8da527e504961b480f50f46066c13e8203040a04946d292ba87d315742c3837d11860abc0758aef15365ca457e412586d203d413e8203040a1e8c0cd93f92b8a23d409285450aee59b2092c8f501ea59041b4827d04061e8c0cd82051b4a049468581830aa602d41f48813095d23d61b480f504f61814aab88f48f470da407a827b2c8257142b680250f46149c29286dd254e181447a47a381ea59042b6802501ca019c0358369275a1412230c5050f3e1e8c2308592804b006c0128027260d286650a8a17a7264aca50ac46d0b221fea509c72f2bbe4f14a59806b1326039405b82349423155c3b5888287d30da407a827b0aaa52bc05a806b00ce0d3439787fb07d214142c8874f095e))) (q (ReplayFast.packedGroup 6 0x11c0d2854f0a9a152c25d84b9097e150c11580bf1cd61e5473a802d0eee018c0678e591cea3894734803f1c9e152c27d84fd0a8639bc226843105220b8473382ad1af904de01f8e4f052e0da2067d3f111c20fbc225403f826e033c734803f040203ec0d6c36f04f900fe01f81ad045909ee2fd8b6684630124ba541f18ba217ec315416b82d6028a0f4c0c525f21f7209bce13046238dc02a8035026e0f24ad68900826f07c47388e13046238dc02a81371cde0f545d44137819e39a40f481371cca080c325874d1cf2176c1188e371c2600d42f19391254239643028cf91ced08c609b8e6501ea07a409b8e650462033c734820304f908c609b82811cc907c609b8e65019e39a41b781e9026e39940678e69040609f409b81011cc907a673980cf1cd2384c01a81371cca174448088270fce20a445e81f11ce200fc0d681e905e208d20f4c1f11ce201f402a80571c6e396473d80f903d20dc413e41f187b601f402a80571c6e39640f493232aa217cc73b86b70c5504de7098035019e39a4480881f1052208497988bd108a07c473881371cee1aec23482691cb2092473689751ce617441ed9562826f384c0f88e71006a24044108845105222f441388ab0fce033c7348e11096208c473985d10d860f6c22f862b0c5e09b4ac8807d010214542fd85f90bee38dc09b8e59116a5014487880911860b0c39f94eb2c7e4a5c4848e668463384c0f88e71006a240441387e709721814118836d034e005c72c805700fa0f241ea8d0b1cdd08c6130803f035a08c20f8ce13006a24044108845104e1f9c40f92f304c211dc0f883c907a239cc232827b1c6e015403c851908f2123c72c447984c200fc0d68e1109622d9c12186030c02071c1348139116a23dc9de822e84f707c423283c904f6119c07b84ac88cb384c13081f107a239cc1e484791ced07c670980351202209c3f38261007e033c73481ad2b2238dc118807d00ae39642328e730bbe07c4305848d0c851196732803f035a389411893691cee1ae4aa143d1807e06b4178823084f709ec7098e6507a21192247c0cf1cd207c4325848d8ea239ea23cc03512022084422881f25e6033c73484691cb207c430593491cea1ad4134824b264638da234c2452ae5119601a8901105222f441388ab0fce1fcc40f92f30b02033c7348e110a9612c425c854309e239c42c9845f1ce61d4423283c907aa39bc2f183a5083e112c7128993018a17cc3058605000a396473b8245039511960678e69006a240441387e72b2201f471b80571cb207c468e445f806a174436183db2b2218ac317848f00fa020424885f50bf217dc28d840b026e13bc450845e84f7384c01a80cf1cd20dbc13d820303d224047398e59104e015c3f383d11ce20f6c5cd8e2487a3164473d42f189720f241ec8e6f087e408a13dc27b04f90a3e302836c84f7150c278828f0b22389470980cf1cd2152c27c8e7101ea38dc237827b1ce653241ed8cb9192203545fc427b8ea2192c1e495af173900fe0678e6905e22aac0f48e59040639cc2328e13007e176c01a928f104e1f9c02b83d104f601f41ed86f288cb0bc40678e6904022aaa230c7510f810f461788281819e0dbc734403f9cf2033c734803f09720a0473d428f8202164a140c74b0f1211e201fce751cf20bc40678e691cf60dc4004829b1cd6392401f88c1103e20943e8880505020cc40a3428184c239a473d8371001239e414d828f1cce39240838e6b0e9612e408b814d2892046418d836110f221f445f9359252e34ac2728a330e320a021b4c54f0a86060a178ce651cd6033c7348aab061200241a98e6d1cf617b41788e730ba2033c7348aab061200240d88829117a1ae42fa94dd0c520be41878e6b06d20cc426b43698a2e384425884b90eea051c5c28d2315ee34a409c92970f2e230c1e884e885e339ac73d80cf1cd20bc472c8aab040e0c247098009006a0d4c73687a11cee0c5e1229573105a208448042f1819e39a40f88aaa819f06b418b8e59034e39ac1b48e6506ae033c3058469104a208442f884504ca0bc471b824b048e39dc736836d045e0daa1b6c4bd0976177ca2f436b80120db473d42f19cd639941ab84b90f920aa4178814d045a5102067c3691cca39ac1ab8e730ba206c44108845019e39d435f826c819f119418b8e5906d6384c0318e730ba206c441387f3034e12ec25c84bf019e0124ba5802d083e123471240cf862e39641b58e1300c60da47328e6b1ce617440d888270fe60d5c0d382e7035a12ec25c84bf1cde38941168aab288239ec0488165019e00b4230848d814e03221b5c36905ce06b40398213045a2aaa1b4c36b091a39dc735855906a20da22acc3171cb2123473b95711c2618440d382e7097a12ec27c84fb09e2156432d85c70bbe179c2f48e731cf21d6c73784030e720f646cb4559835a156236ec65b0d5d156611a8008891b1b741b583171cb21564739860b2b32076c3b38e130022014c01a8901104e1f9c03e8101079239c424683d51cdd156636e836b04fa17d407d81010ab21adc73846dd9cf61a6c18b8e590a9613e40f581ed1ce617d42ac86b70d6239c473a879f08ea1b723cfc54d09f600943d846f3820239c236ec4f909e2164408084ab095a10fc20145599c2600d43af8829117a174417381ad097213f427886290c56) (q (ReplayFast.packedGroup 6 0x2e9e43b8ba69cf339c4224844b07364dca73bd333053d39d624a8d109ce714146cac6131b2920763d58335103939c634595589cdf3c7459f4b85824e2e12687c4811a1d39b62b48495279d39263d78e490f6139ae640868326bd32368318c8d227117e62fc90628b7b16dc2de4e6984c62fca733d35727f53996a1f80e89cb33e842a694b298730cdc61c45bd8b7a1aba3a9c60f0c2214143a982e29c9f0f6c6b744578d46115a40ec0d510391e362b593fd0f661dac38381b314961e34188934a9c9b1224365480d85d220345e646a584c619dc3524e498ed61f0271bc5bb0b821aba71ac7231c5f548caea4e258a8a15443c84e138c0a1d72708c6b7232d2dbe183872716dd37a62a38551088d379e2ba868d23e9343e06a8d0e9bcb11d40684d9b8e461ec262ccd4f18b2366a6f1d1b307b23d626a7c19506f9316662c8d4f1bd238446f18059279a379a6a7ce111bc637946a7834104c6276a708c19706f933066608ce28fa30b5c16c83c68b3f0b3416583c6839308e497993130fa207242cf859d042d370e24295169b0b10ac2354d7d9fd6461a6b7c0570bf6533a699c4f309ea185a696d1570496417211dd5c304764504888824d235108ee69691270476440a696c2390482458a694c7fd1091349e1c1838508da034263ed49d038515862b08c7c9a47010c2ee8cf89a2f090c87f4287850e1b7a686c5130b09341e39382e29a0b05e49e193ec8c8717943214d038fce298a674c2db0c220b7a670c6132b313306670862719810b7e0ec81db0e5e0b7a363c1430d8d32fe38e96369973157c4578489283101d62448074996f1dac3d98792996712bc9eb4159a6da28d40888158992347a48c5835323e52c467178b1106860d1c6174b85861e36125b4c1790676235c1ae4b3380be119c07980e695e71ac4ace4af18baa00f41c940e7816e039a55ccab916c64b8c5b84ab99572327c1768cb295730ba49718ca4946717ac115938d087e28ca415c079105655ca52bd5b50fc528ce11588e125e207e42024a19818a1fbc976875e942f3b9c5cd49ad8caa094410b499384a2242249bc575089524260188d6e920314841d546658cca112a46dc8f90d91234e2908504918315bc9e748bb8bca07e432248b580ce0392455c5e503f2190a454c52b07fd22860f39550911b4a44a5b85090a1e2f9a439cf771e6e0ca47ae43e389160f8c9ff485ba442474c19491588f93367c322479f82f25c6239fcf9b0ef11bce00a809e8d4b590c3bf46a18e46149c0d985e10eb9180e19c8b488c0354548e745f9a20a09748cd45ed8cee40d445745a5854e1e249a745a1897a12e4ac54559849609a228cc245049638d228bd32104d1142e35a864f086219ea277c0a915e512c60d484bd097612c2274c54b0972150c9f888e107da112a258c66126a9067e02d819f25e61f0c2d08b668923078c9d8448f91a609ea246c01b254d11e625e84bb28d9119695887ea88bf172c33d44398bb64a3a1f4c6c31d790f4625e84bb28c10dbe0f2959886d71674a9641c9855a0722178c5a5042d09de32a81370d7217d441f88730d49055668b8137847e5592067c23f0caa4b9c10b409b911a1fd4065403f807e393c2a785432aaa153c2a18183007e393c0d280cf04ee2aac11982f1051e39dc13b803f1c9e04dc0238155034a048c0ca8281013638dc72c825d15590bc67348277007e393c0aa84fb09e239cc1b4829d05e239e213bc13702aa00fc727854f0a8606dc18481e503fe060c7398e591cd200fc72784fb09fa13c414e82911cf21d6c73382e10e720ab467f413782aa0d3c735803f1c9e04dc0db83690522399c1b5831b1cd904de7128e130062033c0aa834f007e393c27d84f1155608cc09b8e6906d20a741488e791cce09dc73982f18eb61ce40ca8abe84ef00fc72781c1034a09dc399828f1cee0bc472c860b007e393c0d2828f1cee033c73282770e661b5425e84bb0972171c32686850c8a4fc41e48e6f06f617641b787e110b601f41798053055207721b7c1a30fa2235445d807d0fce212413286a104d90bc60678e6505e24bcc23442f180ae00fc72787e110b601e41798153055a0bc47244277819e3994a8882771cee3964190c469048a4bfa0aac03f1c9e05540e6c1bf03762aaa0aac0cf1cca39ac01f8e4f034a12e40e6836905220a5c7338e6906ae0fa40048335036e0dbc04d8e1316c62ac465681550642065c6578bf70ab634149db409b8a9e152c25d84bf01350dbe7348e6709f613f472c82e106db0ab464f428181de3b3a04dc063005a026c07780be839b048c1b440cf807e393c06781b7007e393c067822b1cea39ac712854d0a96150c0e68e790f2a1ddc56081011ce2112c2158cca839b00fc727854f0a86554a067c03f1c9e153c2a19553019e00fc727854d097213e42a184f11cf20da414081e103ea07e472c8e691ce6173439c81cd27e22384202843f1cd6142c73a41cd9ce617ec7098057007e393c73783d90c5a236c97981cd055a0bc61488e66850300fc727804b1cf2384c27c84fb09e24bc414b81c31cde39a42f28e730eb6100c39c8438819f0da401f8e4f019e017c0fb80f12621033e09b8e69007e393c0fb854d09f6150c2788369053a39e4067938d2b6617ac739875b1cd61e5473a87390eee338a067c03f1c9e0da414e8e79026e) (ReplayFast.packedGroup 6 0x4eda159d0051f0a1214159469594de437a159c195233a406475c8f9b1a9248b435490230bd215cc159961506ca08b49bf86949a930f542148d8d1a92098c6e34f9ba33a406492186c1085634647cd8dc6a00b12147c282bf0b02401489484af246944a680c8eb9145a48b435490230bd215cc15994272c2a0d941165007a2521224b305005a0320afc89892429f3708dc1ea90069bc30f4c6f04e2381964c246634485890a406415f85811f3648d48928e229f3703fc2574e2381f644a26f0c429197b173caa64a598b9610c47114485857e16042429235020212ba242d01914b2344c242923d1f0a0afc23b8de107b63e6c2448429200a2c5491685730bd20acc0c18553197a03d4238827127cd3e6e01880c30fde4bb497b935b245a1aa457890de9a2702b40548f9b22b112167c28031057e16042ef952f2722456488f80ad00ae121491a84af094e03e42289081049e036c3fc87ed2629121615f91570912121458a8cbd04e2344a8abcf850bbe4e4488f952f22b202b401882bf01861fac89492b101ea420252ccf8520320afc921913114b2040491a4a59a48610ac01880cb0fde4bb497b8a59245a1aa455090dea26316042579235085644a6590848b16194496215842924864dbc916510d885610c491a910587de48b285fd2451666420208dc153023540d61318aaca00f1aa49165005885610a48944f9baa8e420278ec229044139be23392c29b4b506c65747d9a5e61f626c3d539223d35e62468c0a97cf091488f4bbb977e48f24fed22d200e4062334c669172126fe2438b1e921f2a6456d80d51601229e33797228a535cbc66d44218712309215fc421279a0afa231d65106bd108e0bc8f9a857f108421182bf08c614a44538135121e065c19d964f02f239bc40d490f8842108c15f84630a52065c584925515fd229e2318529032e21aeb7d8a8c8a5314a40cb8a990ed627f443587fb0d362a9419a856b0ed61e4c3378b270dc2229c43c887b117e23e455390c105de1cf4365889d08ee1494678489d95362a9c3138aa48a53065c53a4463a79a118c294813502f222746dc8e090676206c1318d5e913b593cba1452997ce2f2a231c5790ed61e4c3c885e70336310c63889fd0ff64f9c613903517fd0afe0cc82be86cb198433580bb8176088a15fc42108460afc9e694630dc209cc19a939f06ca2f2c6f692151af10d9616a8a6708c634aa15fd4630af247d42f386e1273e1dac1398eb916aa26fc4de8c33184e304c7358a2522b20afc9e68c72857f04e419a82ed253a1c748f6890f06ca214c15f919c88470644210876b113a14a42b58cf10f263ae44fe87fb2bbe183c21149fd9622401244ec191084222742bc852f27fa3e4c391876b1d721e4c3c895230dee4f9c6d2834d2c2214144fe860f253d227644e818f1676260692a8b1e88c71dac2bc87930d06179c16a8e0914ca361c6af81791cd604fc0c68df90d5a1e02210c42108c6064c44ec18f1545118e2108193031e2c7c16a910d24862cec2978e348847196c23144218842108c0cc96948843108c0cc8195167a065459c81951d6e2c7c16a85650cee531c921891f28662cec39195d52a4617a45dd922d084248d2211c423130222740cb8c7518e24494495887f2402309a211c981113a065c85f842317d22f9419d87650aca1a945c9442385aa3adc75d81351e3a382c704817906761d9464380a50aca206c17382e9102a098426a8af719b24b34447933b0efe108cb5e922c9e3b04d466181791e3942fe5e58179067604d485f881a998722bca4580a4930322744c081971885260644e81971d6e36746db8dbb05aa44142b294c71b72490c48f8723286657542f49019084a48b244ec19b130222746618aa49c5f0ce46144cc399860ce454a4cc3953a066c6618aa880bb174402e4cc38cee490c71788a7198621da453c35d154e0bbc53a489da2620b548ab8b4106762a2c09a8c87014a229c1738815259a22747eb86e10a4e4e128abd13122ae0cec0bc8a8f026a4b0440d5157867622bc48f892b01d621fcadc96e4a2632c8419d8b25150604d4453826315bd260654c819b15fe0b5458391312e360cd433b92431302149c39195232ce944c68988b0a9c5f1c8c2938e2ea263531c48f80eb2b7229fa894d243204648b2893c1ed223d449663a94c718b544560bc82dc920719ac481510d967a2c7c33b8b3882ab4e742f591592a5602b40aa9244a20b5bcc6ce50fd97962d545f3c2d517cd43e660382631829430654a8263154942fe6f582631aa1415e38e82eb0e8140d613893349a07340c41350078862490a231c4630d5d40161a69220a0071c7417584e49fd758b41b149db8676276a7ebce6f16111c4e2e1871295e7349ca7444618b962bca1b8c37108c12d962e78b6492ff02a44bf4f9d81f25332353c6b70d4d2bc601a875e8bc310c457845a18bc21682350c7b90d4137960778a5a94b300dc52c4a078036281a6cfc0f927251cae2d58d9e8b4f0c442d3471389361caa353c2570d4d159e389856697e30e0c1c28de496f32fc45bc4f9b8676206a7b0c27f0ef928361638c348f931ee439185272a4628321f2c3e50f913d7628885869e3b0cec40d82631ac13b0e39382fd0eb5393633b8e4c9c431c9c17e8e209d7b1a14a784e779cee0a820dfc127037e0a7a73dce7305c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c95786448c8f333423484610baa174c88f923d245a491c30581e7009e0fb4323870b281d25fe7c2896d81b2107c86f80352032254e065958d0fdd22ae3ba81f9117622ac0e192f107921ccc383804b245a491c02090b491c700d4abf8af090df17546d844c387da1aa2166c8210ebd07c63f2807a834700dc2e7959111c6558a0aac2cd0a09046e4b68b2081b3406406c83c902aa48b40f885e9023608c41f793a7246a48f443781a322b202b4261919d0d8654f492288b704d2211c42188df2626085c2cb859d0c5522de11e82392102447c0f2955090df437c0aa922d02364e9c91e9019007603641f7923503e20f24437919d0d861f14aa18827248a1fcc06080a7015a4a9c8ac486f8ba2406401d8d132b49068e3308229217a1a5a08dcf852032055491681a327e200c40f8811b0182029c0568f1d22b1068e80c8f85006203641e481a321be29bc80c47e980620e5e98a8ee72b210afe5ce88e30c5507c60aa922d070203641e4901924860afc1f983ef00924e9c8869235247a1af40f881a50be24fc44dd8b21010e254a0f8d23d248648d435e901921be07c488f8397046e34621cbceb912fe420407881eb2646567c76781450c2507c60f894db15410afe9218155245a0e0406c83c920323e140188397034a013c2f893f113760afc8ce88b721021fa491a83ed247a1afc2e58d6f17411fa67c2901901b205549169243072e1fa49f842bf82aa48b480c80d9072e17c402789bb27e206947c2838107920afc2c0886f246a0fb491e85cb116e42047ce92450d62086c8ac93991743447c0348953825e4c1a10dc225043522de0aa922d27e24064018811b262921be0aa922d203203641cb93f11f0a1fa6018842b0196046e3f78803098227bc09791ed023642d21cbcf8500620f2486f89530347209c3f987e72ac203020aac0d902aa0f240d183972032467432b92430fd20fec91e82bf0b024e748ac80ad10de420407994cd248a09de11f827690df02b401e93150fde1fac417931304f604dc88f869524891fa68ce9019246a1976214803d05ae032c2cb85cf0fd648f49898ce50956456232bc3c901350e5e0d18155072e490c2f0c5eb098708ac9c643978346055406c83c9203244341cb923507f648f42f0828d11da175415f85812a9a118405492451f3a42021cbc5e1051a23b42ea954d198e02b4054924522b2420411293308347055480c803d01b20f2415f858121be17740d1919d05ae48d41fd923d0f8a209c41487f3117a4c54ab19081248a03cca6642d7807a095621494570195068e80c80d902aa068c9218d1321be17741e482bf0b025534214923507f20e548ac8397248a130c32a8eb9033a207c979931317b6085c88f825503d64c8cacf922105ae184a261d2450bba406401e9081098609aa1cbcf9d2ae2420488f92b1103e06721cac22710dd068e86f85dd007a0f24a2185e082ab406406c83c9034646747c2809b24860e5c01e865d02aa48f42e783950fde4c540609081000a02b403e91590fd208a499888bd2ac649121cac8df0fca558c03e9591248a015c8409369223d055680c80d9034646741e48f85072e197423b809b248600f415f8eb91d6e3aec9ce815522b215e405680c10fde1fac97b93130956165c32b865907260e542ae850928f6230c46288b70c6205cc0c1811109961b843c88551214119761e4809b248600f41c39235080210a406587ef0fd64bdc98983930b2e12ac9ce9158895702b4a968217223e08f430581e72646420204dc03d01350e5e80c803d21be06745d48827000a55e20d1cf85203200f406c82bf0b023ae40d18d49045617ac9f383971ab21a4c2bc865d0cbe04044278791095605f40bf8299052659e485a96f523da474c88f815317421ffc5e443978456344c1c383c9246a10041cb81f90bb23564ad48707248d352680c803d01b20f24921809b8862026c2f041a39f0a406401e80d90792437c2ee81a32486344c0608be78fde4bb4aa54397885255320d1d0df086226e206cd01901b2068c91686a9215601249d390df2c6248f401d87c5104e1fcc98a8397210248d407993ca820b02a413d805b0209265e079809e92672f9c134450ba2b202b409b4485a1be177401e928e8347068c80c80d9090a467415f85810a164e748ac8933246a03f42574933815a00f41cb8de10fd648f49898109026e4912285d019007a0afc2c090df033a209c3f9931521020e5ca949234872f449406541a3834648d480c924308621754242919d007a036415f8581095e03cc06590810fde1fd497687d70a1649141cb8109247a1afca9c911f0d2b0794ab741098c0a04221cbd28f21bd068e80c924308621754242919d007a03643608e23019649143f792f70bc20f4c91e860503450ace12180da8347346411b810983fe4eea06cd0191f0a00c480282b3246a036491686a901ee4204ac0869481b34064242919d1f0a0acc06c9243246a401401882bf0b02129c2288109273a456405680c10fd64c4c3fb8137248a119c8408055047a036a084d0191f0a00c486f85dd251e209c3f9931501ee420206cc37b246a00c415f85810baa10c406587ef0fd61fd497b87e526261fdc3eb83970a1651ec92288c301d6129c228846721020154054899701b2036c8ac8243048e447c910893323a6068c53187c30212) (ReplayFast.packedGroup 6 0x36420f819f247a1184473931303e6086c7c28485223e09b48ac89ad015a4062136c1f704d9121602381f71d721f54031915904d6420407893231d9e027cacb81450a5a184a10dc1f3248a036420f846111da1fcc47392f301ce121488f92df2abe480c10d9080890b039c06c841f0faa456480c80ad006203220f9c1f3248911fe80c828980764bd20f9c0d9083e118447492ed21be1f1480c419fa486491407380d9083e067c2f281f9203207cc7c28acb22b202b4aca911f051226b20f9c0e72032491406c841f006207cc0fc826d844a2aaa0cfd243248a039c06c841f21be406401d819f03e7456405680c90fd64c4c13595a121022154901419fa1be03640739243033e3e1480c803b083e07cc84080a9132203220f9c0f114b5067e86f85d7248a40640f9819f223d07ce073954b103e4bccab9955f04b642040129220833f437c073885509de4202073d19d04da48d4242923d0d8611fc0f980e7033e036420f90190922456445b80ad0a2e031a248c5eb008e08a499881c3210207946c3448588fe07cc136923501ce067c8ce81ff269640641e483f50cba48b223fd0df090a48f406c841f08fd121686f919d01b2067c0f98485223e107c2489159203200ec06587ef0fd64bb4989928f0b2e54b2248c1f3033e467406c841f203200ec06587ef25da20bcaab9081090a165488f44858c0a27820f9d19d248a036420f81f322b240640568289026d07ce136924503e6121407385eb033e011c0d29235233a1aec69380d91d7208a452681c30aea169c0fd8d2f23da2cdc3c39072890b039c0cf919d01b2107c67291590caa406425580ad0513191c41e41f381b2107c86f849121be09b491a919d248a1aec0f99081051233ac88f41f384da48d48ce92450d76036420f81f3223e091480c803b0a2e032a0f9c1f3033d117eadb955e84db039c136819f01b2406421f922d007a467420f845f248a142c91e848522b202b406487ef105e1a5488f827b210203cc9c94485833e09b422f92450a1648f407385eb008e036480c843f245a00f48ce82291666070c84081e5262a123c88f445f81ce09b42f5819f008e036480c843f245a00f48ce841f019e45643308ce5045248f40e186b903ca447c122821f014e54ea067c0ad019d09b607380d9203210fc916803d033e107c24288270fe64c540649081015a37948ac41f383e63472073c19f233a036420f924304da166491e86bf0b9618a491a90190c9e491434a911f0bf654e422f908122b2017c0778a1101cd193e2e584611c4623b400186478fe6031a314d2430b3248f42e5919d0d7e09b40cf80d9083e18a49228695223e17ec22f9159166654e48404629a48603640cf826d0b324064323919d247a1afc20f846111da1f5c3f9884b1266011c06c841f03ca18a484080a9018d191e0cf86572209166613681a5033e03642f295b303fe08cc2cc86050a16199c22483812a4a33ec2e386f9071e148498f82970eb11666136819f03fe179402380d91d7249142cc84492a4a0fd4322864b0e561b441c74599a486467435a819f04da07fc2f2804707f6166488f85ff0c5254dc840462980be265a2ccc3fb26ed142e1fd810884db036420f90df04da124691e847fa03200ec67b87c488bf194c11c949917b909b6921919d04da48d436090df0bae067c06c841f203208dc224803b2a4a032c711856f0fea491422587d7082e19ec32992e522b109b6921919d21be036420f9019046e00ec136911f051248f435f87c525de209c32786530fe649148ac80c9014e4b92136c03b233a175c0cf80d9083e269c40f882710524c4c3f987d7159209b2144d41d033d09b698a8ccd217e45620e3c0310152295c5ce419f838e25fc7c2919d01b2107c0cf9235203200c406587ef0fd61fcc46f87e526262124144845f247a0f6c361862f04da2e6c3f4808105de015c84091ed223e078caa8445f81b225fc0e3919d1f0a067c80c8031083e032c3f7882f0fd64c4c144845f22b212ac2ce847f223e015c11c81ca88ff181432d88a103ce4d2c95786ae88bf071c06c897f233a3e140cf90190062107c91a80cb0fd64c4c14487f704524cc4526908102062e843ba80550152447c0a3824315a21fa423f80da851340648ce92450a16491491a82290cf24204081885908a62b320cfc0d9083e10fc9169019006e032c3f787eb0fe620bc97b87e526262124517923d0512447c02b8469248a067c8ac84ab047216740e54289a03210fc91681a5083e182c0f3934905120f24249839301a2165c2ec84ab248e45643309344838f25fc7c2919d01b2107c92190190062032c3f787eb0fea1fcc42888df105e1f9498987d71092117c8ac81c7246a112436085f12a6a1664248923d0b96559a248d0190062036420f80cb0fea1f5c3f587ef11be20bc3f287f310924c4c22f9159038e48d436095350922199c30281e716ea088a2ccd235248646749228cc708d211842cc85d3223e48f4923860b03ce0a6414e82930c8a47b485a91d30792235403f445f8ca612ac91e86bf08bd071e20f8647248a067c91e86bf0b9654d4134826d0c52071c248d11f16ce555c84041c7aaae4204531824705de488424891ec833f1fdc01886051cde420402a80a91742447c12181c7033e01e413280d7027205d4174833f12412e8630285e527ba)) (q (ReplayFast.packedGroup 6 0x178c1f249e1a062402c39c903a912b1b8444a493385da24ca455c4bf11551c860189314856f079415b44ab8e4212aa352c5650d491d4e3928752816b02d4238484194664fc222ec0d513c1024e296809284bf097c420845c959753ac65083b895934a5c1be461b86221c24a3a442d8656138409d842d0c352a861a28d048c37157c30d4a638df64d1a52dc17909165252447c57716f1186e30d94e08b0712cc2b1888e8adf15bcb8043e387c6054c9ba858294233ff450891ca86b30cec1ac4a59a36610a47fe412799d25d8a049c2fb028a049c049817094af205417392cd131206ca526cec71da610c47194a199f323bbc2188fac942310c48d94a038e4e051418382e093c3343c9d994508c4b4b14b208624934f58a4aae8288932f127ca1449919d062c224bfc84904c925b64838879263524ce38e93c690375c9477d861e8a7f04d4131856506821a9429f881a92431ba462c491591324b34a7348ed826a108a435c86b14e923a62808d9491cf00d41ed88d5ab5a2bc2469c22925e1214632d846727c902e607496f5017211b22d6c5ad10a10b2e26d862482ab0b2c0aa411b82362ce2460c03716c922de6ad8e66916b02a447148ab8af205ec2ab488b8f4a2892428d22f1ef60f6491148298ede1b7c94f47d78aee5d723e3c23925bd1db63448e6a8e57079c2f2864f8c9e570a0d1c1a319191ca60f383fb008e5992327c60b2b2601bc327409f808e018c15b8d01013d1a9e60c86a689c7140c27146f98ed6534a368c025243919ee3028e6e8cf3018448a445f88be4f6a331c05717351976290852b11c1195e2a393d28a931524a08464f80da222a323c5772dfd1236308848d03b518ae2f293268c5303a49c993ce8bf744648a882512465172e39486de8b5b172c91283db1ef1094e12985ac8b970f4c1ea8f7c84a7094c829824d20b9094e12c825321fd16b683b9117049e45322d4c4b911a5169e3b694850cc5166633393e48b2b199c96185a90445145e35488c111c112ae37c8e1e817702f405d449194061d72242c5e5263909b62f8826c88ff281c111446189aa4fc222fc45f20ba08e4829445f847a345a1d6c3d92b210ade02395ca8513242c17041f1815207c2065c04f0899031e3f68003818e000c065427989f615343d4426d809e13541d54227816e22d2051c09f014614bc6f94203905e039a0eeca911576016455f41c79d6a3aac2628e4a835b4c4c5ed41a39a5a08fc11e907e81cf0914aad40d98bea17fc88d40c987920ea2061c3d9034500460738011019206b411585eb0cb61a440e3923d0bc23e1406c841f2032344c0188203223e015c0ee843f246a0f6c0618ee700f9077606c841f01ce004406481ad045617842f5865b0d22071c0ee923c838f181445541ada1be032400880e701b2107c4b68f85035a456480c803b05121fbc976928f033a1744916923d040a0fd49a541ad81920e5407340c9835a036407380112486032491e85cb083e071c7c2957103ee011c88f85fb044e48d422486bd0be22b2c8ac86531a7219ec84088e901e2017c46f809f079218aa113d571223e07dc07f8227210209b4796915884db089413c422781fe4e4a0e3d243019248f480c85cb0062071c88f8227246a1af47274227819248f40e3911f0bf603640738011203200c40d6841f044e420405480c30fde20bc9709159044a542a113c0e71b3e00420e3c0d901ce004492180c9247a406401881ad0b96107c0f0955110e21f54840915901624c543298a59038e1fd491683c907b61f5c47092350cf638843138101157d06b60d690de840701cc30881e103b64bc4029922d177e28bc01b95328193036407380110192447c80c8605035a437c2f281f9117608848ac82031f0a142c1fa84488407036420f80570062080c3f792f4844308943338c7c84070f243f28b9a835b036480c9243083e00ec67b8aa0833f080c0d640c98022181407380d91d7207b443881db003601bc036888b0b5a179435784132a924a9c24b823504f1004607380d9083e49140cf80c90bc23e14008911f2032344c01881f12102551c90195b72ae507c6018845e8023004491e80e7033e03242f0822b01b2107c0f092f103bb40649168bbf1a2632f2008c0e7033e03242f08f850bd608ac92280d9083e07e480c81c325e2344c018804b245a42d411091590022447c901805703ba20b4ab941dd83420dec44287c70fba041cb419246802303240cf80e7045617ac0fc81c3009642d400885e11f0a40640188d1301b2107c42a83ad2722077484082fd079201548f680c302a607c43f742218192067c073822b0bd607e40e18013044107ce02a80da8193437c06c841f019248f42e881f322b2406410dc289298255020f9d0df019207cc0cf90df247a036420f82212032029c01d8a188193437c0cf924501ce036420f80c922b2195410d92032032344c15b82888437039c92280d9083e2154840826b107a1fcc23f40c981ce067c86f924501b2107caa3908104360e9c88f805b04ba4064689803b01921fbc3f587f7044e48b421f923508a6036a113d2ed2ded086e0cf90df03e6039caa39081248a3e1401a9019262a1fbc4178aab2abe449a0f9c19f248a039c06c841f044e40648ac8d130caa0a243f787eb25da4c4c10b826b2406420442a87c52479067e922924301ce) (q (ReplayFast.packedGroup 6 0x348230dcc110c36353c0044651a79a135a30dc37d00b234949e684d706764c5c0c78b80898f098426384ca8b0729a46774571ada6310a2b7c5712dd514d65cf91cd250a1b0c93f44df89be46d48df86b32381137e26f86bd0d6e471a26fcb33236d132eafd86bb0d824a02263c6b90d8649ea256c1010f45115e61e80591b4110d620a844a87c72b3420143778a2a53ba00ac0150056043414443739d7a08da1a5c74f1869020e0ca8082862b034424d8d2686170e049b080d086031dc4b8a426f893627fa0a8d007162626fc59c41278c6a5aa208ac7251c2503a62c68bf08107020c9e68083273e04540748a96822b06640418de701d20644a3186e114ea2a9c5518aa5153a1c74176897681d304540748582822b04540748650822b03a40c880831bce0664b3190fc81d3064402c80831bce0c2a00fc01f0b1a3992041c199022a2aa408a8aa304de14542af8151022a03a4041834b0f7614d409383770d3609842c388c911f22a947268a9c84df045418a4151822a054455341278aee03a4041834b0f7614d4786952119d215541f14115822a054459d80e906961eeca908aba822b05440938b43022a04d44b1896101d20c045bf8b41127e2c6452d837c824f157c074808306960dcc3dd85351e1a0ddc34d85470aaa0644130826f024e0f8c53b94df1186232407588f9086a39349b14435acf62b7a1f1c4db09aa1eec0419365052a5174133852b1a164d2c40943738abe0dcca6f88c301d60544b3d8ae886e705440c88a8c82a3054459e815100b22aa20a8c151061203a40a8834f0a26157c02c963f118a4b3421a83e32c321b841b98a9c87c70d3c0a880590abe144cb1f88c5259a4c1454e837d0cee1d9448e415181d2054425c834b0e5e15dc041810f025e281cb0a856f0f5a1ec4b8a8375144a08b41199627036e1a1467488010702137a0a8c1510e66020c1f18c6b0eca27345ff43e382a20644399888d15120df43b283b3102a59ec57243b38dd2158c2bb8631259a115a0a8c059032203a4397834b095a131c289963f118e4db4449855f0aee1ccc0748083127a2a6c53a8aa5113a122c9ff83e302a22a440ab826f076606dc097807321ae248a263c765098e0df2256c1910959131e289963f118a4b34318855f0aee1ba422bc4571b0112b602c8a750eca12b49d5837c895b144cb1f88c5259a18c42af85770dd2132c22bc4c70ef204441c3866f0e6d03a60cc80e8868705ec4d74315832229d2105c561112a503208ac191151d03a608a80e9167a2a8c5bc819109aa0df43b28563062a0df428784b301062f6cadc880b102a1024318820b15750c563dd8723062a2aea105c26f036e082c73b89af2ee6221c0c0817f24b903a60748afb01d22a5c0c88a7d15b24c5a074c0e9022a135460c420b803a005404e87ce835f58549fd40e9822a13541be87bb035e020c486898115364a5c4638893118a18c4461889f10c20d0c3b285150abe1c8c552848b152209bc0db95210c3639dc13f977301d2082caea8cb31539082e2bb822d297e222c10540e995362a942458a9501d212b454f9095237a115c11e853d065d26063dd8723062a2a42486c79f035f064426a899514e904560d78b3b035e2d0c0d7890d15f21454b1f88c301d60452486c191151a06be4868af5121a2a8c0c881af121a2604041812f068a4fb451a88169303020c87e812f26ca05ec4d781b716d924364868059152d24360d7890d00b22aa428985732c7e231c45f936d120e42bc1dc851f0c3201cca5692c6835f06bc59d81af13022bd24e6c1b72ce219bc5d2934e930306bc59e81af13020df455186e9242926065bc81af835e2d0c0d78aa7035e2be40c881af0f3e2a320d7c059155201640d7890d832224320d7c1af152d1cfe33b873f29f9240e4818222901715fc88a95b88e371af48cb46e58c6a1b92371c7250a561b8a38cd183063e450233ac55d0ab6316221acd6518b90c3616a8b2081075a44041430b951a2c8c59f8aa717ba2ba2184c98115450bde02c8b3c81070c3417b819501062be40cc8083154e020c5a1830b01062a343cf8b3a810706541848aaf03320c2421a86750106016418482e7154a04bc38c88c72dae2aa238cc573117e23cc94e96dd17f119d61858a7506160164544465183322cea041c1950105160e0cc8af48107020c184843583322aea041c30b0106065421a8581111a161c46180eb0af72be408ad3ed154d020e185830905ce06542c0888d18662bdc54b8afb02f21d94b1f88c5118e22fc1be92cd0abe15ec3748b61291e202c4f980830cea160c3bc92b50e321c6c08a8651139a354a619c71d18320164b1f88c7117e523c5fe4c19955226560bc834513292f762ae848911a12f6e5ed8c33068e34da5edc3452d492f26a8e91da86872a5c1a18a94977f468c18d917e974310fc11b44cb8a1e132a5bcc19115112dd663a8def05aa3832294c52917fd06be0d7837c921b016453a46f3953a19dc5524075891201d4891898287c7122c31393ff0a260f8a276c01d0de50ebeb9385868417104c27684750f9e5b341d78073275e082a440c2a7121a08ba376c047008a0a9a33ac6ed0ce9148e2918881170a54225b2c709054d2cde92b831d22d91d160d593a487d71d141f54b338d6246e2566c0fd07f90a961528e47054528ce17382a687cb) (ReplayFast.packedGroup 6 0x3a434d8273032a144c0c8801f14e2294ca7e848904c6233c464887f11f21b349da89e70c322924afe899d05de08fe19c836081d32fc469380f701d106560c88273004e007c09d80d1070216fc2d88a5f14e62944284868f0f8229b49eb94fd0cee098c464926f11f20e247268a470d36126c0744191ac1a19bc20f80d1070200641c293610aee0654a038477032208fc2e180270b62007c38a85b90c8204ec3e0928704e60c2c2898585118a4b3418a8a3914e25c0c52e43158c4e25320c8c4770b6216e401386410276007c3e0827306160e042df8175047e144c0c8837924d640c401e85852c36232447c88e50d36033c5f88b9122e10c2e00f855b0abe2982139c9570616087a0c8c01f0c4e0de20bac01f004e0edc53641478b2249aa00fc01f0322051c1858941043e00241858675004e05d44e389b3138626dc1318489062a229c1394315804e271c4e7926d0d360c544da41758616009c02c8a6d14a21224468818f1331051e3b584bb070a15e42ab8173003e00240a38175043d051e0688385070624f44a081470666163423b8475065e1a6c46188c901d623e494a8943004e12ec1c1967b12be256c49c93b50ce22532197c027171e51ec52f4323ae7e0022139c059134508fe013895e84670cd43d5872f1621087e01383df14cd007e0c885810326065c00f8233028e087a119c027130a266416a8966843f009c4c8895f19fa24f200fc0d10b860e0c2d88e75003e4b120c8c19904e64e7c3db8083004e03441c083850b7e0e0c2d894470d264d84199858d092611d40c887a70a625052015c56b0fa5009e0158027172a009c07a802a830f15e465b40278b6200ac18585bf004e4f3434740278b7e009c0c382230465061e2df8027043e08d20b0cf5307b246ba015c02b02c224e20bac68d2c1900ae0b080d1070a00ac1c1802102ea149c2b6895b0e461ee47648b7d0266052c23b81470b1a11d434d823f196e3e4c3b5866f066a0b1c48b935102e6186436488f701d6061c49e423f82ea03443dc8527285a256c09d894b127a258c661895083870f4c7c5419581a20e041c28577295105d609d819b02c30644af085c300560584443817482c30ccc0c981c3047e0e0413a80d1070a0e0c013802108ee58440b08bc30c3203940a384750d36256c36688fd26b2065211fc12306260e0413a95e100564d940b989af036e277c4ec89a313a2277419d94d6838716fc2d881c30aee1a44aff41c38b7e16c434b823f03860cca11fc5bf004e087c05941c38b6200640e1884d095d08d61198008825304a4068419586fa51ec4ab41758626048c38382a2828f2e8c09dc083001102ce11a80098012135c0ba8147016629e4549805927462b52059c18f0012135c0ba80b3028e01649e68b86816705d40c78b46801302cc004818f15250026004861b0166051c1f384d5031e2b52059c175028e2d1c39f87ad001305d411f8a79028e4a5c46292cd11862184075855f06460aa40ca8b47001205e44ed92cb06761d94198933d2c2e282c196832b02761dfc059823d2b4223ac64b432382ea08fca328146847f051c94b88c5259a063c0c88a930012016456a87bb0c3a2b120bbc573047d05d60ba817700120c8c0bb944b00110c8e0a38515273e135cb1f88c301d659ec0ca8ac2847f1dac3d983cc82ef08fc26b81470a2a0cc40bb93170abe43e46bd423f847e0bbc0a38323026a4b2c07588c3252e186c19789f50f9d0cbe9e6812f0b363452191d3cd182d08fe5558177028e08fc87c836110fa4d6494b861b028e14542c3855d15261e7c607423f82ea051c09a84332ba2507c9b592cb10ca044407588c3252e186c645826102f21dac2bc810f05f22e24b53871118f623ec52a84d905465aec503868107020e8c13f85c70b06200419781d30f4208fc19144b5919658fa1a7c66f0c8d05de19d8339180d05d60ba81470b020d3c6b44175869e05d46048009028e016419d8cff262e19420bac147069e00240ba9297119e21fc0bb8c150f7e301a0bbc1470c3a00220bac1750c3614e42b9834f0012051c28a8c0f0aba161c46388bf26da2f34088817709ae322c60b90af120e147c9ea4177828e0d3c5eb800882eb186c1a7800905d204e40a38515067e01641c8936b02b600cc25a84d72c7e4c3c461817702ea03ac08c97290ffe015426a8a01140a1f0a3e7c4d51a5d12d60a3834f00120ba419f936b0222016429c8c8b1a3634bc25a8cee8a7315cc1a78009028e145429c8bcd022224140c181730f9e016494d833f01d64c3c46184d7191634544fa8d2e8f9f24142b9834f00120ba40a38c0d17ae135c6458c1727fe305229cc14710124db407588c70b0e14e494d879f828e269460a839f13ea30321a7c1950f9e202c562814d069e51040ca814715aa1e7c26b870528c5202e0ca814d069e51043e78d8b182d1f3e0a3805915251cfe02c8b86837b06f45b244d38a12156c39f4147828e2dec26941478f9e002440584d3028e0cc405280eb032e21d4676886715a5202e56b84d28f9f0664269c7cf09a62b423e7c18f15a11eee183852f028a048c26a8d890c361eec37087072d32135a3ddc2a72b663b0a269cc1309a62e0c3dd84d7279a5b5469547bb97065a243d1463b862218eca3347ad89aa186a3d1c33111d91cde2af833116d1186e1be861b032e)))) (q (q (ReplayFast.packedGroup 6 0x2b40f4491d8a96150c223491783f21d72440c10d00591d0627e84f9097e220227bc4f309ee01c22e6c3512341007e09c8361200621d443c887d10a622fc9b6935905761d04b1f85cd003d243628a939b0279242e1749386920f1a6c33789ce89bb102c23d834101aa13740c5898d09d61162482c7b30df123ee3dc93fa91d7157454344cb8e8a132a2e1c33b1871008e3a285c2802b008c00a421d843a0342472c6bb2a89041612181048b6306a42d841bd862206f2465c3150aad16463408590813f074c04f48b786a646f21c8c3910f25229eb0f837c912b0c7418f9178912714743808d70911b06dc11b488782762c22440c071005913b695684ed15e521a6095811d0059219e328844890cb0814078827c906f015c41b84688b6318142d8436386c61dec35e86c11fd50d8e492892b117e21fc39e86c306c507b639381ec909b1f8c414c7ed0e41137607588c31032228cb5884dd1a11202e40586bb0d824a22405d27d0d6a49fa404d16b1fca10c48b240a1879202820efc3d3007a173c21481de900343ac1ec8f208b8f0de43d84441a3660f4c8de42c7a2ba21a42e342c185820b1c9948e5909b107a601e81e880ef110403b47ff8dae0f1a3e7c0f703351f0e5828489160d1efe567819a84e709cc62c47bd8a2a25f23ddc63300311ede77386628cfb4c2433e45c7a342442c126913c89bf1b3c891858a899713c425e85c6898f137c26386bf099516a625d85a88f5b185c13a47ab870e1e7e949896e8f032d5c3c08bed2ce62ed41989673176a53ec320878117da1e7c3c18bde8f3f53ec320878117da0f9c26a8bea8f074a5c46292cd118621842af817906761d944ed832d0efe098410a866f04691e069e68beb15161dbe0cb80590c81002651b80088adf15bc0044019803200221b9c37300111db6a5f80088e872e84004473f91020022152c2a5001116462c880088df31be400441bf837e002239cd3bf0011136626c800889af135c0044703a9a60022364d62700111a76b9680088d2f285400445fd8bfa0022349d72300111a4696880088d1b27ec004468bae9e0022344d2d900110c2e18580088d0b1a1400446838d060022115c22b001106e60dc8008845308a40044225844a00220dbc1b7001108de11b80088d0f1a2c00446818d1200220e0c1c1001108b6116800884e309c400445338a660022328c68d001119160d581a502460c4c14f4641acde31c432286510c820b546f58645001236dc67e8b392e9e506a328d3cd1c11191e84087a120ed19163208e0b0c8a36dcb258c708c8b2ce46db83310eca0bbc70484d51bfe158c66c80092e4631c43379721014919065f2818f1671186e4cd80088c27063c55245c7879a170e25d875a8b7f47ac39c92368b7313cc28084ff1cf506b697981ac8b63199c13a42e387ba0b8a00cc0191cf1148e00c85228b4f00644d3459b8032265a2c8c0191051163600c88b68b0b00642d3458380325402144c019051114e600c8e6689b3006473844d780321db225dc019263d129600c897089330064a7144938032502a22dc01927d5115600c96ac888b00643c044338032263a1efc01929c90f7600c890a879b00649fb43b780321e0a1d1c019287d0e4600c876e870b00649a2438380321c0a098c01902610e0600c935e86f300649ab433380322002197c019260d0c5600c92b88617006494f42758032171a016c019005909ce63582d51c0109be1e48644845f11546c98da7090236da10fc61305c107b6297875a832b184436e419187b224220bac1ed0c9d046e08d874302ea120c58f41758e862c6a0a3c30504f904a64f5800881a308bc004409da1e243d43c490f6810716aca7a4027803206a4a4440218a2a04d419f82e90722056a00fc13905da2b2a00cc083028e04ec094802701a216fc2dc85b10d1e00640108641003e28a451e8a2b1472121c313867724e60274941401f803200840a38129003e0e0413a857308b6087c02c8967136a1a1c4e1409d893a1f02010c01f004e09bc0684019803e0e0413a801f08b6051c09d801f004e1f04b09801f004e0e0400c85b90b62008428f809d02a21904257927924ca3e8c1ec894c828f007c1c080d126c204ec497845b033504a6013808314e6007c1c0961308b6141c533855f12f61b8409d8a3b01d358fc46292cd2679020e1ee801f810603a42d8801f0b7e04a4347408381d2009c06880832d8e129424c83328107020c00f802701d211142e185b10e2a03449a68191028e29145238a490cee0de41989240828f03a4222801f004e06441c0817514e6298453886270712121c0a3926082eb020c0138381066205d433b937d244e0e2452f41758b86009c2d8801f0e2a0e0452e81751c7106462d880e901a24d3404185c3004e007c38a8a53032a29445278a3f0c4e0cc491d4083803e020c09d8a3c810704ec04180270d3a28ea041c273032203a42e180270b62007c38a85bf14561a3c04187bd13f24a2a139c12901d106462d8801f083e16fc34780e90b86009c38a80d1070204ec51c81910cee12948e8934d17465b2c10291c88323009c51d8a3114525c3451c40e9803e04ec0748a3d004e28ec51886e9032228ac2e185b10e2a16fc34787c1267e28e2074c0e912810656013892114a103a60748273032a0f9c4e185132c7e233c43f920081d3) (q (ReplayFast.packedGroup 6 0x149c39187b90eba10cc51288fa87a306cc1e8829d2c290f461e885270e461ee43ae88fb1f421b72203c5470f9223ea1e8c29903650d9e3dc85270366150c13c83d1022a0a643dc82790a4e06cc2a183d1022a196c1b387071c690d9e116821d853611fa0d9c19703660c4410e42c18cce196c068421d88b6101c525821d11f64d2c3158236843b116c2038a4b0f721dcc32a87b90a4e1dcc2a6845b080e06cc5258b270a860d9c10e83671c6a0b041a6421d843a0d342f28a0c8cab34d49a5862b0439116e0d9819f1495101e0d98a4b0a861ee431c863f08b6101c52586390c66150c3dc85390caa149c59392a91c6a08d232ad2c3254e02dc46e45438f72149c0d281a90a864aa432a8e35016519563838b268b4f0c4413e435986620d622a1c19703321e344a3896109aa065c0c9833d06fa24ec0528a572c9513a637086e9114d12fe0979364867b29ec19e8a8f126a29d409d8a7f068212342c084bf151a21ac3c096d902f21d9419892010846587443b84e1019a249c1d98d990d5a39b41be889309b112fe246813b14fe1ee45be85270e4629d453d8341067a2a3c3c096d902f21d9419884232dda46749108eb90d4a04cc54280251506588c6cc448d8276066a1b6c4d515910cf63c0813b03361dac2bc89350b022c9c3da8a750f261c0c341868115060e0416a8a8d0dee29ec2528a8502f22072190c54f0cf20c5215ac2ef0a260cf400f40f383c209f205fc54f0a9602fc3a0403f807e1234079403f81e6013c25c93f1034a13ec27e84f1036e04ec15a88d3007e0c841fa85a7053a0a443ad836d107e0b84472436d8a9e12fc031802d069205941404321836e03cc15a88d3007e12e49f881a5097a136421f836d0a9e13e42788405051e182c9b2829106410fee1678870856b03cc09d82b50eea12e49f885f10a9613ec2a184f109d2112c24f85a7053a1d6c3e0865507f600422d3c5a701e50db6079813b09724fc42a584f90a8613c4420836c8cab12f425c87151ca90fee3bb8ed2856b0ad407984b9053a0fea2d3c4b907f50ad607982b5091b12e49f8854f052e4d9215ac0f3056a12e414883fba7e2153c9b242b587f608a401f883f07f60ad4130848d0b4e04ec0db84fb09e21d6c55c81230545169e114803f097203cc9f881a5097a1364a92828f0c160c82246c4b901e64fc41fd8229034a12f426c843f0a9a14cc09d82b5009e153c25f84f909f613f427882e103aa182c0168405069203bc9608b0a87f7123425c80f327e21534299813b097203cc9f8854b09f6150c27884e908961d6c24f83fa891b12e407993f10a9a14cc09d82b50a9613ec2a184f109d25004225875b093e1f04008835716150ad607982b50b4e3a0473e8e8b045212322d3c4b909f213c442082251d623a5c246c31f007d0fee3e08ea8856b06dc09d85430cde03cc25c93f10a960ad41b6d40104f90ad609d854d0a861e5425c80f327e2152c27d84f11d1e13a4225875b093e1f02079c91d06d20a740db886f01e60ad41b68e851d1a332c2188e2686db0fec07982b5036e04ec1b4829d123a0db44978ca886db0fec1e48369052e0a7407982b506da0d5c755809b12490fee1e48369052e06dc07982b506da04ec1e48cb506ae3aac04d8e2c86db3a8404d8e2a81e70da4148829d052e15342a18795045200fc41f854d06d20a4414e85430f2a069425e830b036e0a5c07984fb09fa0b8409d836d0c6623921b6c13b09f613c43ad88e481e715341b4829d0a861e5411481a5097a0c2c02584f909e2182c07942b590de0ad401f82291d160da414b8ea31d620d5c14e8ed109f613f4148836d05c206dc09d84b9091a3b34ae7886f056a00fc1148e8b06d20a5c7518eb106ae0a441b684fb09fa0b840db813b053a13c43ad8d1d1c8a092c64742b586d20a5c148886f07f60ad441f43fb927e3a0215ac3690522085427d84fd052e0db417081b7053a012c1e481a509f213c415a8eb101e6085427d84fd05c2153c2a584bf051e182c99180bf0b4e24e215ac4fb0276069425c84f106ae0c7c74d8e97056a1d6cae742b589f613f4170828f0c163a64991865505690db61b683fb007d0db643781b702760da4148829704523ac47458ea31d2e0d5c49e836d1cc524f627c84f12b86565c20143fb834a0da40258297053a0a440db886f07f6085427c84f12b8603ca15ac2b51c7524e67558e2d1c3a3acc71f803d015a04dcadd959081e7100c1fe80f312790fee09d84fb09e20fec3ad883f11cb048c55c483f9d3a0c7c74843fb842a08d409d828f06420fec4728e2b1cfe3a847538e911cba3a94056837b0bb21b5432a88d9107e04da472c8e5127224fe18f8e7c927324e418f8e5a92730d5c11c8c8e91cb3a047168eb311ca3ab2190c939064238b472f8e1d13563aca49cce2b1cba38644d58ea486430c7c73e8e151cb63a641ab832090df0da414883c9044a08ac01f886f1d620c7c74b486f92723aac4378e2c927324e418f8e94927b06dc0319310927321bc18f8e28925f24942188ec50eee3aaa492ce2d0eee38c2079c54f0a9612fc04380f3124702fc016486f815a21ba48ec91d093e12840d2854f0a9612f427c84fb09fa150c278813b089a194426c9365036e048c14b829d05222494201875b056e248a492c4fb09fa182c319892385c21f0455c8ea89243) (ReplayFast.packedGroup 6 0x5b42e485e3244e03fc7bf824307aa10a439d8b9c81ff034483e90150152042407f83a72462447412c80c5247d0966068907d02120e9c88e805b01fe48c40b685e3244e405403790dd0076020c22884a704b221b490e44a7885202a406d95b50ff105b6084827102121654068907d1d6204240ba911d202a02a40b6923f018a090a0b6c06f21ba4054068907d264e0f249218b9d1afe1f8c92088211b51049602d825d024901be03784a702da4472253d23f0bfe3dfc80a810901a241f43ea915505bf09ac3d4883c80df01bc859810902da44740f08611052e0a4443682de82db17fc7bf90150212034483e82250f624552062c05b04ba05b2037c10901f6042434a81e10faa129c91b9155202a00e4068907d01523dfc08092310d4e0f6c91f8b9d2ada1f8c036806f0fda2214062935b083e20fc9134695a23a405401c80d120fa02a4084822522aa4ac447745ff81f604222cac0fb1efd0bc60d082f0894f1794758864e85e303143f787eb0f964c4c1784243820248c2084c24301a241f48cc8109247e16547bf84a7202a02a401880c126421562253c4a702121d740f382368b2b129c0f28236894f034483e9199021248fc12584a70eba326a253c4a70487090c88e44a79d621cac11b424381a241f402d9199021248fcaaf882d10661fb43f387fd04861aec91880fd1efe48c4068907d2332042491f824b202a02a40188b9d254a036c1e484511906129a121c0d120fa042491f85ff2a6e4662084ceb10212447411b872b046e042488e80d120fa48dc34a8f7f00aa4054081823527ba126c24b86a9244e0f644268b9a8213042480a80fd1efe00c4068907d046e090c4269591079206dc3154109848618140688103046e08d42ca810890db1e84921486b84d24662121d23710d63dfc8cc80d120fa09ec9798843048603f491886c304d121ae8cc80d120fa09ec41987e7105a1fb41219015046e00c40548b9d03220f249138c830d5120ae14e924081a303dc068451780ae091441540d1a48648c480a80d101de112407a8235046e466428b86bb2aae48fa28bd231244e10a47bf83d51d62371c200872b00061edc88e40d181de3dfc80a803101ea08d411b919901a2013c28b83c910d648fc41b911d00d2009c2f8804f13760474197486b81ea555c11a451781ea08d411b901501de3dfc91891990a2e21ac91f92c30f424f74302921d223a48dc12083db121121ae07a8235046e1aa420f8517202a03bc7bf9231233221acaa7911c90d71aec0188202908318143e092a30f32089a41fc6a927e21e4c9804203848a54ec13480050406211a40ec3c907b20ea4913470999120df227dc4fb0e11202e5e480108f93394c7558e3f1d66348c72f459f8b3e075a3dcc1430cf205c21b5c5dd2b7d072e02b823906d6072a3d8d2b10fd61c8231ac0ad0c6911ee221974a882311ec20894a08d4f1a9c13547ad8f5a4a1494186b523891eb65d591cb0d621afc8e645c1a32a38448cd45b38b66170434780d08f531fcc390479389ea50923b9d26f0d7e49aa0e1c1c30ee63e223c6c1c3039e1dce92483d924a1070e0e18f8707b6492a0e1c3d50385037e8d183d3233d037606e800501bd1cd649887348e1b1bf438682748e371dcc360871a8ee748bc35f91948ebb466491b86b9247d1d5611192a72985180e3018b4a8e832d8c65a8c8f166a2fda385c46b085236148fe470989f212f43d643d1831e0f42381cf630f423d7a0f6c30703d91bde37b86bd0d6e43ea37bd0f10d6243ca372c031019d1b8e87e8bcf00b22d3a355c0a903d11a961c087b08d4300cc01b8fc28d0700c403c46558e5e0b822eac03d0baa10c49854635806203022f7d2c10bde18d40c78b988c6b17bc96081971ac230b402c8d67067656e407588c309aa4a5c6ae45ef84c631e413192c1032e19040c7878100b2383c26a8d311c09169e8c3918b07b23d1a2c9c74b0f81163640591cb239a1acc8de42e587ba0b922a3c7030ca2195a2a1c3c505a1149e19a8ac7162112a61168365046d12960028ba88927176c2ee926888f301bc036942103ad116e8ad8f3907b2457a068c1a50352034222bc65b0701101e2bc96970cb60e0a1e8cb0903262c1402c8a98876f06dc107436797120c2a160c7b52d2d09e617e8d06844f15e43ca421d88ae36720d9c3810f51051e29592bf09fe21b414d8754817706643dc85270176065c0d98543028e1c2410e83850b4e1ee429380bb032e1b9413e421d8e4616d429c827d0dba4b0c10e80b2828f1ee45be85270176065c391942d04f21ebc0128227028e0d3213cc1b30a861aac3568384843b07d448b40bb8ada02ec10e8236844f23ec2a881970a861ee439185270d421d7424985390c12339a10ec7b90a4e06cc391821d05321d7210ec1b30bde1ee42a1874d043a149c2c980bb032e1c2c37d827904ea3e84302860929661b8c2a888e10582089c23a844d09510b0605d823484f316d429c85b1046908760d985430f7209e410e8479058206dc01f862a843b06cc3dc87230a4e1d7414c8237017702ec3dc85270e46548c0d98543285a38d437b84a481771ee429381b3080e0d9c1e8822d01760edc330821c8177198471a876b01750ede1e8822d06ce1ee429384070e46065c2a1875d076e116c445858d0c6a2acc5488ab7155a117455e445b8a86))) (q (ReplayFast.packedGroup 6 0x329a0b7c16f194606660cb8aae82df04ec64f8bf506764c5c5b0818f155d001e003800b0d063b9c3e6416da3463d2c1ec919e82d706940d4861a82cf05740c14115a8061dac2bc879127fa14bc08a840682cb04ec1a64163a3f6481c218846a82a3236c4584125a58602ca08dc2b10556444a084c569285a1254209851d280d03fe20b96e081e71c7415a40d980b2373a068c4130a75031e5fb8b63195e08bc3de40b982fa0d2205bc3c50a0a01b430b409f834e074c222409987ea54949d3838f0c95022e4b68a968103031c416406f8e2a3be4af240278ad60b02000c027000221b491f4027804e15b4037921d0582022c040809915d60d04554408181164874040806f15d20d045534099811601bc0138193067a487417792a509d20d8ca3f8aa4811701bc0138199243a2b6c1a38a98810302ec013c13b004e0004037808b01022ac455d8ab5157a23ac46488f9206a1b2a040c06f000248fc013808b2462533483e819b095e0f240a680991efe02043f187ed0e424052045c06f0336009c9218001247e3ac40a8811b07761e843388b112439009e037841f004e027c2bb901500061fbc97687e50f8a43740cd81a5079205340408f7f02ca011c045832e813f000491f9243246e18140138eb10f32223c2a483ed278101fe470826d0d1a1f02013c027233201fc20f806f202a000c3f787eb25da20bc3e290dd01e6089488e9155256241f4012827d243a07dc12692df1efd01fe000923f004e466420f92370c0a22ec86e901500bb00ec4a94027a486000491f806f04c2009c91b8577108208dc1368812804f009c83e8001247e01bc2bb8628804f098420f8001247e405411b82350006199c3f7882f25ee09ec88e861108fe0dbc0bf8f7f145e489c25f88e0800301fc02e806f1d6202dc7bf8047000244740f282b72cca4c8c296809f03ad000602e80b71efe01bc000822503ee45541288aac80034054013923123321aec1228269108e211441787ed01ce000433f40b7a02a009c918805d006202dc88e80b923321aec41b820307920f5420f86a9244d02e602e822501fe455205bc07f004e017434d806f016e46640f093230c2a02e205bc07f00de098406c407fa02a009c918805d0d3601bc83e80a908a6049488e807f1efe015458e9155044a466435d824b04d234a40f9407f834a011c0f28108804f01fc8cc806f02c6009c88e80d9016d009e03f919901a247ac09d806f02c62ac40b380271efe4054018824500ae145c174880682cf01fc8cc813b00de058c81a8ab082c704ec0138f7f00fe466423b805d0d364a940b1875d03ce4474234805710661f9c80a806f1ad21a0a0b1c07f23320174037816303ce44741228ae682c701fc8cc80d1004e3dfc037821101b241f41259199202a00c41349321262903663b4823481a3009c7bf807f2332017434d80d103fa078c3ae911d048a11a4979884310d5034623b92a500de04ec55882e700fe466423b8abb01a20cf428a858b119e21fc1ae82491559034603780271efe01fc8cc8eb1029a058c0b3816f21662a4401980590a2e2afc88e8723060e1d5a013c07f046a009c068911c804f0174023807f23321a6c0378eb103ca018c15b96650e5214b41e483ef246e1d7491385cf2ac622f4425855920fa009c0a08ce081a3405406c882d0fda379483e80a901a10366aaf8de520f902de83e824b155901fe02e822500ba455405b81f503ee07e40f091eb1efe48dc88e80d900ae0944ab98833106a1f9c45e816b02da489c2e783d90c5a01fc2df882b216505b602e804f0be24b2440e807f025e42ca0b5c05d016e07dc7bf81e1223a07e40fa841f202a05ac01281f120f905ae8aa82512ae620c442f91eb00ba48748a382b105260a4492090b30b7e054c17a40d181a2017207fc44f015a4052068c0c1000600f420f953f244d0316135883d0fe602a422980c100022c7205bc16d01fd017611b901500ba437403780b7246e21540cf911d018a20b44108a6e818b47ac02e80c521b902de0688f7f21ba2bc440f92f3016603447bf805d016e447496f825b0da102de05b806f2de9034602e816d10ca48dc86e85d100ba05b403781b1103e09f40f5911d035a37948aa40c58fe21b4202ed07d21ba405411b80b3018a01740688f7f02da01bc3b3911d2abe20a441640d1846e0174037820502d501760689227246e437402e8f7f00aa0f645d4405d846e01bc02e81eb02d705b413e40ff80de09f202ed0dd246e405401d911d00ba557a068d237046e01bc06880ff1efe0fbc100816a82db0dd492140ffa02a22d486e40d1a1ba48dc2e89015007608dc8f580d11efe01540b690b303be01f41e480ff099e49020efd0dd202a00ec16687e282db00ec0a98d030ebd03fe01d80a91b52209c3f99243190612b2068d0dd00de01241f7966b19f24472062c1a920fa4054054869b00de48c422980d11efe03fc91b8d6b03be489c02480c5223a07ac084c4ed156d03fe0688f7f20fa405491880a9074e05b2068d07d2462114c80a80a90d36034491b80ff021105b6062911c82134054918806f244e11245168429255a2c6a07fd2310bc641f475880c502ea4472068c5d10bea1adc1ed82be80df17fc7bf80d120fa405407f92370212040491883db00aa01bc86e803b11a903fe08480d120fa405403790dd0076) (q (ReplayFast.packedGroup 6 0x1f3e09d87ce8f8704ec3e147bf82761efa119c13b046508be09d822e8ae304ec2b842a582760a9242ac13b1321212e09d8da4908f04ec487469f82761a7a421c13b1c91210609d8b10907f04ec509483782764eb241ac13b1fad20ce09d89d6906304ec4e9482d827632ba415c13b128d20a609d89b0903b04ec4ea427d827609f240dc13b1879204e09d8d9c900f04ec57647fd82762c123fcc13b15fd1fc609d8a988fab04ec58547cd82762ac23e0c13b160d1ec609d8daa8f5304ec69e4769827632aa3b3c13b187d1d7609d8b008eaf04ec6d3473f82762ec239dc13b1b5d1ca609d8db28e2b04ec3e046d1827636b2363c13b1b7d1a7609d8dba8d2b04ec6da468b8276368a341c13b196119fe09d8bf68ce304ec6564647827632d2316c13b175918a609d8bb68c4b04ec5dc462182762eca30ac13b16c517fe09d8d468beb04ec69d45bf8276323a2cac13b1a7d162e09d8d408ad704ec6a1456982762b6a2acc13b171514f609d8c468a7704ec621451782763112276c13b185d13a609d8c4089cf04ec60e44cf8276312225ac13b16950c6609d8318895f04ec6de44ad827636e2253c3dd1cf511ae2958900834f069c0eb83dd1ce511a63c9852b257e14047394459897200fc47041b5836a036204ac09501b1114e0db82f9054d10b63d08ce8876f0a64aba438f880203620dfca27152d024e09194030d8e0c5404996b9037d0e0e1c1879083170d0406a84830d46262c0c58189131a13ac29e8458869f104c191d42301b102d63d0879b01690bd60db8212859b191c83f42bf8ed627da155d171063e477a12dc13b1a89086e311821a842308d411682038bd61a3a0cdd1910f42467206cc19b01b2314a0cdc0d9071e08441018ddd06760aac98b819a842303641018ddd071e02ec0c98ddb2da21e02101c0d90406084212cc2f9076d084615580d9279a01646ed4203832e2c520cdc781031e2c5208ac90b0505036608a80d9153504560cd80d9022a084462b819918aa0e3c1018c1f04c60bd2108c0d904060e3c5eb82cc8407045461880d9822a0364577819b071e045406c80591aea4f342038d7681b30e3c06c83cf04060afc10893cd031e080c06c838f1b062f1a108c211279a2c62108c38f1b060362101c20301b20e3c19f820104c60e3c26a861d1a95080e1c780d9067e080413183cf1a99036615580bb03260e3c09f821105d2080c40d80d9032e2c5c16a96d1161a0e9c58c421188d60aaa101c4530555066e0cb82aa822b0e3c08a819b04060f9c1558193032e5b44540420384b22d3408a838f03360bbc28d82110556080c25a419b864611a409d8323022a10b4155814d0a2a066c1c7825b066232e4bb8834f189510b605d8c5486470e3c08a842d032602ec5e283230f4510b608a82a9071e0aac203c33b02f20cc43b28737262e4d740758861085a4b2a191c2631a990456257811506464f3458b435d86761ef2191c11515360c8c08a84ce86470454203835d094d04562578407071e0aac08a8059040612b208ac4af022a3e4c203838f055631546a6834106450456257840705560cd425681150d364ff462a8d4d0d46036434e8dc909121ef427444ad871e0aac02c8c1f031e098c5a682ef06c221f49ac88eb0506312c241869d01b104562578335022a1ecc20382ab18aa3534191c18f178a04d43de851509ce122406c869d1b9104562578407071e0aac256832309da098c60f8d4d022a1ef45c644ed895e511c337840705561b2c47e935905064f34274c18f17890c8e244848301b24f341918dc8895b12bc203838f0556016460f8263095a12242418c4b06460362203c197153602ec58b8407099f2b741c7826319f912be2578197163112be2578c57071e0aac02c8ddf014a03ac46184d5252e3752257cbc70326063c1aecb19022a0d7458b44ad8ed6511c48387fa894f0aac5a68059178e4f345e24115860e1ecc08a446b832e0cf2234c2591699114e0cb8adc880f064c19e42bf857e2f121c7c13b15fa04ec61d813b071e0aac02c8d9709aa364494b88c301d6063c3104301882604bc1808a0707462dda1f7c56328d10e9e2098495032e1ed4a16891309e618921c7c13b032e2bf21bac7b50df10d8e328893686bb0aac02c8a9a869b06dc39f42f581e60b360c78b4c857f063c58b42ab857e376415593cd1bad0aae09d8c511b260aac58942c1a7ea251215fc13b18a2364c15f8dd72da222e45e042bf962604ec6c983310eca314426a818f1ba62f042b180a5102a4b3465d877f0cde1a4a15bc331115e098c63f42b58aa2089a158d235203210a491642ab80b2063c16a8bc11b8a0bbcb258dd90d1632ea134c8b724ad096e12d821118a1096e06c8c530906096c62a84d5189e51ec1988765118a4b34597866f15361a4c5fc425b8422080c628851304b22d3417784b484b3063c54d424382761f040084211832e2a6a101c339183d036658780d9032e372a06ccc4d01b237441f382031b9d03669e680d8840708441018b0e842304ec6e08d8f279a374465c8dcc8407080c4828dd0840704ec0bc8d8f06764c3c0c78bbc840304fc28a82e92b9107de27c85b883e7098ca1c41eb870a099a0f1d12f07b244aa0f0c13b193a0cc464741df97c60294637419f810e21a20ccc13b141105be0cc8ca317ea0164652816f279a) (ReplayFast.packedGroup 6 0x9c16c827d061e06dc4d740cb819603a419e8141028a140c28084fd004e05743df89ae819703a419e802b0af206940a181210306154c0b386510195059e04f82d9004e0c2402c81b71521050e0a18579062a059a0a8c293044d04260db831881d30534013848c81474ce4b2e4027813e0b640158581004e24ec0b582d5129d009e0138456813f4f340154091a17a0362045c651046d00ae048808b152e03a4015809f2da2029416c80eb118604f4051408b811603a401582e92c96027a045c0e90056027c5eb8aa30176022a074c33d01d2054416c40e981d204220a8c123021213541be815102f64d940c94151821213541be852f0e460c4c322809102a2064a0e3c237242608b20c9c5090056027c19887830de605c6198977082a3048c9b28a07135e153c0e687b9005904260c98aa301222bd408482d9013e00ac09f812309aa0c4c1be85630eca0cc49658423154220541308abb042a4b341a6410983262a8c0488af50056321404f40a381762bd2048c09101760244246802b013e1354091837d0212054419880a282a300ac04f809109aa0df494b88c5259a2622084c09f012213541be8563091a048c0a28d89060e00ac5518331067605e405186e10efa09fc501829f03ca2aea051c1451b120c1c297872703da2dbc37695250e72071c1f580a28123024419e81930212255416c802b013e0c245518259028a0cc419d8179021e048c55d8a070a460df42b18f610011042616c8091067a03a60c982590056027c2af851301d102460a6848d01170b6401582ef013e022cb258aa48117042404581508057024416c817103260cf43f887c1013e0bdc015880685ef1cbc3f88179013e1d9404882d902e2064c19e851b026a1f0417b882b0ad20d1c9db881507660df42cd80d9096e1d7424a8567060105c604882d90fe201643fe409181761ff43f88091100e13544ca40918e460bdc17f852f060e0514415812326ca05c42a78679062a02443e642ff8fe202ec04f87fd067a4c5c1a3856885ef1fc417b82ff110e02ec38542ff8ff20b542c0870a85ef1fe43f882f705b20b5416c80590fe10bde04f87f901761ff417b880705fe13541be87650f82134c37084530f990bfe04f87f90aca1fc405d87fd02460cf4468856885ef02ec3fe84d506fa51ec46180eb27da1fc20fac2fd2c51027e17b833d03ea0bfc57d87d5013e2cf426a8aa90c3a0df20fac1f505b10c0e9c3828285ff2b04554809f167a0bfc02c82d885ff0bdc19e8303028a027c59e89610a5e048c20684d506da2e14a0b80d906fa231418a8631036e4d941058b2485ef0534246809f8176027a15fc3bb01b107d60c981f484fb2a4455783cf15750966370848d16ba0df437481f585ee2aa20dfd2e901b105460c982d906fa0cf43f882ef152a0ce40df408b82120b640c9833d05de15b425c893b066205443378677153a39b454f808b152a430419c86a3232248848f1921f04fa07d43cc8a250165054616c8193067a0bbc54a90c106725884b24410985b2064cb68833c813f064c19e82d902121f52045c2d903260cf4013809f0116042655485ef19f9022e04f82d9004e04240c9833d05de0cd4045872f02a20df4b6881bfa1820cc463f970282a30b640c9833d05de5b4454a90c106620adc1ad8a9d10f2166c45f889d2c421cf2045c193067a5b442b68193067a05441be851d0115054617796d1037d04260c9833d154a5b445a040b58a4a036204fc0270faa0cd416c8193067a146c2c087f110aa04d404f92a9093e1e84bb4884705fe205440b863126da22441f7837c813f064c19e87f1026a15a43e0856d01b212dc3ae8495082602d4a1684f3258a5904084402b80560364905932e8057064c19e856d0a4a48549c1857c804f009c2c0837510a9009e01390c1004e0b642c0802b06ea0c32015c58104c60b541ba8ade804f2c9c01385e70cde1b843da833503260cf416c82590d36027c3e087f10ad204d415f875d00560e8c1d380d90dfa1fe4313837d090e05442b042bf82f21f0425b818d01b24aa43fc42598ed620fa04fc193067a0cd41ac8aa5026a2b9c3b587b50ada1e9c04f85250fa64aa46788b2b164211dca49409f804e196c19a8359154a064c19e82d90f6a2c9c15f816511e201cc55e809f04b10d660c9833d05b20bbc28d856d004e19bc59386e10f6a13941b0871710f221ec64088bf11f21a6c39e86cb0c4e11dc97e80d885b3221c4ae857b05b2064c19e8359154e2ba409a92cb103203ac451887524022d0c59387b50ed62e2438787fb07462cb425b96e701b24aa4591435995f22a9c2bd8193067a221c174895d106a05941ac845716851c2623b8487064515ee59f848d16761f0c46180eb0e1215ea3e1c9f5252e1f0a384caa7106a21ac3b58b3b0e12194429986e102461a34bb687ab06f91c260bc888706762cec59188eb0aba231446b86310e122c8c2bc8b3b110e0d841738b890126036410581b7157d024e0918093030521ae59d8b3f110e2d0c55384079b06101a3e1c37d01b223acb618b228e171f0c3fc45a98b520eaa22bc027164e179c3da91d708ae27b216cc0bb167d069e1ab85be82c71c2c0b1413b85b2069a03fc13b00fd031e09d80c68c0704ec301474182761d021e8c13b07a1149e09d8526843b04ec10e45938276164a432c13b1571))))) (q (q (q (ReplayFast.packedGroup 6 0xa74b0a8841107e3e4484280c32351066e1338297035d030e92780c324b5046e0e681b70d0a08a405c81a5038212ec0378011083e4d24305862b09ee046c3ac82972c2a210441f9085216e408492786ab24bd046e0db81cd034a0a6414981231082067a037c1a5021e0f74016806f2692182c304807080df0bf40d2826703d607541db4061803206dc07b822901721a1421d805f032e063c250806900d601840e081cd01b2125c0d285770a62192c04c810f07ba00b407a811b017e431c037411b83aa55ec25e87ff268d03d62a6961505220a5c2dc8e7b00e21b6c398957a81332194084840f1ee901be0e081b7039a069403780990b3e0a2c18c84e305ca4d1c1ee8505107e183c26c40998d0a0a8c0a293470666150c26c406f834a0a64149806f028a1b5c253406b836e07340d28577025e0af44bd95e5065e5db414c870109ee13640ea814480d307040d28577087e11644708235025e5854512883f0b0501862a3868d11c1006603585770032111c22485eb082a152c9b0805f034a065c20f8651045208ac034810309ea140c27f84bb07fe0364b628061002206dc08d809880d300643eb90b900d6017c08181b70096069414b829110d2019c034812305c200ac4f1816e80d715dc00c8447089217ac20a854b0fae012c85c805f034a065c328822b0e2a040c1c08291052e21a403580690dde048c454874f00561e3406c4065a3560f648da4019832e0194a1885770a92060c2258019082e013c02f81a5053a01fc148811d01d22b84a0987bb257d00660328549097e23841e481a50aee060c225841710d20a5c148829d036e063ca18804f0be2116402f841f033603d408181c902ea11a43c981450dbe075400c41c989c613dc09182e50eb2051207ac05301ea03120cdc57700ca112c13080cb8cd608d2032c1b700c903167fe8f59142e000a032c43d009e17c422c805f034a065c2bb88d30ca21a14115810300ca031438a83810a561bbc1978315053a0a5c22184330eb5031621e88d30ca208ac03283c900be040c20f8011018a3ff47ac9141000602b43f787eb0fca4c4c06591cd2aa2198c88840cba28226b418e911123521c64167959e818b069421e804f11a619441158065073e0f2402f8103032e1a140c784590aee107c06283f10196066c0a3860b0c0e1bbc1978869014e07247f48fdf089e40e20e4c03100061fbc3f286632206033c89a4147809e17c422c81a5028e190a0cdc04f0be211640d284850c0a051e25d83850dde1d6414b832e819710f402788d30ca208ac032841f0aee065c02f818f020606941cf80c507e200447778f43000602b43f59313026e0c747d88f910c0a006436e871302c9031604c80c51f523bbc7a186c3000602b43f59313026e3ec4aa88f2f0472326a062c09900220f2402781a501960314aa880690a6a0cbc3c086410222051c3418c0119aa4b741ab93a08197066c7f480cb2061066e3db8002819708e436187d90f8d03167ef912f00061b0c3f786411802237c02c862e8133073c8b6902d24f218d401887ef019e20bc93f87c72aa244b2032c05f0206065c02781a50aee0364a03826d00fe04bc121864b065e01a4a6a8061023644b48b6823903c101868de8f5907b6471202fc1a5032e15dc0c78047018a154c1ef831500be021c032806300c2032c2f585e10452194434280fd02fe272c2d494d5013201fc06f819b237a471411783311981066e08d916d24f20c746608331018d046e1178357066233048b89211063e0a2c8ef40dfa46a447c840919d247a1b0ca9c40cb818a03f42a440c5818a15dc07e8183008e069408e80cb010e025c01690b9082e234c47a40cb8aee060c09780c501fa23841148448818b15dc0c1811101de03f407d8047034a063c0cb841f046a0d242f5819b01b2290408e812f05220a5c434849905960eaca0480610a96105443380df08be03140e487150caa0e041a5816f0cf2032c283811b0b7e20345af41c9a03247b48e99159223e000c0e487ea81bf0a5c148829d01be192c1a5838d108205940cfc23b2352069c8fc40df81b2067c11783310caa05942e185ef01bd067e32a8165108246848f882c7034d066e0d2819e818b08a411590631fda465489c80c52336066c194829122ed0a7e6028b45121a19fa144c60504e909f605480ad20b9096620180d883db03dc00e41dd8af2232a0e8c6a9217a4fc20ddce1d1d560f6475741938ed61e52072cf4901ca465a0b5d15307b2453a0b3c0f50039057611b85e7038d05160b2884110ca47e20a1c67f0c2a20b41bf86468283115400e412382ca20dc1444121832e0072074c7150ed6089a072c3d92325032e8f291e707a647a204fcf2707b24422044cf8124520f6491c402b85220a5c16d8840804f10042d680d8804b48a42149016803b00ac04f82d9004e03a419e801d1912048c1be850d07a20c2402c9297153a23144638089113a18c445f80d920ae158454b86e105f60a9c0db8024811303a419e812301961034012401d81d20cf40918025061e00749b281b706850076012801d01d20cf40918a07005605ac06580270ed615e408780e5005a06ec5c293650c3613c42798553254e0d94160401d803a0096013809f03b90076074833d003a1cbc091808903a2203c4ac84f7004a17f200ec01d01d20cf4091809f07a2) (ReplayFast.packedGroup 6 0x1e0201bc9c118ba4f3463b85171c5e130409086410ed615e40e48781252e0bbc46288cf006e18c443f836104c2300400e81b705f21a4c254820b0b4a13c427c8ea5051e0364b3f83e2806f233c43f88c726da22fc46188531c5e053434d803715ee0ba41b0826127fa31dc49990af0772056460081c50c3201cc084820c806f1a6c2bc89c1006e1ed40e9c4d72d2d00de34d88cf10fe15e4717803706c209843b58c29049630040db82f909521db471e4037938205341778c7718021c1c0e98367006d074e2db85b5079a074c6998ec2829f053c7d141eb89f25b3a0f4c63f01b1076e23c81da83c719441388236824b1b7409241938aea19440c941c9831e00720e1c149065d070638d80008207040c00e41af8e5a14120c2c049030a0ea4855856f025e58520c2c579030a012485e92c90e1e064a0c2c231217a4dba0bdcf3d07a60f6c79d4161a2d2459c1ea8f3e80cb100406c816102f601947a7417b87a60f6c7a641618802058406c416b83c63d520b0d1b51ea20f548d64153887e5d2a0a7d27907b249920a5d2831f5a0f64937411d8e5e0b8a07bcff5237e10c48d640d79d3e39841568e92819f3f447d9827b1f91031e2948bfb00b23322040c6410eae1a8c2c5407f8a5a036203cc53d11a218a2036c81d06622792030d13720c2462c8c686a72311017e304860508e500fe27c803f2c11016e0e1838e807305943d740378d26123200cc55b20e9001e0cb8577003212840308081000e08d403f8033a78250ac226854b1205003e5b5861d16d9001e00c843f0bd606dc07b818f0102018424b84a108ee017c0d28197083e04740b9855502f605fc114805b0c7a001c00780330ca200dc79d8ee51e1600e40678f970f420c747c34037806e3bcc76d8f03015207a47a082930b263ccc79a831b06ae031a01bc31d063e00dc7718ee91dae1e8405882771dd900de01e80cf015a1c0c149803703d23c3c3d08f08806f3ebc3d08f8e8067036420f8ee11e6e3de47838685007a033c05680890c221e840f482751f061b64439400f800e18f406c841f001e05ac01983d9006e42c480980cf015a02240f487a124760a4c3004033a15a41e4af6900f006601540588003109a1fac3f980790fee21240a980d7190e0992007c0070c7a15dc03686510e2a1cccaf1800f028720b408bc33119b9003e08380d92a2e230c075800f06a6034c9db833116e5034e1988c04801f03ac06c8511018e050c33888330cfe191c3b48615106200cc18e84b30f3e0d1409a81850dce034c9c581131fc6459c05485f70e3e003a083c357105a19c430a81531f2901b606c81c90c7a05842f5866f034a15dc20f83d90ca21a1438a83812bc6041c3a482930b260f1c036814b0fa22b1c34d86c511fa4d644fa8117029e0d5c416414f863a47ca08bd1450636116a083c3d9020e45bc7f390a30d56417a083c03707b2041c7e28fbd205e08f426287dd11120a340a9884904ca334c5fe873719ad041e06786c511fa4d644fa884a800f072431e80d901ca06bc0b085eb034a15dc20f86510d0a0e040e081eb22763fc483290a5015a00c400180550fde1fac4018007022e4e5c1788153029e20ccb1289a0800f001c083815322f60a2c2d341eb87b2470c89f8ff5124242a20f1d1c107b246c20e0c715034a1d241e3806d039a0cba0d7c41f1e9a3b747988ef51e0a000c3f787eb25ee4c4c3ee826b1eae3d5414987a11129016e08e822902fe006421f81b701ee063c0408497094211dc02f8197083e06bc0e08f4d1e4e3b747988ef51e0a02a4001803d049e016c17887ef020e4bdc7a287dd05263d5a0e0c84b038207220ecc17118f107060ec8f2517e62d7c1ae85be835f08a400c843f036e063c04081970942125c23b805f035e07240e0884b03b3036428883350cde031c131865103c25dc464e41c181b2072419a866f0382031c5b68bff0f46194466e41c1aa2e232447c85110d96137c04f83d9227626ac7f841af823a05f400c80f70aaa065c02f84a100c2058424b81af03822b1a0e4c6410f0230041ae868283831b740d286510e2a1d4c0e683dc835f020400c855502e610fc0db818f00c2065c25080d9092e11dc02f816f1082194438a8d9b269605b44259517118603ac9f080c7033f39a4600411d832e017c00c84a100c203dc0db8161087e17ac04080d90aee107c0c18077109e012c14e829704520a4408e80b926521e643cd833302de21040cd863d033e07044e481af2296461437290008383450c8bc8fff0dca47620d7c2ad1392441c7ed86e52201067e7af8f67055a3caa0cdc45b02da066c7bb831f1ebd066e0cd901f07b2406a0cdc00300621fbc06792f724b228bc92641618bd606942bb84f10a9e060c0258297053a194434282290e2a02fc31e8022823705848df409987b23e32040c1010031018600c810100c101be780908b07b24262035c1e31e5d01a68e6909f207244d40408b6680c3017c0cb8019094203640d28577031e07340db81c101ee01a4035806128561134bb686570186152c20a829d05220a5c03785310c9602641ee934704ea1cc410f406f8976504c3ac826704ea182c27b406180be006407b84a100d207340d28577045202e4030806f018721a4197406f839a06dc3428229017206940e084bb00de036408d849109ee076430892990336)) (q (ReplayFast.packedGroup 6 0xcdc00386b30d6e3dbc7b6822b07250cde07c8f6b066e3dc207ccf7101f23d1c10a8edf045a02b409b883d0fe60304001803d083e3da4261837d1ed903e67b8821501f2001c77b83a51dbe02c441e87f30182000c01d803d083e3c547b4822b09863dbc3588f6c87270e4c10a8e19066e3b7c05980ad0bbe03040ba87eb292e3ca21c9cf1500763b7a19bcf4704431aec00342179e2a3dbc2eb860525863b7c01d928f104e1fcc10b8ef708ce3dac2158002842f3b7c2778f6e805f3d1c76f82171ede08d401782211ed500be7b286051cde3bdc7ba87a11ece0d4c1238337064a00ba19bc41f00060c963f9897e842f085c1d48ef6842f0e9c32d8605042e0bc435742179e8e3b7c19280030fd64c4c3f792f7105e4bb405483a70bbe181419b8f35045a08f426182171ed2165c2ce803d072609bc0f38b671e510cde2ef83372a550c961d380070bbe19bc76f869b083e54ac1d48ef7005e1fbc9768325066f4e7478a803b08723dcc3c48f74864b3d1c76f841f005e1fac98980a908ee3d9430c8e171c363cd4116823d0986085c19283271ed219642178336875321441d3402fab464c547b4802f0fbd0e9e0818f750f421db47b38f6504520c7479a42218d82001a0fccf731ed60e9c7b785d31eca1ddc1d48f150bca07e41108edf1e6a10ac329867d00050ea67b58f73074e3dbc76f842b00765caa1d3c3951e6a08ac76f8f15015a57021d2cef71e6a09ac7b8417b871e0584013831d00b505860bd8160874344f48ca831f22f90e7e7bb83d9242d0e761ba885a873704bc16c4399a2fa0c6c8d0438d8b8248bc35c923286ff366c38a437586ea2f221bec6b9000d0db60d581a910b60db41bac31d063645221b6c1ab0352202a1b2c48b24221b0c3138cdb04e2463a1add091211a1ac484743598c1609ba1a6cfab0d7a3e9a1a5c7a90662355a1a4d08321c6457441c9120868b063c06c4343836e08b219fc5eb087e0744a95433d8c0a09ba19bd1610d890ca60c9867901b10c4e2638006861f08dc2ef826e861b0afc13b82c0824f0c1409343098912001a183c23102b50c06245800685ff1514b7c42fb858e061406c42f5874611b2174c41305190a0e8c586bb2409087e9f88b652591080615f827708e5077e13882f482830bc40a08102837b0afc163415b831e0b1a0a6c2bf08e503ce0db81bd038d00860a68515066e001c174813901e600844a4815b04c64db43c788c712320a0c36190af279a30aa079c14d000e01cc19b82e90af203cc9b5820106ba0444130826308ee12240c181030aa61db41b181b7192503ce2bc851505d24f340ef811506c211dc244887926da2f3408881830aa60d8c61080f318bd077e9e6851504c2098c7348c2b036e022c0ef94fd1841077e46188c710a622fc4998fc7197d05365eb814d0bde08020a6c00717ae17bc5eb833705d2053408a836108ee122c241848910ea21f46348c6101d64d642098577088e4a5c15681de841f056415f80d883b30b4410f81d9041d024e06c91dd058100de1d088cc803f06dc105815903d21d6a003c1c9006e190400380930d8e157c00f878129be230c075967b0ad50a3615f846e806f024c05d84af006e007a00ec28d003909de13b801c811f023c00e4097812e0072043c0870039025604a801c85ef128c00e42f1892e0072175c49d00390406080801c81f303e400e40fb81f6007207ec0fd00390236046801c84e309c400e4085810a0072071c0e300390386070801c81df03bc00e40f181e20072015c335005500fe2a5803e83bf077c34a42e5866a3c3215bc339056d034e069867e84030cfc10040ff8e32467200cc509003100a62bb80fe802b00a400a403180621a82171c5d1092507d639381f485c30f2429842db87920e9216cc3c907550b2e1e4864a81b3101406c42c787fa0362160c3ff01b10af61f680d8855b0e6406c42a3873a0362146c4a101b109de24d80d884db0fc406c408f811e036204bc09701b1099e31b80d884770e6c06c42318c660362117c63901b1087e1fb80d883c70fd406c41d987f203620e2c3f301b1021e04380d8832f147c06c4193877e03620c7c3bd01b1056629580d8812700740cb80930c82007c00e833b031e4c5c3c04093803e00dc00e80071c1e02ec320818f0f02029407588c309aa134201bc76f0039007e00e81970c82001c28b86130f0214540ec866f0d263002003c01d032e001c00f864100b24f342574007806e007c3d987b50c82072400381930f0204d402c8df117a65972003c0370f6a072432087b3003e007402c8093000e078c66f40938f0204d45e98092806f00dc3394093a9be597433a87051be100de37f870f0e0e00dc0908640806f1be400f805914d637c42bc81d30746358c26e8dfc803f0484320803718ba157400f8c6d02ee31dc289876b097215e428b81c90f02161c17788cf10fe024c0ac836104c204bcb3484a882b338bc28b4093803e1c446364037803e1a34636401f824219043b5801f0ca214cc37088cd0f3e04441c3976c803f00dc57b819918ee1c7428b82eb066e0484320850903921e0494b801f0272230c46382610f2e214c45f8159180201cc49990af02123f1a01bcc5d024219042ad876b0af2270428b93cd171231dc01b969703a61924340869b0dc20e8c1578c6501b2104417382ef0126) (q (ReplayFast.packedGroup 6 0x8b402787d7009337a41488336804704840b0814706260124328812109e213e401182c682c30c4c328810f010e064c06c81590e29051e04782a3071d01260948577062a0c4c3288121021e213c0ad8de904761c541c0837902b201240c786170622051a0adc1290aee00a40614049806e0c4c32881210e46001c0938159039204a42bb875b0df6085c26c834502b60124043832f012e0a5401181d702c207141428bbe838b001c14283990d6e460418d91a682c3049c06f80ff230a0c6c8ba40ff8d86482206fc283241d035e1e180e308dd00de00e857701ae00dc3eb8447217237a40bf854b111e18141c7804502c100de090829f0ca200dc2788022806f0a7c32882ad054603fc23d8799047600dc0e280d7003a0de41448611068a03ec04b80ef01be07d60f0834701a503fe0e282a301ae0c541448841032603fa0e2c29f0ca204840ac8715038a15541198288838b071414f865102420564121871504da013c15682a301ae00749b2847b0556059c1ca81f505d202e419a819506ea13dc44042ab88f6013c116866902050a7e15180d7003a15dc22594310a92152c20b888f0c1a181430880c3010e0ca427b8167051f013c11b428b809e19ac059428981ae0074151857705120c542aa8549010e013c254816705d21b740ca860509ee0d12144c0d7003a0a8c2bb8289089650c420b866b111e08d40c786050c22059c07d80d909ee030a144c2ad054611ec3cc804f083e1e94810805d21cd07d60b380fb0f4a050206bc01d025238dc0b382e8806f18143cc87a506da0de2011c66f0476032410b841f009e13f425e854d06d2008c7198e570466000c01d8ec10fde20fc0b292ed08721d7c76a8ecb1df207d41474023855a072427c823b000e1c5414080d901f6025c04380ef02520ba401182fd2b2e059442084fb1d7e0fa46b640238e2a044401186e1052a00dc3d0842d2ada210406b816e806f153c2a680070a4e049c01b8cd1180a191c66e818b03c100de19880370e761cfc98b84e8806f1d9401b93df0a1e1882140c4bd0b421d44118874504e908e6026839a84470c7c8ea42178aee1a1421a41d7862601240b4810f07020c843cd8442834f0e042e341698bd2178c189413b8bd204ea0aac65b175d054e3868226828f05540eb4145853e2ffa09dc4b929720da2064c0c9003a013c09d8277020208b405e82371f4a004c0be81530ed605a2064c101009e1d0c11b822d0bd219840648013044505068739021210a496c45a8f908277040411b85e9038d049e1c685c10d861aec91c410f8a6a001a062c1650189041e18a8922818b0dfc1ce40678e2a049c1bc404f818a118406293f10be2013c064819703a206dc22c81a5070e26ec6b8812f13de1b84149832f0242006c0c98087020e031c294810f01b2040c03392bc821f157409084770b12001c12188c501a62264966925527b2338a083c1a5044a040438a839d01b204ec09140ff8e5e052428240c5824207240db804f0be211640d289bb051208ac11486850ca210f421f81a70282040c0628715070211ac377832f062a0a5c14e8557042e1d6a062c289087e08ac0d2804f036e07242f889bb0452069c0a08103000e1a140088107018a0a5c1458319065e0e7459480ff0592019c361833f0555041e2f8804f1376069423584bb092208c40a340c58512069402781b7039217c44dd8229034e050400882ad087e19441158107018a043c07f41418502021c05c80c2821f069400381451096043c24181410696098c3a040c5836e0724144822b034e001c32885f1009e26ec20f81a505220cbc029808704860784062826304710a161ab82398e82212a083c5f1009e26ec0d28387237a2ca49069235020e0a444328b37039e060c16981c50641069e1448007087e1944114822b039206dc02785f1034a0b6426a8715059614d41d3828b028a0d9414284d90c220e8c1d291bd246a45b48968239034d0e9e0038b2901fe122c42543a589161204667436586ca4832144c5f1009e26ec0db8459051208d41c9801d000e0b6425f868d09aa155438a82cb144a1eb21c9c2350cd623d2144c5f1009e26ec0db81a5044a059c08080fb017250c42a488f5018612fc9b2841505b20a5c14e8291032614cc1c984f709c6048c06c86df073a0a241bf43938be211640ba80d909ea197436f80e92af60e74308883e867f013c22c83e4866f20fc1ce421784620de20fcd5570205058604380c2827704ecae140f982c20e3a017c0f91e6a3b7c00382171e8e07e47b782291e2a00bc7b686c30ba256fc7b581ed01523bda017cedf01f23cd40fc8f6f04523c5410b8f47000e00bc7b886bb1ed63dd415e8f730bb6569c0f68ef6857b177c3c48747038e0bdc38a41f9842e3d1c0fc8006842f0e9407c8f35072a3dbc11280070d661af47b882171ed907e635a86bf1ee200bc7b640f983f203e401782bd03be3d9418e831f1ece0fec7ad42bd842a07e411a8edf01f200bc1168f6d1e8e3ca400386c31ed60cfc0f68f691dee1194ad141f981f209c41d38f6d066e0e9c7b683931ede09c407c821501663d947b987770c0a194c2f28edf04de02b42ea8f69057a07e21d3c3931ede001c35e83a582023daa1c9c27101f208ac76f8f15015a00ec06087ef25da10e47b983370ebe3db219bcd7f1ee903e67b880f91ed6) (ReplayFast.packedGroup 6 0x3012008c00f019215dc00886910ca25db4a158101053a0dca008c017002208d42bb800f019200ca008c00f03da03f40e480110aee0bc400e82f7083e08a405c8019030606dc14b804b045217940d2800705220d6419e802b024601b483b8873243e445c0f8900c8033003c008822903da03f400b85e5034a15dc17b801d0a9e15540bf872b036e0cf413785b70c121b240ad807103865ae40624011801e04042bb80110a9e15542544011801e08b411b866105e2166407e80190022017411b85df02520e0417c803880bb003c178822d046e16642ef8129003a0824305853913d100460078019002207b4178822d046e16642ef801d083e0c3c1ac85f300d2017488890590496078202ec05d20de09140f0405d84ba078200cc00f03da0bc411682370b3219842ef80c905ee1c543a882bd003212c4265860b0f9208dc007822d0962182c0f6866f0c32001c17b801d08ee107c02e8d732a2e232447c86c50a32078202ec84b1ca201747134019801e0bdc38a874f03da072411682370cc20bc42cc85df0cde04a430c8007003a11dc03b87610ee20de41e6860b0c1206bc099801900d601b408b857080d7545c46180eb0093034c96587408033001c00c851119e635cc40887408033212c2fc8c98802f04040074015a33a48f43619234802701fc04a82c0801f15dc00c800f04e2003c035822b0d0e194400b8013000e0b2c1378217072a1c942db86090c1634440908167017200540e4806d0091005619a852710821ebc6f4961506e2013400a83328093182c2dd82cb000e09840b380fb00220dc43a78747009202041b487c9009a02fa040c1650c120b44150406b8ca2005c007800700d6020421e8413004e07240908271072a05ec19a806c81031a1c00b8013001e001c1308577088e0724090816710b209c402783950472194420f96150a4e0204240848b17aa1d5c631811711d90206036922f22a2436410d901080db01b419887410eae14ec22e858a80db191c08b89f5118603ac06995b916e501ae07d800e802f003c00b823b0892177c011c0fb071d005e2bb80170033112c1458448802f0484009800f0aee194400b84471bd2105407d838f00321c541bf874706e205a40b2874514c6136200cc83f06da1a9200bc00f02ce0724156865100260d3c0038577002e04440c1961502e6149c00c80230c4a133c34e86d109061ef2011c38704c209c40278023022e335c94b879f119e1b8443f8a3306c100deadc8cf51415008e1af887510fa03ac9ac8cd7252e35846fd818918e9006600781c9055a194433782610eca00640118cf309c2142428a8b5308461cfa011c00f066209c43a040198026003c1a781c902ce005c08896150a4e15dc0c181730cde00641988271105900663b2811104c209c4027882d06be21d443b8861259a0cacb1d877a802f0ab41c386510cde001c1388017048600dc00c80230eae15c429d858b0102035416640198eca1ccc0358cf3080e006428a8b5280d7334c3b285630efe24a449588b310fe1324900850f172500de66b801919b9005e00380170662045c00c8d5d1bee062c6374017802e20b4011c01909d2165459a873e802f1a7400c8694802700dc0078013002e059c0684017801e15dc00993cf0826111c2f4865b04e2035cab68395009e04841b1800704c2107c00b85c5097a1dc42218173062a01340e4816700461e8438a806d04a601aa036c5c501a607d41c28a6306920a9c0b7848b05ce4e544164023800e004407f848b0285005e1d1801705b213540368242802715dc71b80830b7a048400986050dba199413a4013810615dc00980230472060a011c00f0046059c0e487a1000e09842a9817d0a920d8c953822b032a09c4024c04900d716fc5f98b5f0f463272024c25301a607d422e83490916333a011c00f01f6004c003841f00463e8c93c902d0c46013c0018be721ed008e00780070902122c1388cce8027003c0038449072a06540b380fb04e205ec07c87a1029e01ac0378481049e3252007c5770242008c00380490fae111c6f4817f0a96104c01b888f0c0a003c0778065023a053c3d0866b02f5003e02487d70aee111c20980ed0046152c0bf8de9111e18443028037002604841c980070392107c08181d70452003c3d081c501fe0476240848b0eae098c6aa400f87261f5c14b80730aee111c2a58de9111e1844306841302221944094811d02be04bc48d8507036e05bc0a293ed027e205c9b68157001e18520ebc01306e5071622091c481db03b40228102828f18140ff826e81ff44b4816916d212a1194001404980460e4c32d804f045a11fc01183930d0e05fc026803725d60b62009c02307261a1c00990b9140e0e6c01b4023804603fc00380490b1a004c85c86870736051a024c02301fe001c2c68373009e08a402440ff940e1f5c0278372804704840948577004608d41168651009e1f5c22390b91bd2012c209837f01fe040c14894bd052e048a07fc121046a19441bf822d0252037e14b804b10d20a44031812280c3037c07f80608047085c2bb847f004619ac223416982b20c1a0b0d26723621b0c931402382fe085c0908169009a013c11b808b087a1c541cd81290aee008c1188281207e069a0a3c023000e16340a3816103c64b4c08141618046001c2c685df042e04a46f481b2828f)))) (q (q (ReplayFast.packedGroup 6 0xdf48758f21209a3f5401e8396802f08a41ca8029002e433407881ed0192432c78983d91f961fa4821415f8302431a078c395002e08a401480fd2199005e00b839500523fcc07880fd1db903c61ca801700523fcc0648ff107b22ea402a81ed1f6d005e114839501e2019c0ad8395019202a400b81ed20c9005e05480050c320e5407880c902be07b400b415f872a2ea40f68ef481cb3d240729193094a56fa0adc5d12b7d03c62e895a700520e5496980fd20cd014e3c4815c805305a40148053072a198411480f106963fc486585d12b4e03bc83240f180a608a41ca816902b611dc08195571ff243447aa88e3000a239a029c1690052057c029828f235d014e138822501e2057c12a8fd301f63bac473805300ae55b47ee425584aa0b1c2e895a6858f095407d822502be3c7c1ed87e884ab08940af825502ce412a12ac5d102be56fc00288e702ce03ec77e40f182b6057c23b861920660c3c2e895a72b7e426c00280f111ce0c7a014c619070e11dc1e9838f01f600a40af81690b9e0f4c16b8ff680530f4c2e7816902b60e5416b8ff902d208a41ca85cf07a60b5c7e580431fda095401487750f423fbc0ce8b311046207c0b987f72aae0ce419d80dd1f6d09567fe90d300760952014c229072a18641c3847707a605a413186dd057e0b1c01481590e2a3ff4869842913710d2e0c285e903750d26ab095be867f17a44b5820506450cde8c485cd232900562bc944703a619bc34d8142800f005400341619ae6001a030c061000d04ee0b08006801f003c09d43338b1a001a195c00f2b11087e007821e824f049c00340f3801e03ca16dc00f05b50ca61ad80068643215c003431f869a001a17dc00f05f507060e080068127003c04941d1801e07420c2c00f03090576007815c86371c2400340c7801e031a0e3c00f038d08460078210807f003c01f4319880e001a0f9c1f3000d0ade15b80068407003c101430f8dee001a183c773000d0bde00786e285e3003c2d942e9801e288210ec00f043909ce007827285c723ac00342d989a6001a169c00f16e90b461d7800680eb01d400342cd801e14a2164c00f21f90b0629f8006857b330c00342adac72001a155ccb9000d0a8e2f68006853f003c441429d801e59fa14ad201000d0a2e007922a817b003c05e4289a7fe001a142c7db000d0a0e936800685035c940034263801e4782129d4a3000d06360c68006849f22b4003424b801e59d2124c00f14a9091600785ae8477003c4f8421b943e001a10bc979000d0836b0d8006841322bc0034205801e54aa0ffc9cf000d07de00794b883eb003c20e41f191e6001a0f1d2b5000d0786007869883af1ac400341d58d7e001a0e2c6b5000d070e33b80068377003c34741b3801e2f2a0d7c00f1bd9069e0078df48337003c6f74195801e31620c5c00f103506260078c5e82fb003c62d417b801e204a0b9c47d000d05c6243800682d31b0c003415f8d7a001a0adc6b7000d055e362800682871b2c00341238c4e001a08ec623000d045e007868a81ff003c66240f9801e18b207ac00f17a103b60078b4e81a31a8c00340cb8d9a001a062c263000d02fe36780068173003c6a840b7801e17d205ac00f18c1028e0078c20813315e426d408b801e283a044c06d0a75020e3b380590f6101260718130805f01240b68357005e32441ec91ee81030b8cad3407f81c621a2036c00f00da204a03bcb5b00b22fba038c293046d01b616a84ac80d7028cb3d4069a26644ac2188fde80cf1db4081405d8af20e4200cc0190c8d012e027804b04b206dc27c88e88097013c1b780fd02d100e602e86028067163c3a78714805302d4163401d83fe081411b40179dea41941ec9068802307dc0b2400f801e0404008804b01150046033800f020200e411b86870d0a08b401980c9025203f40088007003a005c0b683810eaa029c0148069203e0dac87240698d720262014d24b0d72493200bc00f020200e407e8011002e083410982c502c9005e0078101007200cc06481c901fa004400e82f708ee0dcc00b801906622eec0dd879b0051019e0078101002200e407e82f1045a4f7410680330192072400382f7003a01b40344039801e0324080803900cd01a65dd87a100930e7c90d40398bd6003c08081290d0a0e040f68229017219bc01980c9039215dc07e801105e2007417b8477083e1b240db80c3007205941ee804903aa1b7413a83790366298c38a404989ee0edc03880f5078a4d1c13a4039836e04a41c0816d109600e405f84f7009202dc0d34049aa2e232447c88c301d6001c34d86af0d8a183c0d7839f0266012201cc6eb02521a94b0a8291033500ce0078577020204a40f682f1066a00cc025803900d217ac342822901721b24061884103aa1b740d34069801e040406480678196513a025c00f01921a44328829d2ed900e6025803880bb0d1c19d8558809706dc0194039801e032408081ed01fa004400e82f7007208d433781f501ca117c42585bf193a14440b840398066003c06482290cd6513a019c00f0192072408080fd00220bc400e82f7011608dc116866f0d0a1a1c0198039254e07d45dd81bb0f3200a201cc1f501ca022442582490a221d040b88c9c80670cd4094820d27ba160c35280671081006633f882d262e185200bccdd2a2e230c0758b732b72) (q (ReplayFast.packedGroup 6 0x1419891ec800b01e4031800518e6072415e82c880f3018c00282ef05aa07245aa40638112001615583090aca00140e4801b80f2096a002c3e70aca0c240028d0d118a4b3400c81c30eea1d9410487790dc21a7c2b9812f0475001661580050a7a0b8c467887f052900162b283091a1a2314966820903860c242b28d0d119223e400c87750e2a001433f801b0d36055c30c81de80371dd438a8309000a070c2b28d0d0cfe0064138801b0086077c050826300c5028646288991186227c13b87670816034410b84370fd23ec200cc7750032159405080a701120c2405780ab0e522d7403c40ab8eea028405380af01120c2400c8565015613a446881c90e7d02be0448765015e1ba416c40af8aca12b418481c900f1029e3ba80a10032029c05786e904b502be3ba80190142096c2ca80ab8aca0b9c6b88573025e065c0b880891a1a07c446340a78eca15940e1877912524d642c583092d0e51ec68685071ae21ca2050c2e7056e026e1558c2705aa357c1888c9880fb071c11682370b92000c03e402988ee009c07780fb0382049c32d82050422080c2e4802900fb404c83d95a721b501360e18914808b0134022838e80ef05fc0c0829e80df04ec1be926080d309dc19140638bbe27a200cc29902ba09c409080630392090c38a829905360574130961504660b34063801901a60c243de89db00ed018e14c82fd0e961d3414d806302ba5854172816702ca0502031c29901f6057202ec5e70375015e2ef865b040a18142bc8585070627a2021c235046e013c508842700860c1c813926f0bca0714938867b0a1616648458a1908a209dc054872100aa0cf43f581e70fee0acc0344043846e013c4fe8427142208d40948043206e07540e281c3206240e42f286050b6201742cc827707120cf44f481fd2c5e12ac1ab8694808708dc0278a4d084e284401e8431111a07b407e909d14321c8402a87ef105e1f94021814b00f9010e2f280430c9e44ca021c0e70cc60cf4944401b800a040c81691bd00361db47d1804f045245b405686350fde1fac4179313039604dc896927f114200d60a7838e8037001411a81f90665001607d80fd0009002e30c8003021e08b432d829705325a2c1014005a37a40b40028237066649f402781d524ca49e404d85e5028d001600280ef2129001681680052b0643da002d02d237a013c114926522da568c11e83248007033c2e880170006569c1be80290016001480b901120320324807819d103e208497987f7108a09ec7ec87a127ba4034228824701ba0cec132400b819e174400195a704520e540ae87870f16014c71984a8800b033c2e880170006569c1148619000a0b9c1ab94a70362002c3ba882513c2091442f82f305520ae2002c035019e174400b80032b4e00a42d180050016207c410900b25e6211413d801b1fbe40841628d78806b033c2e880032b4e40ec005c003002e033c2e880290c32569c0d8881f10424bcc422827b000a006c01a87a11fb64f7417580fd001500d63d0901c80370d4c986400b872a08a402981a90c221e74953801b181655b410982c3060a164438a40058ba206c441387e72b4e0df481580c9204a010c07e83ad1dd9000e00180fd0006032400b80cf0ba20df40f680050016015c1ec80351f71015e001800b03da032400b861900de0df406780050ba23b5cadf80a70f421e743aa400b802e0df40678003019207b400285d104ee4f740058ed7006b56fc05392a6801717445788035104e1f9c1a4807d00ae3ed2002c6191dfe422484b8fbf094a238a001c017019e17441be83950052000c08180050f8a00ec41387e700160d24aab8f9e8017005c1be8395020600a400595572681002e00b80cf06fa0e5408180050f8a209440285d12b7e002c01d80290bd2022c16d804d0982555c08c90ba800b00a4aab902a8007033c1148661072a00a40d4834b000a021404b808d01de048c2e8866f1f76425484387c52b7e014c4128827014e002c057909326321fcc0168b03000640f444d810d0de21b5483840058cc20d2c06785d104520e54337802901de04840e48e431f76425472090870f8a56fc029881f104a209c0538005001602bc055909325e64c643f98b03000640f4217804501b6048c05083cb07ae226c03186f10dea41543b186d30eea4f8c2a0813f0289036e0d4808710d1033e1148029019e036c07e80ef2091036e06780db010e025c330834b002e03f41be8229005243cc7e790e92ada568c24790c481b71984067834b002e0df411480290246036c87b90f31f9e43a407890c5020a05a4824410581de033a078c661069608a48748fcf007a0e5486c8063181655b43d082a903de438c86a835305e621743f693150eda412206dc0fd019f005c1be8229019e03c4064880103da04149ee845103220f6452190ed1f9a411c98a87a1015201543f590e10fee091c06d41919de23c5c7918f1b1db21e84ad18f190fe60d4c123897e820b0484195845103220f647788ed9020a3c420c8d0c31f9a041482340f1802e0df41148395005203c2067c01706fa08a41ca8029019e03c6081955721e5033e00b8229019209dc0f680f127ba033c7788f1b1db23c440b4c03d091e4c52067c6191486033c8278fb3208205a40c8904682d309043d09044819f56443f087e325e61fb498a80ce81e3) (ReplayFast.packedGroup 6 0x1400485ef235500a602f826e804b002403c802900c60a5c0358221004a0d4c1ab8075085247bc3d091fe80eb40043d09008804b002403c80250f420cec90b8429201901ae03c8029052e01fc035807480ff35f403c406b801201e4014806302e204a41a8807f00d6467a03fc00900f20d44014806302e204a42148fef00d71e8418d814d083601fa031c00900f20ac414b806306ae2962031d3c900f100a603c8009005246f41588357052e4832014c01f0bd606040bf81290052018c035878500fa155c20d807f01be040a03ec4f9143501ae03b824509f20282031c00904520cec90c915d0522088a014c009003e00a43d0806306764862031c00906a60d5c14b91f0805301e40048229235646547438ff3227a00f42178425015a03043f59313005246e414b87a1066d00a61358028803f006c004807900020d5c14b81628003007c000401b80363fca026c0792492494c218901c805300242bf817914160c9c16e40278af258542544007886202fa002c121001201e40e187750106000400380050c32177c14582050cbe009c1518079061205cc18d8d54804f01e400481c3010600043ba80050516197c33085df040a001c0318027061205cc18d807c804f3ab48ca81750bf5001603c800700c61dd40e180830002098c014806b246a46541ca8005004e28748a885fb22321e841269218800b01e4004808300d6070c0008007000a0e1c2f4804d174e02aa035c079001200a403181c3010600043ba8171061205cc035833f00fb318c16081c917a901ae03c8009000a05c40ac8173061200a40318083004e06f404a8c6305822f52014c07900c6070c0418001000a1dd40148171061205cc0ac806b1aa900a603c800700c6070c0418001232a48bc1ca822b22a2404486c80ad02b5001e03c800900c6070c04180010eea0984062809b00fa049c00387a1040a0d542f4802880fb01e403e80830eea070c00085df04c200e203ec009018a024203ad19308523fb2031c07900c618640e1808300021dd403e81bb0cc219341028477000a159408081ed045a00fc055833501321cac045898300ea231444c92cd009a1dfc156837b0bb21d8c29b803d04fa03043f587f52626236409b90fe811701e403180050386020c000807d0eea06ec3308101040a07b40d18c99011607a204cc0790012020c0e18463017d024664c807905560022045c07900fa1dd40e18083000204040318263007209ba031c00900f2070c04180010eea01f40dd8661040a001408081ed045a068c01f809b00ee0724045806309e605645d7832a811701e4004800501061dd437082ad01e6247c15580eb17fe02945b6407d80f2070c04180010bbe17ac2e48775011609840f6807c8117032408080fd1fda0394864408386620022035c33f0379002609081c900f2002413885bf105a19fc0358614807306dc0e3401f80f240442189222801300249e68083036e01e400480bb003e020c188872300720564290815d0e760e2404c8237038e08b415086890ae2022c2ef863b059e000c925403980120c440ae94f3038d007e0e48079061215740048723010602d44208039060a1454a7f88c50c624b3404883470bfe070c3b287790dc2135400f8594816b01e418480910f7a01e40418009062213540db80f30e7e02640ae8111281a06d2048c0790612020c00484cf096a0c441bb88c50c6213540db80f309d202640ae811112d206d2041c0910392020c3a040af85c601e2055c7231f26092a053c25104ba416a048c009017620b2044c07901aa086a041d3cd0011008e080802280db1a6c048401b80f258d48db400980f2006c92a8008803701e4004812100da0c240e4801a801314f403c8121039212d404483090aba34344628631000a133c2bc876b01060024088812f09d225cca0686e10f2a029c48884ec814f1a0415f882917120d9c1d1867f04ce4f42004c07902420014267876b1052020c9c4854f0aa6029c5c480ab0dc21c3c38883a309d219fc5638253036e002417c82cf057e076419140ab88a619fa053c0790242072425a80890612157468688c7117e230c42984ed0e3a4a7409c82ed0dc20a9413f88410575020e09080a701061d5a053c089039201e417188c911f205cc00d805909ce034433f80a384e206dc03c8173046e08b4337800302ad006e03c855d003502862a582f48123186416840798122048403c8117279a0872048c0a1012204840be40a18122028409081c90365028604880790242066c9e681af19fa031405c40918142028c0488079014a03ac46192970bde065467e84d5034d024605180a106ba029418080eb0122230c94b81948147028403c80b5014e065494b88cf10fe4f340c480a305de031411f40a780f202d42bc80a102ee0624177828901210286050858103920bda050c07903924f3407a4099846e071c13185df290101e605080790392029c090817d027a233c43f8098814f03b4050c1c900f2028405387330632048407f40a18142029e053812105ed029e03c833b262e5b4409081ae814305e403c833b06621d9405093b70f4620540db886304c20cb410a822c814301e43998319024206ca04cc295014501e603c81c901f101e6090817b0abe062ca6f88c301d659ec05b40638e461d6a00cd6a71a3e0264174962e800b1dd438a801900c6))) (q (ReplayFast.packedGroup 6 0x2c1388c04800700340058003057e003c17d819702ce0a3417f81e1053a0ad2007c00b02ce003a006c00b02ce003400580030046003e0058271000608049e68ae32a22017a006c00500f2000c15f801300160984090800718ea2d6c2ae83090a2a059c011806d0401002e0028003000e003400e800f001500760068129000604840038579003a025c043808f01de0cbc100828d0222152c20d8131005a042c08680271c4a1b845ff88cd17f90076033800d8252000c006857903a20074081838f061a038407185e502b221a417f832f00d206e498e401d8af2000c023808701de018c146400d800a000c003804f0017002c04b8c04801701e400280090006001c0908c7506120e3c18680330bde46f2001c00d003a000c189823503f200340038003046e011c00f85790015007e03c8171001a000c11b804f0252007c17f80d7065d002e00281b71809000e03c801d000e05c400680290016009402282db006a00ec0298002807701e40b88229007646e47f991ab227a0e2c1c480ad17fa03040f287eb035a442a01dc00900f2049c0b8835700de0e240778bfd03f6018201ac00900f205c40038065018a1084037400b801246f491a927906ae002c9064025801200340038029040a007409487850f12000c027802501c2038c0fa88ab005a011c0dc819f00c9009603c800d000e05c401482050f12000c114804f0cde040cb158025010a035c20482ff12f6044444d8bfc800701e400e8171001a08b4001902924ee43bc2ed92d32b4e4232014c6810bd6015a012c65b001a04a410285790f1200949948275078200ec2374025820604a4953822d008e0a44197401d801a00d4012860513d200749e68204803b00340128029046a00740fc4025801a0094022c129008a047c0968af301c20122022c57300fa04a4b0a82ff0306035c236831509e653e42544025800a0024012800d00fa00a401a812905b60114b0a82ff01ae11c407785ef28aa0772022c009004a03140908007022201e4613940d1849009603c800d024205c401a86190252001c7f9805b13d200942db83c101c2038c17a82ff0262011202dc07902e246f430c874f0e8e01149bc82392605011603c817105b646ac1c4843102c231aa014c00d006a04a41378029067a0f0407080e308da00ee43482fe806b177c2f28236801b01e40028171000e0984006869b006a1864138833d0bbe048406588fd26b2370c63a805f290900d6138800500f200240038c0517e6267c006826102e2048407d816717fe370c46488f9067200543d0803a801b01e40b8800702ce11cc23883c30812106c006866f04e20bfc088889b133e04c45fe400d82ce11c420c84730782001c138800500f2154417f8121022230144cf8bff02a650345fe4007800e00d400685df04e201140b38028808b00d4022800d000e09c403985df0f4202ac98e400d800e04840b38005001201e40038035008a003402f805b0c3209840b8869b019623f49ac8dc30f4235841a08271009a178c014405f8ed601d2006c035000e059c02f84710aa201fc113818704e2003203fc00702ce11c417f803508e6106c1e18121008a1c541b887470e8a21a202dc00700b601ce0b3814c80b7001c0b3803500e60114003828d0a8a15442a9807500b6060a03ac22704e235fa02dc1210e2a00cc117874700ea0c32022c079006a001c022817102ce080414682ff00b6109c2f1826d03c201d66b881f680b7177c1028271279a2b8a022c079000e40b40229265084e08ac1ca90f722da177405695be808b011401a85e3000e059c14682ff025e07da022c0350bc6001c0b38271005100d603c800700b601140b880fb02ce3e8c01a9095205a49e4054804f11c643da022c00500f201cc1c78387057e03640cb820f0242016c003925502ce0a3417f8111008a0ba41698e0706123e5202dc00700b6048415f8073041e03641c7819702ce0a3417f81e1053a03a2039c0fb000d016e0908079000e49540e4827100b601ac9e68b7080d700145b9405b80f20024002817100b60d7466e405b80f200240b893cd06ba0b3201dc07902e2494480e805b210604740e895a721c5009602f89e8800f001c012803b00af01e4002800902e208dc116866100060a2c2f791b48077001c11b822d0006009401d805725a601e411b868102e208b40018103030a00a487790290102423202bc0790012001c11b822d0006009401d80570f0a15e40b8866f02524b4c0818073011a0214197806b0d36055c47b88fd01d6225c1f092ca80d701f496b847309fe00b408683c10b21015e03c8171046e04a493c8e2500ae1db4238403b80f200240b882370cde04a4370805302ba027491a91bd205a49e413483570076015c906927f0e9a25d4165912d040e0c5c7d1402582520094081828d010e023c2a280638836030a013c2370252014c01387150f3a06fa013c68126520e8a012c0070ed9003e11b822d0cc204a4007834b067e040c07080e3004e04c414e4007809e00140048079004a04a41b4961505fe035c0038069051a03bc186838f02b2179424281b903ba17bc01982051421001e00480790242495401282ff01ae58541b4812902e206dc03181dd008e073c08180cd1416206407588f911860b8c42591ab1fe60f64003406380f200140b880630712338caf38cd680c7) (q (ReplayFast.packedGroup 6 0x172a003c001001209c40d593cd00160d9c003400b800200143b5800900164f3413882610356089c05984450cce149c16680490136029402f8c02801700041158150801300040d5876b00120d9c0388226801300040cc80092ee615e43b584a903920004008810904520a4c0748018801308b40db8007800a0b34010816e800b000400387b5039200145a480250012002c01b8b50801703440054009800200140e48b55009200245ac80611a1a231c45f82830cde03a437081e300da0b9c1248b528017000400281c9000e1ed45aa804900122d640308d0d119223e40518b44800f001c00281c916a2002c0908b54801700040e48005288e19bc02b800916b2018468688c911f202645a44007800200140e489650af21daca2381d3000e1e42004d3cd000100160e48001010600149e68b96800b0004004800304ee00140e480af119e21fc03e82e7118a18c40418249279a2f8404681b716e100260008005039202bc0488025119223e40248987002a1ecc02c8bd8800b07240008121279a0b22000c121000a007400480050002014c04d800a801307240198005800a19bc0068027004a000402980090192013c059821500260ec406880d504bd0026002866f001a009c012800100a6002400d804d010e059c3d0800f0c320a14009400f804a0004029832901aa004a004c1c9000a19bc006802702420094000832b02021f3c07e8009046e005c015809d001e05b2015c5e5007200d200bc66f046e0094000805300c2144403f82e7002e1864168869b03d61cac496806520ca097488440178cde000404e802f001f075c3d0816a800b00340128089000a003c009c00100a6000c00d8271008d003e064800d004e04840128001020207243e780fd1d1600248d2823702361e843958734800b003401281210112000400280030192003c047810103921f3c02e822d042217ac32d81eb00ee579c01d806320ca44ec12b91b0801f00940008053024201847ae88c911f2050c106800d0112001434d8025002e000c06482630242000408081c90f9e03f411682111bc607ac05385eb02aa1c5404f807709e603cc0ed4005804e000402280611eba230c07581c900090036090800100a6004c0308f5d119223e4015800f0cde0264006400f8006048401280c90392003c13887cf005601741a1402b801e008e138888c800304840004011836e2192000c02d006e010c080816701f6000481690950fd23e8a000c02d01f6040438a815900020044015812b053a024c01184f9045e01da015c02d0e2a0004115801101f609c4056802b054e00c437080510f5600d2015c02d000200dc13186dd2c2a0dfc19a871504e20724130804305fa00d40b780a100d5004626a871480031c5400084d50021000638a8159005a03ec080803700861e840158225009e0254000831d009900ae05981250b320d12008c02d01f609c400881cd02565854028837f070e02b438a816505fa0a9c370879f0069004638a872302b200b407d810104e200dc02180930a0213e40c78e73007a05fc0c08011035202f42ab879b06f209e411780ab06410046059802b009e0a4414b8011009900f601681010e2a056407d80930326063c39181672c2a0bfc1bf803d016619b434b81a5070a09d4083828702c900f6112803105fa0592018c2a7043e1d1c011402d812e072403c866f006e010c0188619017e23dc47e80eb26b202bc0098045005a04d4042801c806301e402080c903da03f402e822d0422196c01f85eb010200f47db8ff11dba3f8403b80b106f600c402a81a101523f0441d92f70fca1f2c460811300f500f602081ed01fa01e4064805d0422196c040822d007a41bc8368ef520b61c544c981590096414201ec079008203240f680fd00ba084432d803d0fde1fac3f2931301522e7479840a98c9a1334135956b221e288c10c91a6807b02a439080c1007a3d32040d13f20d23fd47a882df238101763308229002e0a2c02e90691fea0204867404180f200dc02191bd0e2a01043308017051646d2020c7331d1208b402785eb235601dc1d090a7052601048dd401b846e013c00d407980f20bc401b804300121c5404b81590e6608d405e8237009e006c0f680fd016a389c7f880b70e8e17941188ffb06f201040af8fc0816f3fd412c81d7031e4b0c7fc40b580ca3d343f4906480f3025c01b8043236e3fdc0f680fd20d61fa47a940438092015c022403784ee000a00cc01900f100260218078800b00240028036805f00bc00440ad800a335a055c0050b860022010c02100110296181800881430454004409d81ee01e204dc35d001102660f98008812f002400285ee812b202403c409180f21374004408f800a0b4a046c20b00f1022e0cf8008810f109c03c40858c3e0022041d25500f101fe995800880830014020407d8502002203ac18d00f101ce127807880df0b5403c406d855e01e2034c3b500f1019eaec800880cb10c403c4063871201e2030c55d00f1017e177800880b70cec004405782e601e2029c17100f101261848078808f00146684045800a37ea01dc0051c0500d60028cdc806700145cc402d800a2fa2014c3390011009e1a08008804b0314004401f86c2002200ec0051ac1004e0028c74801f0014602400d800a31a2005c0051859001e37f86ad0615000e00280070006) (ReplayFast.packedGroup 4 0x24200049e680010392001400480070e5a16ec2db85ab0af2002c04d80af0042003c463936d001a000c01b83a3078203240e987890f9e25ec23a81eb114a0b8417f88690a0a0444099814900ce30da006c005000202bc46488f9119e21fc461889f0cde231c004809b0af20034088836900260004002876b0022017c00f8261011606dc2544013800a0004337802101360cd40149381108630ac3c48c1b0d36114c04581fe801b00149b68009001a0cd40148843184630ac34d806709d601a2006c00526da004403384eb00190046633809918550036002805f293e007c1be802500d2308a005c005001631cc09a805b02f200346fc80751abd00360e48001000e16ec2db85ab0af21dac00183a3059a1f3c08081b703d612a2005c0050392001c2dd85b70b56017c0058003006e0e8c1e087cf08ea154c17f92eb022201cc139400b80de002c0128c268017002c337806f00120014631805f184e00a404c88ff10fe007a003c001279a001c004c4770092015c0018c6300de37e2003c001000a001c00493cd001a026c007830b02522714130805f014a00a44d4400f8046001404d800f00be022c5f980290149003e000800501364f34601400d8002003c0378a650019003e00089bd001b0c2c005c02305990026000876b0dfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39382 : (runProg 6 (evenMask 217) (s39382,get4 s39382 0) p39382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h64 h70 h78 h79 h80 h87 h90 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z6993 u70 70),(R u1 Z3 1)⟩,⟨Z1032,(R Z4357 u22 22),Z7752,Z1032⟩,⟨Z1886,(R (R (R Z5204 u20 20) u79 79) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2590 49),Z5854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3620,(R (R Z7144 u64 64) u94 94),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1278 u26 26),(R Z4742 u8 8),Z7843,(R Z1278 u26 26)⟩,⟨Z2055,(R (R Z5318 u20 20) u22 22),Z2055,Z2055⟩,⟨Z2768,(R Z6458 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z399 80),Z3842,Z7493,(R u80 Z399 80)⟩,⟨Z1446,(R Z4861 u8 8),Z1446,Z1446⟩,⟨(R u107 Z2239 107),(R Z5452 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2982 90),(R Z6747 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4089,Z7640,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4960 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z5693,Z2435,Z2435⟩,⟨Z3183,(R Z6853 u94 94),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7015 u64 64) u70 70),(R u65 Z27 65)⟩,⟨(R Z1093 u93 93),Z4492,(R (R Z7775 u64 64) u94 94),(R Z1093 u93 93)⟩,⟨Z1944,(R (R Z5227 u79 79) u87 87),Z1944,Z1944⟩,⟨Z2639,Z6006,Z2639,Z2639⟩⟩,⟨⟨Z191,Z3683,Z7209,Z191⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4778 u8 8) u79 79),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2088,(R Z5357 u20 20),Z2088,Z2088⟩,⟨Z2794,Z6542,Z2794,Z2794⟩⟩,⟨⟨(R u78 Z496 78),Z3874,Z7540,(R u78 Z496 78)⟩,⟨(R u29 Z1472 29),(R (R Z4879 u8 8) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u107 Z2271 107),(R Z5494 u22 22),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),Z6790,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4191 u20 20) u79 79),Z7661,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,Z4995,Z1774,Z1774⟩,⟨(R u49 Z2497 49),Z5765,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u127 Z3246 127),Z6872,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3543,Z7068,(R u1 Z44 1)⟩,⟨Z1153,Z4600,(R Z7792 u94 94),Z1153⟩,⟨Z1983,(R Z5271 u79 79),Z1983,Z1983⟩,⟨(R Z2675 u120 120),Z6145,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3756,(R Z7286 u64 64),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1387,(R (R Z4797 u8 8) u20 20),Z1387,Z1387⟩,⟨Z2155,(R Z5388 u20 20),Z2155,Z2155⟩,⟨Z2856,(R Z6626 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z3996 u8 8) u87 87),(R Z7577 u64 64),(R u107 Z542 107)⟩,⟨Z1580,(R (R Z4899 u8 8) u120 120),Z1580,Z1580⟩,⟨(R u45 Z2312 45),(R Z5546 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),Z6816,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4238 u79 79) u120 120),Z7679,(R u90 Z927 90)⟩,⟨(R u107 Z1827 107),Z5024,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),Z5789,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3316 u120 120),(R Z6905 u70 70),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7108,(R u65 Z116 65)⟩,⟨Z1201,Z4688,Z7818,Z1201⟩,⟨Z2026,(R Z5290 u79 79),Z2026,Z2026⟩,⟨(R u113 Z2714 113),Z6370,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3797,Z7461,Z330⟩,⟨Z1410,(R (R Z4819 u8 8) u87 87),Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R (R Z5413 u20 20) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R (R Z6722 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z596 80),(R Z4042 u8 8),Z7608,(R u80 Z596 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z4940 u20 20),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),(R Z5579 u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,Z6833,Z3105,Z3105⟩⟩,⟨⟨Z1016,(R (R Z4300 u20 20) u120 120),(R Z7729 u64 64),Z1016⟩,⟨Z1862,Z5044,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z5819 u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R Z6959 u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3432,(R Z6998 u70 70),(R u1 Z11 1)⟩,⟨Z1036,(R Z4381 u87 87),Z7756,Z1036⟩,⟨Z1890,(R (R Z5210 u22 22) u79 79),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R Z5863 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z175,Z3637,Z7155,Z175⟩,⟨(R Z1306 u93 93),(R Z4746 u8 8),(R Z7850 u64 64),(R Z1306 u93 93)⟩,⟨Z2063,(R (R (R Z5323 u20 20) u22 22) u120 120),Z2063,Z2063⟩,⟨Z2778,Z6470,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z423 1),Z3848,Z7505,(R u1 Z423 1)⟩,⟨(R u90 Z1450 90),(R Z4865 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u43 Z2243 43),(R Z5467 u22 22),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2987 90),Z6756,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4096,Z7646,(R Z748 u16 16)⟩,⟨Z1742,(R Z4964 u22 22),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5702 u120 120),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3195,Z6857,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R Z7022 u70 70),(R u65 Z31 65)⟩,⟨Z1128,Z4556,(R Z7779 u94 94),Z1128⟩,⟨Z1956,(R (R (R Z5231 u79 79) u87 87) u120 120),Z1956,Z1956⟩,⟨(R Z2650 u20 20),(R Z6058 u70 70),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,Z7233,(R u1 Z195 1)⟩,⟨Z1360,(R (R Z4782 u8 8) u79 79),Z1360,Z1360⟩,⟨(R Z2098 u120 120),(R Z5374 u20 20),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2813 u63 63),(R Z6566 u64 64),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u90 Z501 90),Z3878,Z7546,(R u90 Z501 90)⟩,⟨(R u29 Z1477 29),(R Z4884 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2275 107),(R (R Z5499 u22 22) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z6796,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4198 u79 79) u87 87),(R Z7666 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z5000,Z1780,Z1780⟩,⟨(R u49 Z2505 49),(R Z5770 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u127 (R Z3258 u111 111) 127),(R Z6877 u64 64),(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,Z7076,(R u65 Z65 65)⟩,⟨Z1157,Z4616,Z7797,Z1157⟩,⟨(R Z1992 u70 70),(R Z5275 u79 79),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2679 u120 120),Z6182,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3761,(R Z7425 u94 94),(R (R Z272 u14 14) u22 22)⟩,⟨Z1393,(R (R Z4804 u8 8) u22 22),Z1393,Z1393⟩,⟨Z2177,(R Z5394 u20 20),Z2177,Z2177⟩,⟨Z2863,(R Z6685 u64 64),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z558 107),(R Z4011 u8 8),(R Z7587 u64 64),(R u107 Z558 107)⟩,⟨Z1589,(R (R Z4923 u79 79) u87 87),Z1589,Z1589⟩,⟨(R u109 Z2317 109),(R Z5551 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3090,(R Z6820 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R Z958 u20 20),(R Z4248 u79 79),Z7683,(R Z958 u20 20)⟩,⟨Z1837,Z5030,Z1837,Z1837⟩,⟨Z2522,Z5793,Z2522,Z2522⟩,⟨Z3320,(R Z6932 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,Z7113,(R u65 Z126 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u22 22),Z4704,Z7825,(R (R (R Z1224 u8 8) u20 20) u22 22)⟩,⟨Z2035,(R Z5296 u79 79),Z2035,Z2035⟩,⟨(R u113 Z2725 113),Z6410,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3813,Z7468,(R (R Z350 u79 79) u87 87)⟩,⟨Z1419,(R (R Z4823 u8 8) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2222 43),(R (R Z5423 u22 22) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2958,(R Z6726 u70 70),Z2958,Z2958⟩⟩,⟨⟨(R u80 Z604 80),(R Z4057 u20 20),Z7618,(R u80 Z604 80)⟩,⟨(R u80 Z1659 80),(R Z4945 u20 20),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 Z2357 109),Z5663,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6841,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1020,(R (R Z4314 u22 22) u87 87),(R Z7736 u94 94),Z1020⟩,⟨Z1869,Z5049,Z1869,Z1869⟩,⟨(R u113 Z2554 113),Z5826,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,(R (R Z6970 u64 64) u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R (R Z7003 u70 70) u94 94),(R u65 Z19 65)⟩,⟨Z1040,(R Z4392 u87 87),(R Z7762 u64 64),Z1040⟩,⟨(R u45 Z1905 45),(R (R Z5216 u22 22) u79 79),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2614 113),Z5903,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z3653,Z7160,Z181⟩,⟨(R u90 Z1341 90),(R (R (R Z4768 u8 8) u20 20) u79 79),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2075 u8 8),(R (R Z5331 u20 20) u87 87),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R Z2782 u120 120),Z6494,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,Z3859,(R Z7511 u64 64),Z459⟩,⟨(R u90 Z1454 90),(R Z4870 u8 8),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2247 43),(R Z5471 u22 22),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2991 90),Z6779,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4100,(R Z7652 u94 94),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1749,(R Z4973 u87 87),Z1749,Z1749⟩,⟨(R u80 Z2481 80),Z5755,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3207 u94 94),(R Z6862 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z7030 u64 64) u70 70),(R u1 Z36 1)⟩,⟨(R Z1144 u70 70),Z4568,(R Z7783 u94 94),(R Z1144 u70 70)⟩,⟨Z1962,(R Z5249 u79 79),Z1962,Z1962⟩,⟨(R Z2654 u20 20),(R Z6094 u70 70),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3712,(R Z7260 u94 94),(R u1 Z206 1)⟩,⟨Z1365,(R (R Z4789 u8 8) u20 20),Z1365,Z1365⟩,⟨Z2102,(R (R Z5378 u20 20) u120 120),Z2102,Z2102⟩,⟨Z2841,(R Z6586 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u90 Z505 90),Z3962,Z7561,(R u90 Z505 90)⟩,⟨(R u29 Z1523 29),(R Z4889 u8 8),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨Z2294,(R Z5506 u22 22),Z2294,Z2294⟩,⟨(R u107 Z3045 107),Z6806,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4214 u79 79),Z7670,(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u43 Z1789 43),Z5015,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2509 113),(R Z5775 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6882 u64 64),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3557,Z7083,(R Z87 u70 70)⟩,⟨Z1161,Z4640,Z7803,Z1161⟩,⟨Z1996,(R Z5280 u79 79),Z1996,Z1996⟩,⟨(R u49 Z2687 49),Z6302,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z315,Z3765,Z7431,Z315⟩,⟨Z1398,(R (R Z4808 u8 8) u22 22),Z1398,Z1398⟩,⟨Z2202,(R Z5401 u20 20),Z2202,Z2202⟩,⟨Z2893,Z6694,Z2893,Z2893⟩⟩,⟨⟨Z573,(R Z4020 u8 8),(R Z7599 u94 94),Z573⟩,⟨Z1626,(R Z4930 u79 79),Z1626,Z1626⟩,⟨(R u109 Z2325 109),(R Z5561 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,Z6824,Z3096,Z3096⟩⟩,⟨⟨Z970,(R Z4268 u20 20),(R Z7701 u94 94),Z970⟩,⟨Z1847,Z5034,Z1847,Z1847⟩,⟨(R u49 Z2526 49),Z5800,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,(R Z6941 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3603,Z7122,Z139⟩,⟨Z1239,(R Z4716 u120 120),(R Z7831 u64 64),Z1239⟩,⟨(R Z2046 u111 111),(R (R Z5303 u79 79) u120 120),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2736,Z6426,Z2736,Z2736⟩⟩,⟨⟨Z385,Z3818,Z7475,Z385⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4841 u8 8),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z5429 u22 22) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2970 u26 26),Z6733,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z615,(R Z4068 u87 87),(R Z7626 u64 64),Z615⟩,⟨Z1669,(R Z4949 u20 20),Z1669,Z1669⟩,⟨(R u109 Z2361 109),(R Z5668 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z6845,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨Z1024,(R Z4331 u22 22),Z7742,Z1024⟩,⟨Z1877,(R (R (R Z5193 u20 20) u22 22) u79 79),Z1877,Z1877⟩,⟨(R u113 Z2558 113),(R Z5832 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3376,(R Z6975 u70 70),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R (R Z7008 u64 64) u70 70) u94 94),(R u65 Z23 65)⟩,⟨Z1078,(R Z4412 u87 87),(R Z7770 u94 94),Z1078⟩,⟨(R u109 Z1930 109),(R (R Z5220 u22 22) u79 79),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z5990,Z2628,Z2628⟩⟩,⟨⟨Z187,Z3672,(R Z7166 u64 64),Z187⟩,⟨(R u90 Z1348 90),(R (R Z4774 u8 8) u79 79),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2080,(R (R Z5335 u20 20) u87 87),Z2080,Z2080⟩,⟨(R Z2786 u120 120),Z6522,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3864,(R Z7533 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1464,(R Z4874 u8 8),Z1464,Z1464⟩,⟨(R u43 Z2251 43),(R (R Z5484 u22 22) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3002 43),Z6785,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4112,(R Z7656 u94 94),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1768,(R Z4977 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2492 49),Z5759,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u127 Z3239 127),(R Z6868 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R (R Z7035 u64 64) u70 70),(R u1 Z40 1)⟩,⟨Z1149,(R Z4576 u120 120),(R Z7788 u94 94),Z1149⟩,⟨Z1969,(R Z5256 u79 79),Z1969,Z1969⟩,⟨Z2668,Z6122,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7278,(R u65 Z233 65)⟩,⟨Z1371,(R (R Z4793 u8 8) u20 20),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5383 u20 20),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R (R Z6598 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),(R Z3976 u8 8),(R Z7569 u94 94),(R u43 Z522 43)⟩,⟨(R u29 Z1574 29),(R (R Z4894 u8 8) u120 120),(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u45 Z2301 45),(R Z5542 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3067,Z6810,Z3067,Z3067⟩⟩,⟨⟨Z921,(R Z4228 u79 79),Z7675,Z921⟩,⟨Z1807,Z5019,Z1807,Z1807⟩,⟨(R u113 Z2513 113),Z5780,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u127 Z3296 127),(R Z6894 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R Z7094 u64 64),(R u1 Z92 1)⟩,⟨Z1165,Z4668,Z7809,Z1165⟩,⟨Z2018,(R Z5286 u79 79),Z2018,Z2018⟩,⟨(R u49 Z2700 49),Z6350,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3774,(R Z7455 u94 94),(R Z322 u8 8)⟩,⟨Z1404,(R (R Z4814 u8 8) u87 87),Z1404,Z1404⟩,⟨Z2206,(R (R Z5408 u20 20) u120 120),Z2206,Z2206⟩,⟨(R u113 Z2928 113),(R Z6716 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4034 u8 8) u120 120),(R (R Z7604 u64 64) u94 94),(R Z588 u16 16)⟩,⟨(R Z1646 u16 16),(R Z4934 u79 79),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2329,(R Z5572 u87 87),Z2329,Z2329⟩,⟨Z3101,(R Z6828 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R Z984 u87 87),(R Z4276 u20 20),Z7709,(R Z984 u87 87)⟩,⟨Z1853,Z5039,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z5809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R (R Z6950 u70 70) u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3616,(R Z7138 u94 94),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z4736 u8 8) u22 22),(R Z7836 u64 64),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2050,(R (R Z5308 u79 79) u120 120),Z2050,Z2050⟩,⟨(R Z2756 u22 22),Z6442,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z389,Z3829,(R Z7482 u64 64),Z389⟩,⟨(R u90 Z1441 90),(R Z4846 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2232 107),(R Z5448 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,Z6741,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4082,Z7635,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1678,(R Z4956 u22 22),Z1678,Z1678⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5682,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3179 u64 64),(R Z6849 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,(R Z4340 u22 22),(R Z7747 u64 64),Z1028⟩,⟨Z1881,(R (R Z5199 u20 20) u79 79),Z1881,Z1881⟩,⟨(R u49 Z2578 49),Z5844,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R Z6979 u70 70),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,(R Z6994 u70 70),(R u1 Z4 1)⟩,⟨Z1033,(R Z4358 u22 22),(R Z7753 u64 64),Z1033⟩,⟨Z1887,(R (R Z5205 u20 20) u79 79),Z1887,Z1887⟩,⟨(R u49 Z2591 49),Z5855,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3632,Z7146,(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1283 90),(R Z4743 u8 8),(R Z7845 u64 64),(R u90 Z1283 90)⟩,⟨Z2057,(R (R Z5319 u20 20) u22 22),Z2057,Z2057⟩,⟨Z2769,Z6462,Z2769,Z2769⟩⟩,⟨⟨(R Z402 u70 70),Z3843,(R Z7500 u64 64),(R Z402 u70 70)⟩,⟨Z1447,(R Z4862 u8 8),Z1447,Z1447⟩,⟨(R u107 Z2240 107),(R Z5464 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,Z6751,Z2983,Z2983⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4091,(R Z7642 u64 64),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4961 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R Z5694 u120 120),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3184 u64 64),(R Z6854 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7016 u70 70),(R u65 Z28 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z4496,(R Z7776 u94 94),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1949,(R (R Z5228 u79 79) u87 87),Z1949,Z1949⟩,⟨Z2640,Z6007,Z2640,Z2640⟩⟩,⟨⟨Z192,Z3684,Z7222,Z192⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4779 u8 8) u79 79),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2090,(R Z5358 u20 20),Z2090,Z2090⟩,⟨Z2797,Z6554,Z2797,Z2797⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3875,Z7541,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u29 Z1473 29),(R Z4880 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2272 107),(R (R Z5495 u22 22) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z6792 u64 64),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4192 u20 20) u79 79),Z7662,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,Z4996,Z1775,Z1775⟩,⟨(R u49 Z2499 49),Z5766,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u127 Z3250 127),(R Z6873 u64 64),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z7070,(R u1 Z45 1)⟩,⟨Z1154,Z4604,(R (R Z7793 u64 64) u94 94),Z1154⟩,⟨Z1986,(R Z5272 u79 79),Z1986,Z1986⟩,⟨(R Z2676 u120 120),Z6147,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3758,Z7404,(R (R Z269 u8 8) u14 14)⟩,⟨Z1388,(R (R (R Z4799 u8 8) u22 22) u87 87),Z1388,Z1388⟩,⟨Z2174,(R Z5391 u20 20),Z2174,Z2174⟩,⟨Z2859,Z6637,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),(R Z4004 u8 8),Z7580,(R u107 Z547 107)⟩,⟨(R u29 Z1583 29),(R Z4901 u8 8),(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2314 109),(R (R Z5547 u87 87) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3078 u64 64),(R Z6817 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z932,(R (R Z4240 u79 79) u120 120),Z7680,Z932⟩,⟨(R u107 Z1828 107),(R Z5025 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),Z5790,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3317,(R Z6910 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R Z7109 u94 94),(R u65 Z117 65)⟩,⟨Z1210,(R Z4696 u120 120),Z7820,Z1210⟩,⟨Z2028,(R Z5293 u79 79),Z2028,Z2028⟩,⟨(R u113 Z2718 113),Z6386,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,Z3799,Z7462,Z333⟩,⟨Z1411,(R (R Z4820 u8 8) u87 87),Z1411,Z1411⟩,⟨(R u43 Z2216 43),(R Z5415 u20 20),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2947,(R Z6723 u70 70),Z2947,Z2947⟩⟩,⟨⟨(R u80 Z597 80),(R Z4044 u8 8),(R Z7611 u64 64),(R u80 Z597 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4942 u20 20),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2335 45),(R (R Z5581 u87 87) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3111 45),Z6836,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1017,(R Z4304 u20 20),(R Z7733 u94 94),Z1017⟩,⟨Z1863,Z5045,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z5823,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,(R Z6964 u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,(R (R Z7000 u64 64) u70 70),(R u1 Z12 1)⟩,⟨Z1037,(R Z4383 u87 87),Z7757,Z1037⟩,⟨(R u45 Z1892 45),(R (R Z5212 u22 22) u79 79),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z5864 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,Z3639,(R Z7157 u64 64),Z176⟩,⟨(R u90 Z1335 90),(R (R Z4747 u8 8) u120 120),(R Z7851 u64 64),(R u90 Z1335 90)⟩,⟨Z2066,(R (R Z5324 u20 20) u22 22),Z2066,Z2066⟩,⟨Z2779,Z6478,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7506,(R u65 Z434 65)⟩,⟨(R u90 Z1451 90),(R Z4866 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2244 43),(R Z5468 u22 22),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2988 90),Z6757,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4097,Z7647,(R Z749 u16 16)⟩,⟨Z1744,(R Z4969 u87 87),Z1744,Z1744⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5703 u120 120),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,Z6858,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z7024 u70 70),(R u65 Z32 65)⟩,⟨Z1134,Z4560,(R Z7780 u94 94),Z1134⟩,⟨Z1959,(R (R Z5232 u79 79) u87 87),Z1959,Z1959⟩,⟨(R Z2651 u20 20),(R Z6062 u70 70),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3694,(R Z7237 u64 64),(R u1 Z199 1)⟩,⟨Z1361,(R (R (R Z4784 u8 8) u20 20) u22 22),Z1361,Z1361⟩,⟨(R Z2099 u120 120),(R Z5375 u20 20),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u127 Z2827 127),(R Z6574 u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3879,(R Z7551 u64 64),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u29 Z1489 29),(R (R Z4885 u8 8) u120 120),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2276 107),(R Z5500 u22 22),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3041 107),Z6798,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4200 u79 79) u87 87),Z7667,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,Z5012,Z1781,Z1781⟩,⟨(R u113 Z2506 113),Z5771,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u127 (R Z3260 u111 111) 127),Z6878,(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3551,Z7078,(R u65 Z69 65)⟩,⟨Z1158,Z4628,Z7798,Z1158⟩,⟨(R Z1993 u70 70),(R Z5277 u79 79),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2680 u120 120),(R Z6198 u94 94),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3762,Z7427,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1394,(R (R Z4805 u8 8) u22 22),Z1394,Z1394⟩,⟨Z2178,(R Z5395 u20 20),Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R Z6686 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4012 u8 8),Z7589,(R Z559 u79 79)⟩,⟨(R u127 Z1605 127),(R Z4927 u79 79),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2322 109),(R Z5553 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3091,Z6821,Z3091,Z3091⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4258 u20 20) u87 87),(R Z7684 u64 64),(R Z959 u20 20)⟩,⟨Z1840,Z5031,Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z5797,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R Z6934 u70 70),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3599,Z7114,(R u65 Z127 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4710 u120 120),(R Z7826 u64 64),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2038,(R Z5298 u79 79),Z2038,Z2038⟩,⟨(R u113 Z2726 113),(R Z6414 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z3814,Z7471,(R (R Z351 u79 79) u87 87)⟩,⟨Z1420,(R (R Z4824 u8 8) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R (R Z5425 u22 22) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2960,(R Z6727 u70 70),Z2960,Z2960⟩⟩,⟨⟨(R u80 Z608 80),(R Z4059 u20 20),Z7619,(R u80 Z608 80)⟩,⟨Z1660,(R Z4946 u20 20),Z1660,Z1660⟩,⟨(R u109 Z2358 109),Z5665,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z6842,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩,⟨⟨Z1021,(R Z4322 u22 22),(R Z7737 u94 94),Z1021⟩,⟨Z1873,(R Z5051 u120 120),Z1873,Z1873⟩,⟨(R u113 Z2555 113),(R Z5828 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R Z6972 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7004 u70 70) u94 94),(R u65 Z20 65)⟩,⟨Z1041,(R Z4400 u87 87),(R Z7765 u64 64),Z1041⟩,⟨(R u109 Z1918 109),(R (R Z5217 u22 22) u79 79),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z5978,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,Z3654,Z7161,Z182⟩,⟨(R u90 Z1342 90),(R (R (R Z4769 u8 8) u22 22) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2076,(R (R Z5332 u20 20) u87 87),Z2076,Z2076⟩,⟨(R Z2783 u120 120),Z6502,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z463,Z3860,(R Z7513 u94 94),Z463⟩,⟨(R u90 Z1455 90),(R Z4871 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2248 43),(R (R Z5477 u22 22) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2992 90),Z6781,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4102,(R Z7653 u94 94),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1754,(R Z4974 u87 87),Z1754,Z1754⟩,⟨(R Z2482 u111 111),Z5756,(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨(R Z3208 u94 94),Z6863,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7031 u70 70),(R u1 Z37 1)⟩,⟨(R (R Z1145 u70 70) u94 94),Z4570,(R Z7784 u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1964,(R Z5253 u79 79),Z1964,Z1964⟩,⟨Z2662,(R (R Z6098 u64 64) u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z207 1),Z3713,(R Z7261 u94 94),(R u1 Z207 1)⟩,⟨Z1367,(R (R Z4790 u8 8) u20 20),Z1367,Z1367⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5379 u20 20),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,(R Z6590 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z3973 u8 8),(R Z7563 u64 64),Z512⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R Z4890 u8 8) u120 120),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2298 45),(R Z5522 u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,Z6807,Z3052,Z3052⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4216 u79 79),(R Z7672 u64 64),(R (R Z906 u20 20) u22 22)⟩,⟨(R u43 Z1792 43),Z5016,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2510 113),Z5776,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u127 Z3291 127),(R Z6886 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7086 u94 94),Z88⟩,⟨Z1162,Z4644,Z7804,Z1162⟩,⟨Z2006,(R (R Z5281 u79 79) u120 120),Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R Z6314 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z318,Z3769,(R Z7433 u64 64),Z318⟩,⟨Z1399,(R (R (R Z4809 u8 8) u22 22) u120 120),Z1399,Z1399⟩,⟨Z2203,(R Z5403 u20 20),Z2203,Z2203⟩,⟨(R u49 Z2895 49),(R Z6698 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R Z4024 u8 8),(R Z7600 u94 94),Z579⟩,⟨Z1627,(R Z4931 u79 79),Z1627,Z1627⟩,⟨(R u109 Z2326 109),(R Z5564 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,Z6825,Z3097,Z3097⟩⟩,⟨⟨Z971,(R Z4273 u20 20),(R (R Z7704 u64 64) u94 94),Z971⟩,⟨Z1849,Z5036,Z1849,Z1849⟩,⟨(R u49 Z2527 49),Z5802,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R Z6942 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3613,Z7130,Z141⟩,⟨Z1241,Z4724,Z7833,Z1241⟩,⟨(R Z2047 u111 111),(R Z5304 u79 79),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2737,Z6430,Z2737,Z2737⟩⟩,⟨⟨Z386,Z3823,Z7476,Z386⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4843 u8 8),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u107 Z2228 107),(R Z5444 u22 22),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2971 u26 26),Z6735,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z618,Z4073,(R Z7629 u64 64),Z618⟩,⟨(R u80 Z1670 80),(R Z4950 u20 20),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5672,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z6846,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨Z1025,(R Z4332 u22 22),Z7743,Z1025⟩,⟨Z1878,(R (R (R Z5194 u20 20) u79 79) u87 87),Z1878,Z1878⟩,⟨Z2575,(R Z5833 u120 120),Z2575,Z2575⟩,⟨Z3378,(R Z6976 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R Z7009 u70 70),(R u65 Z24 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z4416 u87 87),(R Z7771 u94 94),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1931 109),(R (R Z5223 u79 79) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2633,Z5991,Z2633,Z2633⟩⟩,⟨⟨Z188,Z3675,Z7167,Z188⟩,⟨(R u90 Z1349 90),(R (R Z4775 u8 8) u79 79),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2082,(R (R (R Z5336 u20 20) u87 87) u120 120),Z2082,Z2082⟩,⟨Z2787,Z6526,Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3866,(R Z7534 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u29 Z1467 29),(R Z4876 u8 8),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2252 43),(R Z5485 u22 22),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3007 43),Z6786,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u80 (R Z828 u79 79) 80),Z4114,(R Z7657 u94 94),(R u80 (R Z828 u79 79) 80)⟩,⟨Z1769,Z4992,Z1769,Z1769⟩,⟨(R u49 Z2494 49),Z5762,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u127 Z3241 127),Z6869,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R (R Z7036 u64 64) u70 70),(R u1 Z41 1)⟩,⟨Z1150,Z4580,(R Z7789 u94 94),Z1150⟩,⟨Z1972,(R Z5268 u79 79),Z1972,Z1972⟩,⟨Z2669,Z6126,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7280,(R u65 Z237 65)⟩,⟨Z1383,(R (R Z4794 u8 8) u20 20),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5385 u20 20),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R (R Z6599 u64 64) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z3982 u8 8) u79 79),Z7571,(R u43 Z525 43)⟩,⟨(R u29 Z1575 29),(R Z4895 u8 8),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2309 45),(R Z5543 u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),Z6811,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(R Z4232 u79 79),Z7676,(R u90 Z923 90)⟩,⟨(R u107 Z1815 107),Z5021,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),Z5781,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u127 Z3297 127),(R Z6895 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,Z7095,(R u1 Z100 1)⟩,⟨Z1166,Z4676,(R Z7811 u64 64),Z1166⟩,⟨Z2020,(R Z5287 u79 79),Z2020,Z2020⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3793,(R Z7456 u94 94),(R Z323 u8 8)⟩,⟨Z1407,(R (R Z4816 u8 8) u87 87),Z1407,Z1407⟩,⟨(R u43 Z2210 43),(R Z5409 u20 20),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2930 113),(R Z6718 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4036 u8 8) u120 120),Z7605,(R Z590 u16 16)⟩,⟨(R Z1647 u64 64),(R Z4935 u79 79),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u45 Z2330 45),(R (R Z5573 u87 87) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3102,Z6829,Z3102,Z3102⟩⟩,⟨⟨(R Z985 u87 87),(R Z4280 u20 20),(R Z7711 u64 64),(R Z985 u87 87)⟩,⟨Z1856,Z5040,Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z5811 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R Z6951 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3617,(R Z7140 u94 94),(R Z163 u8 8)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4737 u8 8) u87 87),Z7837,(R (R Z1251 u87 87) u120 120)⟩,⟨Z2051,(R (R (R Z5313 u20 20) u22 22) u87 87),Z2051,Z2051⟩,⟨(R Z2757 u22 22),(R Z6446 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u80 Z396 80),Z3830,Z7483,(R u80 Z396 80)⟩,⟨(R u90 Z1442 90),(R Z4847 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2233 107),(R Z5449 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2976 90),Z6742,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4084,Z7636,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4957 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5683 u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3180 u64 64),(R Z6850 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1029,(R Z4352 u22 22),Z7748,Z1029⟩,⟨Z1882,(R (R Z5200 u20 20) u79 79),Z1882,Z1882⟩,⟨(R u49 Z2579 49),Z5845,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R Z6980 u70 70),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z6995 u70 70),(R u1 Z8 1)⟩,⟨Z1034,(R Z4359 u22 22),Z7754,Z1034⟩,⟨Z1888,(R (R Z5206 u20 20) u79 79),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R Z5858 u120 120),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z173,Z3633,(R Z7151 u64 64),Z173⟩,⟨(R u90 Z1284 90),(R Z4744 u8 8),(R Z7847 u64 64),(R u90 Z1284 90)⟩,⟨Z2060,(R (R Z5321 u20 20) u22 22),Z2060,Z2060⟩,⟨Z2770,Z6466,Z2770,Z2770⟩⟩,⟨⟨Z406,Z3845,(R Z7503 u94 94),Z406⟩,⟨Z1448,(R Z4863 u8 8),Z1448,Z1448⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z5465 u22 22),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2984,Z6752,Z2984,Z2984⟩⟩,⟨⟨(R Z746 u16 16),Z4092,Z7644,(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z4962 u22 22) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),(R Z5698 u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3186,(R (R Z6855 u64 64) u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R Z7019 u70 70),(R u65 Z29 65)⟩,⟨Z1122,Z4504,(R Z7777 u94 94),Z1122⟩,⟨Z1950,(R (R Z5229 u79 79) u87 87),Z1950,Z1950⟩,⟨Z2642,(R Z6050 u70 70),Z2642,Z2642⟩⟩,⟨⟨Z193,Z3686,Z7231,Z193⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R Z4780 u8 8) u79 79) u120 120),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2093,(R Z5360 u20 20),Z2093,Z2093⟩,⟨(R Z2809 u63 63),Z6558,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u78 Z498 78),Z3876,Z7543,(R u78 Z498 78)⟩,⟨(R u29 Z1474 29),(R Z4881 u8 8),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2273 107),(R Z5496 u22 22),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3033 107),Z6793,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4194 u22 22) u79 79),Z7663,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,Z4997,Z1778,Z1778⟩,⟨(R u49 Z2500 49),Z5768,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u127 Z3252 127),Z6874,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7074,(R u65 Z63 65)⟩,⟨Z1155,(R Z4608 u120 120),(R (R Z7795 u64 64) u94 94),Z1155⟩,⟨Z1990,(R (R Z5273 u79 79) u120 120),Z1990,Z1990⟩,⟨(R Z2677 u120 120),Z6154,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3759,Z7405,(R (R Z270 u8 8) u22 22)⟩,⟨Z1391,(R (R Z4801 u8 8) u22 22),Z1391,Z1391⟩,⟨Z2175,(R Z5392 u20 20),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z6646,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4009 u8 8),Z7583,(R u107 Z548 107)⟩,⟨(R u29 Z1584 29),(R (R Z4921 u20 20) u79 79),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2315 109),(R Z5548 u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3083,Z6818,Z3083,Z3083⟩⟩,⟨⟨Z936,(R Z4242 u79 79),(R Z7681 u64 64),Z936⟩,⟨(R u107 Z1830 107),Z5026,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2519 113),Z5791,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3318,(R Z6912 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z7111,(R u65 Z118 65)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u22 22),Z4698,(R Z7822 u64 64),(R (R (R Z1222 u8 8) u20 20) u22 22)⟩,⟨Z2029,(R (R Z5294 u79 79) u120 120),Z2029,Z2029⟩,⟨(R u113 Z2719 113),Z6402,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z3800,Z7463,(R (R Z347 u79 79) u87 87)⟩,⟨Z1412,(R (R Z4821 u8 8) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2217 43),(R (R Z5421 u22 22) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2949,(R Z6724 u70 70),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z602 80),(R Z4054 u79 79),Z7612,(R u80 Z602 80)⟩,⟨Z1656,(R Z4943 u20 20),Z1656,Z1656⟩,⟨(R u45 Z2337 45),(R (R Z5582 u87 87) u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6839 u94 94),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1018,(R Z4306 u20 20),(R Z7734 u94 94),Z1018⟩,⟨Z1866,(R Z5047 u120 120),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z5824 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,(R Z6965 u70 70),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3434,(R (R Z7001 u70 70) u94 94),(R u1 Z14 1)⟩,⟨Z1038,(R Z4384 u87 87),(R Z7758 u64 64),Z1038⟩,⟨(R u45 Z1898 45),(R (R Z5213 u22 22) u79 79),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2612 113),Z5866,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z179,Z3641,Z7158,Z179⟩,⟨(R u90 Z1336 90),(R Z4748 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2072 u8 8),(R (R Z5325 u20 20) u22 22),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2780,Z6486,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z3855,Z7508,(R u65 Z440 65)⟩,⟨(R u90 Z1452 90),(R Z4868 u8 8),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u43 Z2245 43),(R (R Z5469 u22 22) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,Z6758,Z2989,Z2989⟩⟩,⟨⟨Z750,Z4098,Z7649,Z750⟩,⟨Z1745,(R Z4970 u87 87),Z1745,Z1745⟩,⟨(R u80 Z2479 80),Z5753,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3205,Z6860,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z7026 u64 64) u70 70),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u94 94),Z4564,(R (R Z7781 u64 64) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1960,(R (R Z5233 u79 79) u87 87),Z1960,Z1960⟩,⟨(R Z2652 u20 20),(R (R Z6066 u70 70) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R Z7258 u94 94),(R u1 Z200 1)⟩,⟨Z1362,(R (R (R Z4785 u8 8) u20 20) u87 87),Z1362,Z1362⟩,⟨(R Z2100 u120 120),(R Z5376 u20 20),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u127 Z2830 127),(R Z6578 u94 94),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u78 Z503 78),Z3881,(R Z7556 u64 64),(R u78 Z503 78)⟩,⟨(R u29 Z1490 29),(R Z4886 u8 8),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2277 107),(R Z5501 u22 22),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 (R u107 Z3042 107) 127),Z6800,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z883,(R Z4206 u79 79),Z7668,Z883⟩,⟨Z1782,Z5013,Z1782,Z1782⟩,⟨(R u113 Z2507 113),Z5772,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z6880 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,Z7079,(R u65 Z70 65)⟩,⟨Z1159,Z4632,Z7800,Z1159⟩,⟨(R Z1994 u70 70),(R Z5278 u79 79),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2681,Z6209,Z2681,Z2681⟩⟩,⟨⟨Z300,Z3763,Z7428,Z300⟩,⟨Z1395,(R (R Z4806 u8 8) u22 22),Z1395,Z1395⟩,⟨Z2195,(R Z5397 u20 20),Z2195,Z2195⟩,⟨(R Z2865 u64 64),Z6690,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z565,(R Z4016 u8 8),(R Z7597 u94 94),Z565⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R Z4928 u79 79),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2323 109),(R Z5556 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,Z6822,Z3093,Z3093⟩⟩,⟨⟨(R Z960 u20 20),(R Z4265 u20 20),(R Z7686 u64 64),(R Z960 u20 20)⟩,⟨Z1841,(R Z5032 u120 120),Z1841,Z1841⟩,⟨(R u49 Z2524 49),(R Z5798 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,(R Z6939 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,Z7115,(R u65 Z128 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u22 22),(R Z4712 u120 120),Z7828,(R (R (R Z1227 u8 8) u20 20) u22 22)⟩,⟨(R Z2043 u111 111),(R (R Z5299 u79 79) u120 120),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2731,Z6418,Z2731,Z2731⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3816,(R Z7473 u64 64),(R (R Z352 u79 79) u87 87)⟩,⟨Z1423,(R Z4839 u8 8),Z1423,Z1423⟩,⟨(R u43 Z2224 43),(R (R Z5426 u22 22) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,(R Z6728 u70 70),Z2963,Z2963⟩⟩,⟨⟨(R u80 Z609 80),(R Z4062 u22 22),(R Z7622 u64 64),(R u80 Z609 80)⟩,⟨(R u80 Z1661 80),(R Z4947 u20 20),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5666,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3137 109),Z6843,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1022,(R Z4329 u22 22),(R (R Z7740 u64 64) u94 94),Z1022⟩,⟨Z1875,(R Z5052 u120 120),Z1875,Z1875⟩,⟨(R u113 Z2556 113),Z5829,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R (R Z6973 u70 70) u94 94),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R Z7005 u70 70) u94 94),(R u65 Z21 65)⟩,⟨Z1042,(R Z4404 u87 87),(R Z7767 u64 64),Z1042⟩,⟨(R u109 Z1924 109),(R (R (R Z5218 u22 22) u79 79) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z5986,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z185,Z3656,(R Z7162 u64 64),Z185⟩,⟨(R u90 Z1343 90),(R (R (R Z4770 u8 8) u79 79) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2077,(R (R Z5333 u20 20) u87 87),Z2077,Z2077⟩,⟨(R Z2784 u120 120),Z6506,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z474,Z3861,Z7528,Z474⟩,⟨Z1457,(R (R Z4872 u8 8) u120 120),Z1457,Z1457⟩,⟨(R u43 Z2249 43),(R Z5478 u22 22),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2993,Z6783,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4104,(R Z7654 u94 94),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1755,(R (R Z4975 u87 87) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R Z5757 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3209 u94 94),Z6864,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7032 u70 70),(R u1 Z38 1)⟩,⟨(R (R Z1146 u70 70) u94 94),Z4572,(R (R Z7786 u64 64) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1966,(R (R Z5254 u79 79) u120 120),Z1966,Z1966⟩,⟨Z2663,Z6114,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R (R Z7264 u64 64) u94 94),(R u65 Z231 65)⟩,⟨Z1368,(R (R Z4791 u8 8) u20 20),Z1368,Z1368⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5380 u20 20),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,(R Z6594 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u43 Z519 43),(R Z3974 u8 8),(R Z7565 u64 64),(R u43 Z519 43)⟩,⟨Z1572,(R Z4891 u8 8),Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R Z5526 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z6808,Z3054,Z3054⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4220 u79 79),Z7673,(R (R Z908 u22 22) u26 26)⟩,⟨(R u43 Z1793 43),(R Z5017 u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2511 113),Z5777,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u127 Z3293 127),(R Z6887 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,Z7089,(R u1 Z89 1)⟩,⟨Z1163,Z4656,Z7805,Z1163⟩,⟨Z2015,(R Z5282 u79 79),Z2015,Z2015⟩,⟨(R u49 Z2694 49),Z6318,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z320,Z3771,Z7447,Z320⟩,⟨Z1401,(R (R Z4810 u8 8) u22 22),Z1401,Z1401⟩,⟨Z2204,(R (R Z5404 u20 20) u120 120),Z2204,Z2204⟩,⟨(R u49 Z2902 49),(R Z6710 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z585,(R Z4030 u8 8),(R Z7601 u94 94),Z585⟩,⟨Z1630,(R Z4932 u79 79),Z1630,Z1630⟩,⟨(R u109 Z2327 109),(R Z5567 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3099,Z6826,Z3099,Z3099⟩⟩,⟨⟨Z982,(R Z4274 u20 20),Z7706,Z982⟩,⟨Z1850,Z5037,Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z5805,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,(R Z6943 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z150,Z3614,(R Z7136 u64 64),Z150⟩,⟨Z1244,(R (R Z4734 u8 8) u79 79),Z7834,Z1244⟩,⟨(R Z2048 u111 111),(R Z5305 u79 79),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2745,Z6434,Z2745,Z2745⟩⟩,⟨⟨(R u80 Z387 80),Z3825,Z7477,(R u80 Z387 80)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z4844 u8 8),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2229 107),(R Z5445 u22 22),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2972 u26 26),Z6736,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4075,Z7633,(R u45 Z631 45)⟩,⟨(R u80 Z1671 80),(R (R Z4952 u22 22) u87 87),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 Z2363 109),Z5677,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z6847 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z1026,(R Z4336 u22 22),Z7744,Z1026⟩,⟨Z1879,(R (R Z5196 u20 20) u79 79),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z5835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3380,(R Z6977 u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7010 u70 70),(R u65 Z25 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z4474,(R Z7772 u94 94),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1939,(R (R Z5225 u79 79) u87 87),Z1939,Z1939⟩,⟨Z2634,(R Z5994 u94 94),Z2634,Z2634⟩⟩,⟨⟨Z189,Z3677,(R Z7169 u64 64),Z189⟩,⟨(R u90 Z1353 90),(R (R Z4776 u8 8) u79 79),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2084,(R (R Z5338 u20 20) u87 87),Z2084,Z2084⟩,⟨Z2790,(R Z6534 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3868,(R Z7535 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u29 Z1468 29),(R Z4877 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u107 Z2269 107),(R (R Z5490 u22 22) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3009 43),Z6787,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4116,(R (R Z7659 u64 64) u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z4993,Z1770,Z1770⟩,⟨(R u49 Z2495 49),Z5763,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u127 Z3242 127),Z6870,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7047,(R u1 Z42 1)⟩,⟨Z1151,Z4584,(R (R Z7790 u64 64) u94 94),Z1151⟩,⟨Z1975,(R Z5269 u79 79),Z1975,Z1975⟩,⟨Z2670,Z6130,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7281,(R u65 Z239 65)⟩,⟨Z1384,(R (R (R Z4795 u8 8) u20 20) u120 120),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5386 u20 20) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6606,Z2852,Z2852⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z3984 u8 8) u79 79),Z7572,(R u43 Z530 43)⟩,⟨Z1577,(R Z4896 u8 8),Z1577,Z1577⟩,⟨(R u45 Z2310 45),(R Z5544 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),Z6812,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(R Z4234 u79 79),(R Z7677 u64 64),(R u90 Z924 90)⟩,⟨(R u107 Z1818 107),Z5022,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R Z5783 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u127 Z3300 127),(R Z6896 u70 70),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3582,(R Z7098 u94 94),(R u1 Z102 1)⟩,⟨Z1167,(R Z4680 u120 120),(R Z7814 u64 64),Z1167⟩,⟨Z2021,(R (R Z5288 u79 79) u120 120),Z2021,Z2021⟩,⟨(R u113 Z2712 113),Z6362,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3794,(R Z7457 u94 94),(R Z324 u8 8)⟩,⟨Z1408,(R (R Z4817 u8 8) u87 87),Z1408,Z1408⟩,⟨(R u43 Z2212 43),(R Z5410 u20 20),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z6719 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4038 u8 8),Z7606,(R u80 Z592 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z4937 u20 20) u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z5575 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3103,(R Z6830 u94 94),Z3103,Z3103⟩⟩,⟨⟨Z986,(R Z4292 u20 20),(R Z7722 u64 64),Z986⟩,⟨Z1858,Z5042,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z5812 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z6955 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3618,(R Z7141 u94 94),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z4739 u8 8),(R Z7839 u64 64),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2052,(R (R Z5315 u20 20) u22 22),Z2052,Z2052⟩,⟨(R Z2759 u22 22),Z6450,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u80 Z397 80),Z3831,(R Z7487 u64 64),(R u80 Z397 80)⟩,⟨(R u90 Z1443 90),(R Z4859 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2234 107),(R (R Z5450 u22 22) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2978,Z6744,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4086,Z7637,(R u109 (R u78 Z653 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z4958 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5685,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3181 u64 64),(R Z6851 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1030,(R (R Z4354 u22 22) u120 120),Z7750,Z1030⟩,⟨Z1884,(R (R Z5202 u20 20) u79 79),Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R Z5847 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3388,(R (R Z6981 u64 64) u70 70),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R Z6997 u70 70),(R u1 Z9 1)⟩,⟨Z1035,(R Z4360 u22 22),Z7755,Z1035⟩,⟨Z1889,(R (R (R Z5208 u22 22) u79 79) u87 87),Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z5860,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z174,Z3635,Z7152,Z174⟩,⟨Z1296,(R Z4745 u8 8),(R Z7848 u64 64),Z1296⟩,⟨Z2061,(R (R Z5322 u20 20) u22 22),Z2061,Z2061⟩,⟨Z2777,Z6469,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7504,(R u1 Z414 1)⟩,⟨Z1449,(R (R Z4864 u8 8) u120 120),Z1449,Z1449⟩,⟨Z2242,(R Z5466 u22 22),Z2242,Z2242⟩,⟨(R u90 Z2985 90),(R Z6755 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R Z747 u16 16),Z4094,Z7645,(R Z747 u16 16)⟩,⟨Z1731,(R Z4963 u22 22),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z5699,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3189,Z6856,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R Z7021 u64 64) u70 70),(R u65 Z30 65)⟩,⟨Z1125,Z4554,(R Z7778 u94 94),Z1125⟩,⟨Z1955,(R (R Z5230 u79 79) u87 87),Z1955,Z1955⟩,⟨Z2645,(R Z6054 u70 70),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3688,Z7232,Z194⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4781 u8 8) u79 79),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R Z2096 u120 120),(R Z5361 u20 20),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2810,Z6562,Z2810,Z2810⟩⟩,⟨⟨(R u90 Z499 90),Z3877,(R Z7545 u64 64),(R u90 Z499 90)⟩,⟨(R u29 Z1475 29),(R Z4883 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2274 107),(R Z5497 u22 22),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3035 107),Z6794,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4196 u22 22) u79 79),Z7664,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R Z4998 u120 120),Z1779,Z1779⟩,⟨(R u49 Z2502 49),Z5769,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u127 Z3255 127),Z6875,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7075,(R u65 Z64 65)⟩,⟨Z1156,Z4612,(R (R Z7796 u64 64) u94 94),Z1156⟩,⟨(R Z1991 u70 70),(R Z5274 u79 79),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2678,(R Z6166 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3760,(R Z7410 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1392,(R (R Z4803 u8 8) u22 22),Z1392,Z1392⟩,⟨Z2176,(R (R Z5393 u20 20) u120 120),Z2176,Z2176⟩,⟨(R Z2862 u64 64),(R Z6650 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4010 u8 8),Z7584,(R u107 Z554 107)⟩,⟨(R u29 Z1586 29),(R (R Z4922 u22 22) u79 79),(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2316 109),(R Z5549 u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3089,Z6819,Z3089,Z3089⟩⟩,⟨⟨(R Z957 u20 20),(R Z4244 u79 79),Z7682,(R Z957 u20 20)⟩,⟨Z1833,Z5027,Z1833,Z1833⟩,⟨(R u113 Z2521 113),(R Z5792 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3319,(R (R Z6916 u64 64) u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z7112,(R u65 Z125 65)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4700,Z7824,(R (R Z1223 u20 20) u22 22)⟩,⟨Z2032,(R Z5295 u79 79),Z2032,Z2032⟩,⟨(R u113 Z2720 113),Z6406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3810,(R Z7467 u64 64),(R Z349 u87 87)⟩,⟨Z1413,(R (R (R Z4822 u8 8) u87 87) u120 120),Z1413,Z1413⟩,⟨(R u43 Z2218 43),(R (R Z5422 u22 22) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2952,(R Z6725 u70 70),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z603 80),(R Z4056 u79 79),Z7613,(R u80 Z603 80)⟩,⟨(R u80 Z1657 80),(R Z4944 u20 20),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2356 109),(R Z5584 u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6840,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1019,(R Z4308 u20 20),(R Z7735 u94 94),Z1019⟩,⟨Z1867,Z5048,Z1867,Z1867⟩,⟨(R u113 Z2553 113),Z5825,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,(R Z6966 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R (R Z7002 u70 70) u94 94),(R u1 Z18 1)⟩,⟨Z1039,(R Z4388 u87 87),Z7760,Z1039⟩,⟨(R u45 Z1899 45),(R (R Z5214 u22 22) u79 79),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2613 113),(R Z5869 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z3642,Z7159,Z180⟩,⟨(R u90 Z1337 90),(R Z4749 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2074 u8 8),(R (R Z5330 u20 20) u87 87),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2781 u120 120),(R Z6490 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z455,Z3858,Z7509,Z455⟩,⟨(R u90 Z1453 90),(R Z4869 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u43 Z2246 43),(R Z5470 u22 22),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2990 90),Z6761,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4099,(R Z7651 u64 64),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1748,(R Z4971 u87 87),Z1748,Z1748⟩,⟨(R u80 Z2480 80),Z5754,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3206 u94 94),Z6861,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7029 u70 70),Z35⟩,⟨(R Z1143 u94 94),Z4566,(R Z7782 u94 94),(R Z1143 u94 94)⟩,⟨Z1961,(R Z5248 u79 79),Z1961,Z1961⟩,⟨(R Z2653 u20 20),(R Z6070 u70 70),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R Z7259 u94 94),(R u1 Z201 1)⟩,⟨Z1364,(R (R Z4787 u8 8) u20 20),Z1364,Z1364⟩,⟨(R Z2101 u120 120),(R Z5377 u20 20),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6582 u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3934,(R Z7560 u64 64),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u29 Z1492 29),(R Z4887 u8 8),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2278 107),(R (R Z5503 u22 22) u120 120),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z6805 u64 64),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4208 u79 79),Z7669,(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1784,Z5014,Z1784,Z1784⟩,⟨(R u113 Z2508 113),Z5774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R Z3262 u111 111) 127),Z6881,(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3555,(R Z7081 u64 64),(R u65 Z71 65)⟩,⟨Z1160,(R Z4636 u120 120),(R Z7802 u64 64),Z1160⟩,⟨(R Z1995 u70 70),(R Z5279 u79 79),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2682 49),Z6298,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z314,Z3764,Z7429,Z314⟩,⟨Z1397,(R (R Z4807 u8 8) u22 22),Z1397,Z1397⟩,⟨Z2201,(R Z5398 u20 20),Z2201,Z2201⟩,⟨(R Z2866 u64 64),Z6693,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z567,(R Z4018 u8 8),(R Z7598 u94 94),Z567⟩,⟨Z1625,(R Z4929 u79 79),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z5560 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,Z6823,Z3095,Z3095⟩⟩,⟨⟨Z962,(R Z4266 u20 20),(R Z7700 u94 94),Z962⟩,⟨Z1843,Z5033,Z1843,Z1843⟩,⟨(R u49 Z2525 49),Z5799,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z6940 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z7117 u64 64),(R u65 Z130 65)⟩,⟨Z1238,(R Z4715 u120 120),(R Z7829 u64 64),Z1238⟩,⟨(R Z2044 u111 111),(R Z5301 u79 79),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2734,Z6422,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z384 80),Z3817,Z7474,(R u80 Z384 80)⟩,⟨Z1432,(R Z4840 u8 8),Z1432,Z1432⟩,⟨(R u43 Z2225 43),(R (R Z5428 u22 22) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2968 u26 26),(R (R Z6730 u64 64) u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u80 Z610 80),(R Z4064 u22 22),Z7625,(R u80 Z610 80)⟩,⟨(R u80 Z1668 80),(R (R Z4948 u20 20) u120 120),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2360 109),Z5667,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),Z6844,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1023,(R Z4330 u22 22),Z7741,Z1023⟩,⟨Z1876,Z5054,Z1876,Z1876⟩,⟨(R u113 Z2557 113),Z5830,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z6974 u70 70),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7006 u70 70) u94 94),(R u65 Z22 65)⟩,⟨(R Z1065 u22 22),(R (R Z4408 u87 87) u120 120),(R Z7769 u94 94),(R Z1065 u22 22)⟩,⟨(R u109 Z1925 109),(R (R Z5219 u22 22) u79 79),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z5989,Z2626,Z2626⟩⟩,⟨⟨Z186,Z3658,Z7164,Z186⟩,⟨(R u90 Z1347 90),(R (R Z4772 u8 8) u79 79),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2079,(R (R Z5334 u20 20) u87 87),Z2079,Z2079⟩,⟨Z2785,Z6518,Z2785,Z2785⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3863,(R Z7531 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1459,(R Z4873 u8 8),Z1459,Z1459⟩,⟨(R u43 Z2250 43),(R Z5482 u22 22),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R Z6784 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R Z4108 u120 120),(R Z7655 u94 94),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1756,(R Z4976 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z5758,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3210 u94 94),Z6866,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R (R Z7033 u64 64) u70 70),(R u1 Z39 1)⟩,⟨(R (R Z1147 u70 70) u94 94),(R Z4574 u120 120),(R Z7787 u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1967,(R Z5255 u79 79),Z1967,Z1967⟩,⟨Z2664,Z6118,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7271 u64 64),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z4792 u8 8) u20 20),Z1369,Z1369⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5382 u20 20),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,(R (R Z6597 u64 64) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z521 43),(R Z3975 u8 8),Z7568,(R u43 Z521 43)⟩,⟨(R u29 Z1573 29),(R Z4892 u8 8),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 Z2300 45),(R Z5527 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3056,(R Z6809 u94 94),Z3056,Z3056⟩⟩,⟨⟨(R u90 Z920 90),(R Z4224 u79 79),Z7674,(R u90 Z920 90)⟩,⟨(R u43 Z1802 43),Z5018,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2512 113),(R Z5779 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u127 Z3294 127),(R Z6889 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7091,(R u1 Z91 1)⟩,⟨Z1164,Z4664,(R Z7807 u64 64),Z1164⟩,⟨Z2017,(R Z5283 u79 79),Z2017,Z2017⟩,⟨(R u49 Z2699 49),(R Z6346 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3773,Z7451,(R Z321 u8 8)⟩,⟨Z1403,(R (R Z4811 u8 8) u22 22),Z1403,Z1403⟩,⟨Z2205,(R Z5406 u20 20),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z6713 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4032 u8 8),(R Z7602 u94 94),(R Z587 u16 16)⟩,⟨Z1636,(R (R Z4933 u79 79) u120 120),Z1636,Z1636⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5570 u87 87),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3100,Z6827,Z3100,Z3100⟩⟩,⟨⟨(R Z983 u87 87),(R Z4275 u20 20),Z7708,(R Z983 u87 87)⟩,⟨Z1851,(R Z5038 u120 120),Z1851,Z1851⟩,⟨(R u49 Z2529 49),Z5808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R Z6947 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z156,Z3615,(R Z7137 u94 94),Z156⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z4735 u8 8) u20 20),Z7835,(R (R Z1249 u87 87) u120 120)⟩,⟨Z2049,(R (R Z5307 u79 79) u120 120),Z2049,Z2049⟩,⟨Z2748,Z6438,Z2748,Z2748⟩⟩,⟨⟨(R u80 Z388 80),Z3826,(R Z7478 u64 64),(R u80 Z388 80)⟩,⟨(R u90 Z1440 90),(R (R Z4845 u8 8) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2230 107),(R Z5446 u22 22),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2973,Z6738,Z2973,Z2973⟩⟩,⟨⟨(R u45 Z633 45),Z4076,(R Z7634 u94 94),(R u45 Z633 45)⟩,⟨(R Z1673 u94 94),(R Z4954 u22 22),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5678,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R Z6848 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1027,(R Z4338 u22 22),Z7745,Z1027⟩,⟨Z1880,(R (R Z5198 u20 20) u79 79),Z1880,Z1880⟩,⟨(R u49 Z2577 49),Z5841,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3382,(R Z6978 u70 70),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7011 u70 70),(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),Z4476,(R Z7773 u94 94),(R Z1091 u87 87)⟩,⟨Z1943,(R (R Z5226 u79 79) u87 87),Z1943,Z1943⟩,⟨Z2636,Z6005,Z2636,Z2636⟩⟩,⟨⟨Z190,Z3680,(R Z7171 u64 64),Z190⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4777 u8 8) u79 79),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2086,(R Z5353 u20 20),Z2086,Z2086⟩,⟨Z2793,Z6538,Z2793,Z2793⟩⟩,⟨⟨(R u78 Z492 78),Z3873,(R (R Z7538 u64 64) u94 94),(R u78 Z492 78)⟩,⟨(R u29 Z1471 29),(R Z4878 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2270 107),(R Z5491 u22 22),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3021 u63 63),Z6789,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4190 u20 20) u79 79),Z7660,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,Z4994,Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z5764 u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u127 Z3244 127),Z6871,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7052 u64 64),(R u1 Z43 1)⟩,⟨Z1152,Z4592,(R Z7791 u94 94),Z1152⟩,⟨Z1981,(R Z5270 u79 79),Z1981,Z1981⟩,⟨Z2674,(R Z6134 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R Z244 u70 70),Z3737,(R Z7282 u64 64),(R Z244 u70 70)⟩,⟨Z1385,(R (R Z4796 u8 8) u20 20),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5387 u20 20),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6610,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z3994 u8 8) u87 87),Z7573,(R u43 Z531 43)⟩,⟨Z1578,(R (R Z4898 u8 8) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2311 45),(R Z5545 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z6813,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),(R Z4236 u79 79),Z7678,(R u90 Z926 90)⟩,⟨(R u107 Z1819 107),Z5023,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z5784 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3302,(R Z6898 u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z7102,(R u65 Z115 65)⟩,⟨Z1172,Z4684,(R Z7817 u64 64),Z1172⟩,⟨Z2022,(R Z5289 u79 79),Z2022,Z2022⟩,⟨(R u113 Z2713 113),(R Z6366 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3795,(R (R Z7460 u64 64) u94 94),(R Z325 u8 8)⟩,⟨Z1409,(R (R Z4818 u8 8) u87 87),Z1409,Z1409⟩,⟨(R u43 Z2213 43),(R (R Z5412 u20 20) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z6721 u70 70),Z2942,Z2942⟩⟩,⟨⟨Z593,(R Z4040 u8 8),Z7607,Z593⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z4938 u20 20) u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z5578 u87 87),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3104,Z6831,Z3104,Z3104⟩⟩,⟨⟨(R Z988 u87 87),(R Z4296 u20 20),(R Z7726 u64 64),(R Z988 u87 87)⟩,⟨Z1859,(R Z5043 u120 120),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z5814,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R (R Z6958 u64 64) u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3619,(R Z7142 u94 94),(R Z165 u20 20)⟩,⟨Z1254,(R Z4741 u8 8),(R Z7841 u64 64),Z1254⟩,⟨Z2054,(R (R Z5317 u20 20) u22 22),Z2054,Z2054⟩,⟨(R Z2760 u22 22),Z6454,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z398,Z3832,(R Z7492 u94 94),Z398⟩,⟨Z1444,(R Z4860 u8 8),Z1444,Z1444⟩,⟨(R u107 Z2238 107),(R Z5451 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2979 90),Z6745,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4088,Z7638,(R u80 (R u78 Z698 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4959 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5690,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3182 u64 64),(R Z6852 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1031,(R (R Z4356 u22 22) u120 120),Z7751,Z1031⟩,⟨Z1885,(R (R Z5203 u20 20) u79 79),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z5853 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3412,(R Z6984 u70 70),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39382 ok39382)
