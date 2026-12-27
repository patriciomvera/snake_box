import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s39743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 1044942878038360132) (lf 57349)) (node (lf 128104447402121) (lf 918821190502694936) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 9372026958916594040896) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 828755799320117260) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899282953) (lf 3424599) (lf 1153052360450097232) (lf 4899282953)) (node (lf 16040583335) (lf 1144037459110920216) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 140752454778892) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 8781587005880947834894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 107215269134371) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 9372026940224896368670) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827015) (lf 116012436914256) (lf 1827015) (lf 1827015)) (node (lf 141303419314385) (lf 1071960076413943844) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579279) (lf 878307492667850806) (lf 10671579279) (lf 10671579279)) (node (lf 117111747322053) (lf 112161729740876) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 1153014972222357512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 208914994790492) (lf 1153019372953288752) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1099009163311087726) (lf 1335435)) (node (lf 1400875) (lf 105564659515416) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1080973869785677896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487820872) (lf 140749837533196) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 918828892587393054) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 950373881590972452) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584176538450182222) (lf 846774596413046804) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 116558232961156) (lf 131954482479128) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362592287) (lf 8855301938875533361192) (lf 4362592287) (lf 4362592287)) (node (lf 5973286937) (lf 1062957271447396420) (lf 5973286937) (lf 5973286937)) (node (lf 16846315699) (lf 1153014974235623462) (lf 16846315699) (lf 16846315699))) (node (node (lf 1466531) (lf 1080969471201927232) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 1044936277747367944) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 8560145030894435418160) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 1098992670905106512) (lf 9463472261)) (node (lf 97318390243469) (lf 900825483422728216) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 954876378753957966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110232232) (lf 8781587004781436207116) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 1089971177395601554) (lf 7600923336363444011038) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 122608164356138) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 1153049057888632852) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573011789929414664) (lf 1008895937332641822) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656606) (lf 8855392010868080934952) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1810587) (lf 7010393326728413020168) (lf 1810587) (lf 1810587)) (node (lf 134706416615636) (lf 140750106181670) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10847144912192639614982) (lf 109959216431171) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527523827993837576) (lf 954863184614424630) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1153051258790969392) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 8781695118660283990078) (lf 4765048839)) (node (lf 12819243179) (lf 954875276826345496) (lf 12819243179) (lf 12819243179)) (node (lf 131405532717199) (lf 950349690455752712) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 1153018271159943182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 3187075) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669491) (lf 8855355976573503766558) (lf 135802102669491) (lf 135802102669491)) (node (lf 680007) (lf 1062965522348212272) (lf 680007) (lf 680007)) (node (lf 132507192107241) (lf 8560081973902582349860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12684845205) (lf 1008913530189774888) (lf 12684845205) (lf 12684845205)) (node (lf 17248559293) (lf 900825490133680192) (lf 17248559293) (lf 17248559293)) (node (lf 761933) (lf 828752500516749320) (lf 761933) (lf 761933)) (node (lf 16577781943) (lf 140749837778986) (lf 16577781943) (lf 16577781943))) (node (node (lf 26940786663433) (lf 1080987063388209187) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013001) (lf 8855355995265201438784) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 6493893502061884063756) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1153035865762168882) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 140750643200068) (lf 548875)) (node (lf 101716168319113) (lf 1080950779503951896) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 846773496364531724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111941) (lf 3490139) (lf 1153052362060709992) (lf 110512261111941)) (node (lf 1071961176731369638) (lf 774711505487986718) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 7583965261) (lf 950352989795991572) (lf 7583965261) (lf 7583965261)) (node (lf 1080994217999302828) (lf 1153049057485979662) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7748434236364146507923) (lf 92369915805720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630952) (lf 1008900885806055464) (lf 12416630952) (lf 12416630952)) (node (lf 1630359) (lf 129757338894444) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 1153029267752779812) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8191210140077751713934) (lf 1008913531129298998) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1144027566593523790) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 7674638242969750470664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1720444884563509310) (lf 936849889374634032) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 1044939579771912254) (lf 7158066364012550996100)) (node (lf 1053936882281627786) (lf 116559775957016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871749) (lf 927853681478058060) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751488355205353373736) (lf 1062952875548573708) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 1080958479173025822) (lf 16174817457) (lf 16174817457)) (node (lf 1080978823360118984) (lf 140751649669156) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203907735783) (lf 936849887495585812) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910023) (lf 13087211544) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 8265042157312772997160) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 1098994321514725456) (lf 15101272265) (lf 15101272265)) (node (lf 66528306159701) (lf 8560081975002093977638) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 125905692598437) (lf 105561169879104) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893165191) (lf 8855301946572114755638) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 855787292420718600) (lf 1990887) (lf 1990887)) (node (lf 141304358904033) (lf 7674728336952530599984) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1099005865044639848) (lf 10000375941)) (node (lf 130304007577741) (lf 1008911876090232856) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1080977168320561230) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 1153051256375050252) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301723143) (lf 3457393) (lf 5301723143) (lf 5301723143)) (node (lf 7852154901) (lf 864777997927317534) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771141) (lf 1044951123436044330) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946225) (lf 6494001601647080685604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080595987) (lf 1080950779504255006) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 1008898683561574440) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728715) (lf 6493893499862860808200) (lf 1728715) (lf 1728715)) (node (lf 8523817079) (lf 8707908129171172032550) (lf 8523817079) (lf 8523817079))) (node (node (lf 100616656707719) (lf 112158239719459) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 1080963974181027894) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 882806693980307506) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 1153052359242137662) (lf 13355786375)) (node (lf 11879637135) (lf 1144026463994478616) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125265038) (lf 950356287525617672) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194661) (lf 1044936278150021134) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435940873) (lf 3416479) (lf 5435940873) (lf 5435940873)) (node (lf 101717107859607) (lf 8265069173412979130398) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 116010826219570) (lf 974919) (lf 974919)) (node (lf 141303419363561) (lf 1153019372147982372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1548429) (lf 105564660326464) (lf 1548429) (lf 1548429)) (node (lf 17248559281) (lf 1008911881190768704) (lf 17248559281) (lf 17248559281)) (node (lf 14832804045) (lf 8781388844198808289288) (lf 14832804045) (lf 14832804045)) (node (lf 1693419988264583256) (lf 1071960076816597034) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 57727649128485) (lf 123156242038880) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 8265069192104676802624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167)) (node (lf 3473689) (lf 107764757495876) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1098992670636671056) (lf 1204357)) (node (lf 128105521225897) (lf 819747494782369816) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 8855365006862502707272) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500755017) (lf 1153019370537369612) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900812293645844612) (lf 3408225) (lf 1153055660998295662) (lf 900812293645844612)) (node (lf 1071961176328683662) (lf 7600815249972386922526) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 7584096337) (lf 140752454844436) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 846766899831537684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704425491) (lf 107215269134360) (lf 5704425491) (lf 5704425491)) (node (lf 4228276251) (lf 8264961092519480180776) (lf 4228276251) (lf 4228276251)) (node (lf 6510288981) (lf 17181597884) (lf 6510288981) (lf 6510288981)) (node (lf 9445818463007429755056) (lf 1153035864822644772) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15033958558) (lf 918839888039215168) (lf 15033958558) (lf 15033958558)) (node (lf 8412670172896167502018) (lf 1144030865128407124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821457) (lf 828760197098258440) (lf 17248821457) (lf 17248821457)) (node (lf 141304358985967) (lf 1098979475960266800) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 1044942878306795588) (lf 2483101701)) (node (lf 130304007577771) (lf 139649520484376) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960662733) (lf 9371900864724097204300) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388489) (lf 8560145011103226118156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 132504104607913) (lf 7379517371482252951582) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 1004399485067329574) (lf 696403) (lf 696403)) (node (lf 17114734831) (lf 855787293226024980) (lf 17114734831) (lf 17114734831))) (node (node (lf 12282159251) (lf 819744752982736926) (lf 12282159251) (lf 12282159251)) (node (lf 69823216672799) (lf 7822338313941447966760) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 140753326932051) (lf 680011) (lf 680011)) (node (lf 991349) (lf 1044936279760633894) (lf 991349) (lf 991349))) (node (node (lf 8412490009117514285188) (lf 1144019866924638272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 1062952875280138248) (lf 1925315) (lf 1925315)) (node (lf 141304291786944) (lf 8707800048277673082928) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 13221666949) (lf 3375433) (lf 140753327587436) (lf 13221666949)) (node (lf 130304812884109) (lf 918844280247222296) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 1008922872817385556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 828752500919402510) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 7822320294045380313118) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 140751649718314) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 8560036937906308562980) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302683) (lf 86869472206878) (lf 1302683) (lf 1302683)) (node (lf 12953575613) (lf 1144006672785539112) (lf 12953575613) (lf 12953575613)) (node (lf 1663131) (lf 7674485120582419595272) (lf 1663131) (lf 1663131)) (node (lf 7986896951) (lf 1153055656166457382) (lf 7986896951) (lf 7986896951))) (node (node (lf 15503646887) (lf 1008919579315667022) (lf 15503646887) (lf 15503646887)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 9003056017858387312648) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 140749837844530) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 1153052359644790852) (lf 11208417415)) (node (lf 16040468623) (lf 113257751363608) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 1044951121154342920) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 1044938477173276686) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5436219405) (lf 3539325) (lf 5436219405) (lf 5436219405)) (node (lf 135802505322675) (lf 8265096195010743402526) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 1062965522482430002) (lf 1777875) (lf 1777875)) (node (lf 141303419363505) (lf 1044936279626416164) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14832607381) (lf 123156845821987) (lf 14832607381) (lf 14832607381)) (node (lf 1614019) (lf 918844286689706056) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 846767998537875464) (lf 778319) (lf 778319)) (node (lf 17114816755) (lf 1153029268155433002) (lf 17114816755) (lf 17114816755))) (node (node (lf 101716168335525) (lf 131954482544752) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 8265096213702441074752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 828743704692031500) (lf 7449927719) (lf 7449927719)) (node (lf 3408159) (lf 130854501679214) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 140753059119208) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1080956277062172696) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 954873080219074632) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642313) (lf 1044936278015803404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 9371702681051725103134) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 1004399484933111844) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573222) (lf 1153014973027663892) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5704425477) (lf 113262784528408) (lf 5704425477) (lf 5704425477)) (node (lf 12953559213) (lf 7527136365566029725736) (lf 12953559213) (lf 12953559213)) (node (lf 6510288969) (lf 1062965523287736382) (lf 6510288969) (lf 6510288969)) (node (lf 16846332147) (lf 1153051257985663012) (lf 16846332147) (lf 16846332147))) (node (node (lf 417827) (lf 1008911880586788928) (lf 417827) (lf 417827)) (node (lf 8412670172895966150788) (lf 131952939040880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 103366442156040) (lf 876611) (lf 876611)) (node (lf 140204578889967) (lf 1044938479454978096) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 140750643232836) (lf 4630618117)) (node (lf 103915460059277) (lf 927841584031383576) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1080976068808933452) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 7674728317161321299980) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3342701) (lf 112711552835723) (lf 112711552835723)) (node (lf 942131) (lf 819742001653530654) (lf 942131) (lf 942131)) (node (lf 1728707) (lf 950356289807319082) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 140750106034196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003734659206) (lf 900827138461597726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 8265069178910537269288) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 5239505895649074839560) (lf 1827037) (lf 1827037)) (node (lf 134706416615636) (lf 1044938478783889446) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10846928731713944436742) (lf 954873085252239432) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874249) (lf 9371864823832450269238) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 7674701293364533772296) (lf 1597603) (lf 1597603)) (node (lf 141303352131776) (lf 8707908134668730171440) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1006706695) (lf 3490121) (lf 8707800055974254477374) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 1080973869248479256) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 1080987063925211232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 7674611224670521081870) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480967) (lf 3449251) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578646) (lf 9371846796239801221150) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729171) (lf 950367285326413872) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 1153014974101405732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671579275) (lf 878307491728326696) (lf 10671579275) (lf 10671579275)) (node (lf 17248559295) (lf 954863188104085558) (lf 17248559295) (lf 17248559295)) (node (lf 6510321741) (lf 7674512142180183867400) (lf 6510321741) (lf 6510321741)) (node (lf 17114783987) (lf 828760199379959850) (lf 17114783987) (lf 17114783987))) (node (node (lf 1384489) (lf 1080980471888609364) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 9371846814931498893376) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 1153055654153191432) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 140750106279986) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899020807) (lf 3490133) (lf 1153049061915164752) (lf 4899020807)) (node (lf 12819193999) (lf 116556286296088) (lf 12819193999) (lf 12819193999)) (node (lf 5436465225) (lf 950352989259120652) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823917) (lf 1153025967741452302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023082331226120) (lf 3441023) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9076653869361651925142) (lf 8855446048566051340318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777815) (lf 127558315606120) (lf 1777815) (lf 1777815)) (node (lf 132507057856689) (lf 855787294299766820) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399830) (lf 11544060024) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 109962706485320) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 1153012773199069192) (lf 1827023) (lf 1827023)) (node (lf 25502318700) (lf 1153051258388316202) (lf 25502318700) (lf 25502318700))) (node (node (lf 97318121824393) (lf 94568603435032) (lf 97318121824393) (lf 97318121824393)) (node (lf 5167996939) (lf 8855446067257749012544) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 1153011673955860492) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 1044939579503476798) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 1062957276547874884) (lf 90117)) (node (lf 101716705222821) (lf 927828389891653656) (lf 101716705222821) (lf 101716705222821)) (node (lf 13758980235) (lf 1144019866925072448) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 7674611223571009454092) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926082057) (lf 3490135) (lf 1153055658985029712) (lf 40134926082057)) (node (lf 16040386703) (lf 131949449314328) (lf 16040386703) (lf 16040386703)) (node (lf 5436448841) (lf 950352989393338382) (lf 5436448841) (lf 5436448841)) (node (lf 8855504637150434525356) (lf 9002947934765865107470) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 13087211555) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897448) (lf 1144001175227400222) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023647) (lf 122609506680912) (lf 2023647) (lf 2023647)) (node (lf 141303419314353) (lf 1098981674178215972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546511) (lf 900819991971561526) (lf 10671546511) (lf 10671546511)) (node (lf 125907840344261) (lf 1008919577772163150) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 828759097586614280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 103366442483760) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3506485) (lf 140753461772398) (lf 1597579)) (node (lf 1342130965958639626) (lf 109962706092056) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724082885) (lf 1144024264971583560) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205487820840) (lf 855787292689154060) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 16174686381) (lf 927836091842150430) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 1004417077119418404) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735787) (lf 1153019371074240532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 8053350424) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 864783495485456424) (lf 8523358271) (lf 8523358271)) (node (lf 8120901657) (lf 1098994320709419076) (lf 8120901657) (lf 8120901657)) (node (lf 9224480056519836713138) (lf 828759099599880230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 1080971125838446656) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 7600923349557583544374) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 1062950676256882696) (lf 1876163) (lf 1876163)) (node (lf 9445881521099197104318) (lf 8707718983484380266544) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 140751448539216) (lf 10000343173)) (node (lf 130304007577765) (lf 918839882200645656) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 8855446074954330406990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992018976014504) (lf 9002947933666353479692) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918828891447050372) (lf 3342703) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133052920774802) (lf 7822284265248361283614) (lf 133052920774802) (lf 133052920774802)) (node (lf 102762974726248130400632900) (lf 950363986388828202) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1153051256911921172) (lf 1974385) (lf 1974385))) (node (node (lf 1261056275853262856) (lf 1008913529518686238) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1581121) (lf 954855488033030184) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 7674476113383164837896) (lf 1827019) (lf 1827019)) (node (lf 16443539668) (lf 1153029267886997542) (lf 16443539668) (lf 16443539668))) (node (node (lf 12282306727) (lf 109964249989192) (lf 12282306727) (lf 12282306727)) (node (lf 99135754527527676485877768) (lf 8855446061760190873654) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 1153052358302613552) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 1153049060707205182) (lf 9597689991)) (node (lf 11879669903) (lf 1008918473160097816) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125297862) (lf 1004392885984198664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 1153019370671587342) (lf 1941613) (lf 1941613))) (node (node (lf 3288457229) (lf 3219847) (lf 3288457229) (lf 3288457229)) (node (lf 105015777091751) (lf 918821193455861790) (lf 105015777091751) (lf 105015777091751)) (node (lf 974931) (lf 1071972721602969648) (lf 974931) (lf 974931)) (node (lf 141303419363565) (lf 1153018272636338212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220749) (lf 1080971124227833896) (lf 1220749) (lf 1220749)) (node (lf 12953526449) (lf 918839888643194944) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 846766899026231304) (lf 15101305045) (lf 15101305045)) (node (lf 1144050111280365750) (lf 936852087995236394) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 57727649128487) (lf 1080987066810892384) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 918839885153534016) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 828740406157099020) (lf 16443547813) (lf 16443547813)) (node (lf 3375385) (lf 1153051258925187122) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1044949475108126800) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 86869471903768) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 918844283200045128) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7674638245168773726220) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3539291) (lf 1153055660595642472) (lf 92368171745412)) (node (lf 1071953479747289230) (lf 6715371534432717832222) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62128917192777) (lf 116011094409236) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1153051256509267982) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 107213658325016) (lf 1220629) (lf 1220629)) (node (lf 105565532897448) (lf 94569275260968) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023575) (lf 130856045215854) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 8560226089090658467876) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1581215) (lf 107214598504502) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 1008922876307046484) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305041) (lf 8560081958509419560968) (lf 15101305041) (lf 15101305041)) (node (lf 1720444884026638398) (lf 1044936280431722544) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1062953978281427006) (lf 1089541)) (node (lf 97318390292645) (lf 123156845821976) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 9371873843126332932172) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 1071960074803331084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 106114751766697) (lf 94568604172318) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 140752454975524) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058063) (lf 1062950677062189076) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 756694358199435294) (lf 3691192343) (lf 3691192343)) (node (lf 4228309023) (lf 8855337967672552390696) (lf 4228309023) (lf 4228309023)) (node (lf 123159866671304) (lf 140751650029648) (lf 123159866671304) (lf 123159866671304)) (node (lf 958579) (lf 1153018272770555942) (lf 958579) (lf 958579))) (node (node (lf 125905424130181) (lf 107215269593152) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503777927) (lf 864791192066850870) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 882808890184990728) (lf 1892547) (lf 1892547)) (node (lf 141304358904001) (lf 8560172052492199690288) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 140753059151976) (lf 11074117765)) (node (lf 103915460010125) (lf 1080969471201902616) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9372026966613175435342) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1153052355886694412) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301854223) (lf 3482023) (lf 5301854223) (lf 5301854223)) (node (lf 7852040213) (lf 9371810767442782191646) (lf 7852040213) (lf 7852040213)) (node (lf 119311307415701) (lf 1062965521945559082) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 828753601907441700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080595979) (lf 1080971123556745246) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028272) (lf 9371954888128416448552) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056403) (lf 828740405888663560) (lf 2056403) (lf 2056403)) (node (lf 8121147495) (lf 8781695105466144456742) (lf 8121147495) (lf 8121147495))) (node (node (lf 127005875314855) (lf 112158239719491) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 1144014369366933558) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1153035862943596552) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 936849889508851762) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3440975) (lf 1153055657777070142) (lf 10134610055)) (node (lf 16040468647) (lf 954876376337989656) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092016033906830) (lf 1004399483054063624) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194637) (lf 1098979473678565390) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219407) (lf 3441021) (lf 5436219407) (lf 5436219407)) (node (lf 135802102669479) (lf 8855364983772758523934) (lf 135802102669479) (lf 135802102669479)) (node (lf 581655) (lf 116011094655026) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 103366442385444) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1810573) (lf 107215270019136) (lf 1810573) (lf 1810573)) (node (lf 9445602264933595545776) (lf 1080969475228827712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1810645) (lf 1153011673687425032) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164312) (lf 1098981674580869162) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112224777) (lf 123158389522528) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 8855365002464456196160) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 8559928838321111941132) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 114361827262544) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 140751448506448) (lf 1335429)) (node (lf 128104984289417) (lf 864783491727163416) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 927851482454802504) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 103366442188812) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 109962438189190) (lf 3440993) (lf 109962438189190) (lf 109962438189190)) (node (lf 1450033) (lf 8264898036627138740254) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1004393987374891044) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 1153011674492731412) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677893637) (lf 109962102112280) (lf 1677893637) (lf 1677893637)) (node (lf 4228210715) (lf 819747499211669544) (lf 4228210715) (lf 4228210715)) (node (lf 5973385289) (lf 17181409375) (lf 5973385289) (lf 5973385289)) (node (lf 1990771) (lf 8707908128071660404772) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 7822338331541218279556) (lf 1080987067414872160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 846774595607740424) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358985919) (lf 140749837828144) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 1062957276816310340) (lf 4630585349)) (node (lf 103915460059301) (lf 864791188308672536) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301325) (lf 8855446073854818779212) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388457) (lf 8707718963693170966540) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1207006482449645572) (lf 3195245) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1080969475564863656) (lf 7527091324072197799966) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 942163) (lf 116011094556710) (lf 942163) (lf 942163)) (node (lf 16175194319) (lf 1044938477575929876) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 878301993499017246) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 8265060171711282511912) (lf 12953575607) (lf 12953575607)) (node (lf 679963) (lf 140753327874156) (lf 679963) (lf 679963)) (node (lf 8121131093) (lf 140749837746214) (lf 8121131093) (lf 8121131093))) (node (node (lf 1026913085091496068) (lf 1144021520621748288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729796874309) (lf 900819989085880374) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1071960074534895624) (lf 1925283) (lf 1925283)) (node (lf 141304291655872) (lf 8781587024572645507120) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221798021) (lf 3408201) (lf 140753461805166) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 927851479636181016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100948774286038799349235726) (lf 9371954912317672259668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480971) (lf 3375481) (lf 10671480971) (lf 10671480971)) (node (lf 34638307680295) (lf 8265042151815214858270) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 122607895969840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 8781397866791225835556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 107212987891742) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 864791195556511798) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056347) (lf 1152999579059339272) (lf 2056347) (lf 2056347)) (node (lf 8523800679) (lf 828759099868315690) (lf 8523800679) (lf 8523800679))) (node (node (lf 15503515783) (lf 113260637388878) (lf 15503515783) (lf 15503515783)) (node (lf 119311039013061) (lf 8265042170506912530496) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906709733) (lf 1153049057083326472) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 855787295239290930) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1153055658179723332) (lf 13356032135)) (node (lf 12819194023) (lf 1144027563506122776) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434573) (lf 1044957718224109576) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 1062952875682791438) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5436219401) (lf 3359103) (lf 5436219401) (lf 5436219401)) (node (lf 105015642742935) (lf 8855392005370522796062) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 140751649783858) (lf 1827033) (lf 1827033)) (node (lf 132507191877809) (lf 1062950678135930916) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990895282450497676) (lf 123156846370912) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1630403) (lf 954873083708735560) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 17114816747) (lf 8560226092389193351210) (lf 17114816747) (lf 17114816747))) (node (node (lf 92919941079177) (lf 139648916504696) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 8855392024062220468288) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 7674512144379207122956) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 134153036562548) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1071986466035187820) (lf 1335431)) (node (lf 8560081976655523119240) (lf 92367030124568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947140) (lf 8855446071655795523656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642281) (lf 1062950676525318156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 819749700785061918) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 116010826104868) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 828759098391920660) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182981044251920580612) (lf 116561319460888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12886450348) (lf 7600923341861002149928) (lf 12886450348) (lf 12886450348)) (node (lf 8120967257) (lf 1071972722542493758) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 1153055656032239652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1144046258291196016) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 855785093397463048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578889919) (lf 1062952877964492848) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1044949475376562256) (lf 2483200005)) (node (lf 130304812884139) (lf 1008906378532012056) (lf 130304812884139) (lf 130304812884139)) (node (lf 130305886822541) (lf 9372026965513663807564) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461608) (lf 1153029266142167052) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988677) (lf 3162479) (lf 11610988677) (lf 11610988677)) (node (lf 133602945163411) (lf 9371765731446508404766) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 950357389318963242) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 1153025968144105492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1261021641035644936) (lf 918823944785068062) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17114325175) (lf 8855364989270316662824) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 6493884492663606050824) (lf 1810643) (lf 1810643)) (node (lf 16443654372) (lf 1062952877293404198) (lf 16443654372) (lf 16443654372))) (node (node (lf 10847144912192706764834) (lf 1008916280780783688) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877828) (lf 8265069186607118663734) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 1153025967338799112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 8781695110963702595632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3539273) (lf 8781587032269226901566) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 109959216431128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967755) (lf 9372026976508780085344) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 828759097989267470) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3473785) (lf 13892706439) (lf 13892706439)) (node (lf 105015777091763) (lf 7600977379558972555294) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 950373882396278832) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 828759099465662500) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269909) (lf 900827139132686376) (lf 1269909) (lf 1269909)) (node (lf 106115557171377) (lf 1008906383632629814) (lf 106115557171377) (lf 106115557171377)) (node (lf 794717) (lf 1153002877594271752) (lf 794717) (lf 794717)) (node (lf 16577880247) (lf 1153019372550635562) (lf 16577880247) (lf 16577880247))) (node (node (lf 26940786663461) (lf 116556286296099) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 7600977398250670227520) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 9002866889763781591090) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899020805) (lf 3539285) (lf 8781713142954398154832) (lf 4899020805)) (node (lf 16040583339) (lf 1144030862041055256) (lf 16040583339) (lf 16040583339)) (node (lf 62128917192783) (lf 950357387305697292) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 7674728318260832927758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225023082331209736) (lf 3473791) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 9076626847213796245654) (lf 1008893186003435550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728711) (lf 134154580066420) (lf 1728711) (lf 1728711)) (node (lf 141303419347153) (lf 936852087592583204) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777399822) (lf 13087637624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 1144024268058640456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 828755799051681800) (lf 2089183) (lf 2089183)) (node (lf 25502318684) (lf 1153052357899960362) (lf 25502318684) (lf 25502318684))) (node (node (lf 128104984289447) (lf 819741997224149016) (lf 128104984289447) (lf 128104984289447)) (node (lf 7181295691) (lf 1008911877701107776) (lf 7181295691) (lf 7181295691)) (node (lf 15638257863) (lf 846767998806310924) (lf 15638257863) (lf 15638257863)) (node (lf 3178789) (lf 1062953978012991550) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 1071964475802632260) (lf 90119)) (node (lf 97318121808009) (lf 954849988058529816) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772278987) (lf 7600977402648716738632) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1153014972490792972) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 8781713156148537688168) (lf 79791760605869319544422404)) (node (lf 16040583311) (lf 1144046255204073496) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 116011094360078) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218401956012) (lf 1153035863346249742) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013707411) (lf 89620801110040) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 864785697729937448) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826967) (lf 127557510332520) (lf 1826967) (lf 1826967)) (node (lf 132506789224625) (lf 140750106165284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819095703) (lf 1008906378532012067) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 1080977171810222158) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 846773496096096264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 69826975227967) (lf 855785096081817648) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335443) (lf 3522869) (lf 140753864425588) (lf 1335443)) (node (lf 11611234443) (lf 112161729380376) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323595) (lf 8265069198701746569292) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 936852085981970444) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 12953460905) (lf 954857689606422558) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353737) (lf 1044951123033391140) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090831) (lf 103366442254356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1677910035) (lf 10939727896) (lf 1677910035) (lf 1677910035)) (node (lf 35738356211743) (lf 9371810772940340330536) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272277) (lf 1062963868517163088) (lf 15101272277) (lf 15101272277)) (node (lf 2007157) (lf 846773498109362214) (lf 2007157) (lf 2007157))) (node (node (lf 10773348921001831055364) (lf 105561169854499) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 7822284278442500816950) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 1098979473275912200) (lf 1876131) (lf 1876131)) (node (lf 9445881518900173848766) (lf 8781505959779352690736) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1062977068025610344) (lf 11074084997)) (node (lf 103915728511117) (lf 927847081589604376) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1008919574282502222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1153035863212032012) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 3422855189) (lf 8265006123018195828766) (lf 3422855189) (lf 3422855189)) (node (lf 102762089264516544363790356) (lf 950367284923760682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1153055654958497812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056275853246472) (lf 1080950779503992862) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 9371900844932887904296) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056415) (lf 9002641686692668473352) (lf 2056415) (lf 2056415)) (node (lf 2023543) (lf 8560226090190170095654) (lf 2023543) (lf 2023543))) (node (node (lf 11342766215) (lf 1008918479804039244) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485861384) (lf 1008906380142968886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1153055656837546032) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 8781713133058793504830) (lf 10134560903)) (node (lf 16040468651) (lf 1080976068271767576) (lf 16040468651) (lf 16040468651)) (node (lf 8191291231262545068174) (lf 1004393985495842824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194667) (lf 855785093800116238) (lf 7584194667) (lf 7584194667))) (node (node (lf 5435940877) (lf 3375485) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091735) (lf 9371864810638310735902) (lf 105015777091735) (lf 105015777091735)) (node (lf 679959) (lf 140751649767472) (lf 679959) (lf 679959)) (node (lf 132507192107217) (lf 828760198977306660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1548437) (lf 107213658980392) (lf 1548437) (lf 1548437)) (node (lf 141300197695665) (lf 927847087897952320) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 7674584199774221926408) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164312) (lf 1044938479052324906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57727112241161) (lf 1080987063388209219) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9371864829330008408128) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 846754804666581004) (lf 15369543845) (lf 15369543845)) (node (lf 3408153) (lf 1153055656971763762) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1062963873617641552) (lf 1106053)) (node (lf 128104447385737) (lf 1144001175226662936) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 9371864833728054919240) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642343) (lf 1153018271025725452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 109960357789828) (lf 3318163) (lf 1153052362329145452) (lf 109960357789828)) (node (lf 1071961176731369614) (lf 7084306415907579953182) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510223433) (lf 950367283447365652) (lf 6510223433) (lf 6510223433)) (node (lf 62129856929871) (lf 1153055654555844622) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1677893651) (lf 11544059928) (lf 1677893651) (lf 1677893651)) (node (lf 12886417576) (lf 7084369471799921393704) (lf 12886417576) (lf 12886417576)) (node (lf 9076798002143725928598) (lf 134154580099188) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107209818288) (lf 8707800041680603316260) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1843359) (lf 900825489529700416) (lf 1843359) (lf 1843359)) (node (lf 125908377247941) (lf 1080980470345105492) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101272273) (lf 9002803816279254106120) (lf 15101272273) (lf 15101272273)) (node (lf 14093884494345342271550) (lf 1062950678941237296) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 872488965) (lf 3506487) (lf 140750240579646) (lf 872488965)) (node (lf 103915728511147) (lf 131952938975256) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 8265096220299510841420) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 140750105968652) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 1144008873956327454) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898670280) (lf 950352991003951142) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 1098979474081218580) (lf 16175194343) (lf 16175194343))) (node (node (lf 3691241495) (lf 94568940027934) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 900812292504485928) (lf 8523341879) (lf 8523341879)) (node (lf 761931) (lf 140752455336016) (lf 761931) (lf 761931)) (node (lf 7852679253) (lf 103366442401830) (lf 7852679253) (lf 7852679253))) (node (node (lf 774711505958748292) (lf 1144019866924613667) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486430125394151096454) (lf 9371810780636921724982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 936852085713534984) (lf 1892515) (lf 1892515)) (node (lf 141303419248833) (lf 1153029268558086192) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 1071986466303623276) (lf 13221601413)) (node (lf 130304812884133) (lf 105561169854488) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 1144027563506466894) (lf 61028331806735) (lf 61028331806735)) (node (lf 7181262891) (lf 1153055654421626892) (lf 7181262891) (lf 7181262891))) (node (node (lf 43432789794827) (lf 3506545) (lf 43432789794827) (lf 43432789794827)) (node (lf 169332575715364) (lf 7527172388865490616350) (lf 169332575715364) (lf 169332575715364)) (node (lf 134704738771093) (lf 1071972721200316458) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 846768000416923684) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253979) (lf 86869471944734) (lf 253979) (lf 253979)) (node (lf 21475369008) (lf 1080956277599633448) (lf 21475369008) (lf 21475369008)) (node (lf 1728667) (lf 846754804398145544) (lf 1728667) (lf 1728667)) (node (lf 8121147447) (lf 1153049059096592422) (lf 8121147447) (lf 8121147447))) (node (node (lf 127004935774343) (lf 112163273244748) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 7527172407557188288576) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 1062950679075455026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 1153035866970128452) (lf 11208351879)) (node (lf 12819243151) (lf 1008919572671741976) (lf 12819243151) (lf 12819243151)) (node (lf 1712209) (lf 116011094310920) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 140749837549582) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288440841) (lf 3473789) (lf 3288440841) (lf 3288440841)) (node (lf 105015642841255) (lf 927828392710619166) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 950367285460631602) (lf 974871) (lf 974871)) (node (lf 132507192074417) (lf 855785095276511268) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1810621) (lf 112161729380387) (lf 1810621) (lf 1810621)) (node (lf 1597507) (lf 105564659974208) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 6494001586253917896712) (lf 1810637) (lf 1810637)) (node (lf 1693419988264484952) (lf 140750106214442) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 57727649128457) (lf 1144037461594194016) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 927847084408291392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 8781289767206029213708) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 127555966795880) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1062977067757174888) (lf 1597573)) (node (lf 128105521160329) (lf 927833887449874456) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 8265096218100487585864) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500738633) (lf 855785093665898508) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 109962438189188) (lf 3473761) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362477609) (lf 8855193846986918133790) (lf 4362477609) (lf 4362477609)) (node (lf 123709085573325) (lf 950352990869733412) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 1153012774004375572) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074117) (lf 109964249595928) (lf 46730922074117) (lf 46730922074117)) (node (lf 172627486720026) (lf 9371765736944066543656) (lf 172627486720026) (lf 172627486720026)) (node (lf 8120901717) (lf 17181696188) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 8781695104366632828964) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 954868685058244672) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 123156846018656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 7674647250169005228040) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 855787295105073200) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1071964476071067716) (lf 1409392645)) (node (lf 95119232770189) (lf 900819985864507416) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1008918474770874444) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 8781505939988143390732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11610988683) (lf 3244397) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 8264961087021922041886) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 950373881725190182) (lf 679955) (lf 679955)) (node (lf 140203773485263) (lf 1062952876085444628) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282224791) (lf 864780749256523806) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117047) (lf 8855355982071061905448) (lf 140200686117047) (lf 140200686117047)) (node (lf 614427) (lf 140753462091886) (lf 614427) (lf 614427)) (node (lf 958565) (lf 882808892198256678) (lf 958565) (lf 958565))) (node (node (lf 1026915284114751620) (lf 918844280247222307) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1098981672299167752) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 9002947953457562779696) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 7231862348606289805445) (lf 3424585) (lf 140753864458356) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 954873077803057176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 1080980466855444564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1153011674090078222) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955787) (lf 3408249) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307581975) (lf 8855337962174994251806) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 116011094638640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722499121) (lf 1153012775078117412) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 900819992575541302) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956932425629850) (lf 828743704423596040) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800631) (lf 846773498377797674) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005875298439) (lf 113262784872526) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035269) (lf 8855337980866691924032) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 1153051256106614792) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1062952878098710578) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 8707908152260916215888) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 1008922871206674456) (lf 11476983951) (lf 11476983951)) (node (lf 5436465229) (lf 140751649439752) (lf 5436465229) (lf 5436465229)) (node (lf 130307900154029) (lf 140750105985038) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080049508360) (lf 3383707) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7010591510958326464662) (lf 954849990474891294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777863) (lf 140752455090226) (lf 1777863) (lf 1777863)) (node (lf 141303419347177) (lf 1098979475154960420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 123156845822019) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1008916279237279816) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271)) (node (lf 139654823035114) (lf 1153035865225297962) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 128104447402149) (lf 139651063988344) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 954868682172563520) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1153002877862707212) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 17181409464) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1099008063799459948) (lf 1597575)) (node (lf 8560118009301034123400) (lf 1144006672784883736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344237589254090412032012) (lf 1008916275747618888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 1071957875780075532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033287691) (lf 3162467) (lf 5033287691) (lf 5033287691)) (node (lf 1369155863667154984) (lf 864785697058848798) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 132506252353743) (lf 122607895871524) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573198) (lf 1153018271562596372) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 14295408787) (lf 123156241842200) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 7822284270745919422504) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 140752455188542) (lf 6510288921) (lf 6510288921)) (node (lf 16846348531) (lf 6567806593440074252326) (lf 16846348531) (lf 16846348531))) (node (node (lf 1368227) (lf 1080969471201902627) (lf 1368227) (lf 1368227)) (node (lf 5302198343) (lf 139649520484472) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 882806691161735176) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 1071960077219250224) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 1062963873886077008) (lf 4630683653)) (node (lf 130303739125901) (lf 1080963973643681816) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 1144026463994839116) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 8560226075896518934540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758472325) (lf 3211631) (lf 13758472325) (lf 13758472325)) (node (lf 100067571941522) (lf 7379562407478526738462) (lf 100067571941522) (lf 100067571941522)) (node (lf 1728659) (lf 116010826154026) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 8707800032884510294036) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573011789929414664) (lf 918841536971112478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833759) (lf 927833890268758056) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810635) (lf 828739306377019400) (lf 1810635) (lf 1810635)) (node (lf 16443654356) (lf 1071960076548161574) (lf 16443654356) (lf 16443654356))) (node (node (lf 10847144904496058220550) (lf 1080973874818842696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135164195684672269221896) (lf 927841586850152502) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1153049059767681072) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 1153035866567475262) (lf 4764803079)) (node (lf 8707709976289488437388) (lf 1144024264971190296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 1144037459111116896) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 846773496498749454) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892837519) (lf 3506553) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 7822338308443889827870) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 1044951123838697520) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 846773497975144484) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269901) (lf 918841537642201128) (lf 1269901) (lf 1269901)) (node (lf 12953559225) (lf 1080963977670688822) (lf 12953559225) (lf 12953559225)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 103366442434602) (lf 17114783975) (lf 17114783975))) (node (node (lf 22542605918217) (lf 116556286296131) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 6124958620587021942796) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 1153025970157371442) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2751668233) (lf 3359063) (lf 9003074071839315427408) (lf 2751668233)) (node (lf 16040419471) (lf 1080987063388209176) (lf 16040419471) (lf 16040419471)) (node (lf 6510223439) (lf 1098994316951322636) (lf 6510223439) (lf 6510223439)) (node (lf 130307497500845) (lf 8560226076996030562318) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9371954882630858309662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023635) (lf 17181597880) (lf 2023635) (lf 2023635)) (node (lf 141303419347121) (lf 1044938478649671716) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551960982613777367054) (lf 139649520787582) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 1008918478260535372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 846770197561163784) (lf 1826975) (lf 1826975)) (node (lf 25502253148) (lf 1153055656434892842) (lf 25502253148) (lf 25502253148))) (node (node (lf 101716168335497) (lf 864777994168942616) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214667) (lf 9371954901322555981888) (lf 5302214667) (lf 5302214667)) (node (lf 15638257831) (lf 7674593209172499939340) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 1071961177267748926) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3162407) (lf 1098986073566904388) (lf 155659)) (node (lf 128104984289445) (lf 1008893184392282136) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893197963) (lf 8265060189303468556360) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 828759097855049740) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3391835) (lf 1153051262549065832) (lf 110512261111943)) (node (lf 855780697633505422) (lf 139646433427480) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223437) (lf 140751649488910) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 9003056021156922195982) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 107212987154456) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 918828893258481704) (lf 12886417590) (lf 12886417590)) (node (lf 2023623) (lf 129756533588076) (lf 2023623) (lf 2023623)) (node (lf 141303419117745) (lf 1153025969217847332) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12819095695) (lf 1008906383028650038) (lf 12819095695) (lf 12819095695)) (node (lf 125908377215173) (lf 113261241368654) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 7231916385199915925512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1720444884563640414) (lf 882806693846089776) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1597587) (lf 3359031) (lf 936853188714823742) (lf 1597587)) (node (lf 15772000427) (lf 113261241024536) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 8855365009061525962828) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487591464) (lf 1044938477039058956) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 16174686377) (lf 1008900885134966814) (lf 16174686377) (lf 16174686377)) (node (lf 1008921229322191048) (lf 1044957720103157796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194347) (lf 882806691967041556) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080579607) (lf 8053612568) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956087) (lf 7527172394363048755240) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368585) (lf 1071972723750453328) (lf 14564368585) (lf 14564368585)) (node (lf 8121131123) (lf 7674638259462424887334) (lf 8121131123) (lf 8121131123))) (node (node (lf 95119098552453) (lf 105564055994432) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503843527) (lf 8265006136212335362102) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 140749837500424) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 1153025970023153712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 1071984267280367720) (lf 13221568645)) (node (lf 130304812916909) (lf 954868679756480536) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 9371954909019137376334) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 1153049057351761932) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301723147) (lf 3441009) (lf 5301723147) (lf 5301723147)) (node (lf 7852154917) (lf 8855301933377975222302) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 950373881993625642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 6272640672762163413028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 1080953531370700830) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 8855446054063609479208) (lf 21475369022) (lf 21475369022)) (node (lf 1826971) (lf 1152998479547695112) (lf 1826971) (lf 1826971)) (node (lf 8121147507) (lf 1153035864956862502) (lf 8121147507) (lf 8121147507))) (node (node (lf 15503532199) (lf 1080976073842098252) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 9371954895824997842998) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 103366442500146) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 1153051259730493502) (lf 11208302727)) (node (lf 12819243175) (lf 112158239719448) (lf 12819243175) (lf 12819243175)) (node (lf 8781650092566125297806) (lf 950352988990685192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742797) (lf 936849887092932622) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288457225) (lf 3391869) (lf 3288457225) (lf 3288457225)) (node (lf 135802505339063) (lf 7822347315643144585246) (lf 135802505339063) (lf 135802505339063)) (node (lf 778263) (lf 140752455073840) (lf 778263) (lf 778263)) (node (lf 132507192107185) (lf 846774597486788644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1810581) (lf 107214598930486) (lf 1810581) (lf 1810581)) (node (lf 17248559289) (lf 954868685662224448) (lf 17248559289) (lf 17248559289)) (node (lf 1843421) (lf 8560027915313891016712) (lf 1843421) (lf 1843421)) (node (lf 1693419988264583272) (lf 1062952877561839658) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 26940786647049) (lf 1080987068958376032) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 7822347334334842257472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 7010402336126691033100) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424537) (lf 104466222612542) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1071971072872398928) (lf 1138821)) (node (lf 101716705222793) (lf 94569274605592) (lf 101716705222793) (lf 101716705222793)) (node (lf 42336231399437) (lf 8265069196502723313736) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 828760197366693900) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 900812293645844612) (lf 3375457) (lf 1153055660864077932) (lf 900812293645844612)) (node (lf 1071961176731336846) (lf 7379454321087469649950) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7583965257) (lf 1062965520469164052) (lf 7583965257) (lf 7583965257)) (node (lf 62129856897103) (lf 828752501322055700) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074131) (lf 105564055535640) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228276267) (lf 7379517376979811090472) (lf 4228276267) (lf 4228276267)) (node (lf 1777753) (lf 17181409363) (lf 1777753) (lf 1777753)) (node (lf 9445818464106941382832) (lf 8781587017975575740452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1843393) (lf 900827140743299136) (lf 1843393) (lf 1843393)) (node (lf 117111747289221) (lf 116559776251988) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821465) (lf 1153018270757289992) (lf 17248821465) (lf 17248821465)) (node (lf 141304358985975) (lf 1071957878195994672) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 936856487249707076) (lf 1409359877)) (node (lf 97318390292621) (lf 11543707672) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 954875279242330188) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 7674701295563557027852) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 7084369466302363254814) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653896) (lf 950356289538883622) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735759) (lf 140749837598740) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546515) (lf 107213927727134) (lf 10671546515) (lf 10671546515)) (node (lf 8523341855) (lf 7600977385056530694184) (lf 8523341855) (lf 8523341855)) (node (lf 761883) (lf 1099008065611399276) (lf 761883) (lf 761883)) (node (lf 8121131093) (lf 936849888703545382) (lf 8121131093) (lf 8121131093))) (node (node (lf 1026915284316102818) (lf 1144019869408149568) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 7527172402059630149686) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1044938476770623496) (lf 1990891) (lf 1990891)) (node (lf 141304291786976) (lf 8560226095687728234544) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 1099008064067895404) (lf 11074183301)) (node (lf 130303739076749) (lf 1144019866924613656) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 8855446078252865290324) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 1153002877996924942) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794823) (lf 3539313) (lf 43432789794823) (lf 43432789794823)) (node (lf 169332575715348) (lf 7600959365160463040542) (lf 169332575715348) (lf 169332575715348)) (node (lf 134704470204565) (lf 1098994318964588586) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 7674593222366639472676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 221195) (lf 89620801847326) (lf 221195) (lf 221195)) (node (lf 106115691421881) (lf 9372026945722454507560) (lf 106115691421881) (lf 106115691421881)) (node (lf 2056395) (lf 7010402333927667777544) (lf 2056395) (lf 2056395)) (node (lf 8523800691) (lf 1153051258119880742) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282290311) (lf 954876383787122766) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614601) (lf 7600959383852160712768) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 8781695088973470040072) (lf 7852564517) (lf 7852564517)) (node (lf 3178765) (lf 1098979476094484530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 1153051260133146692) (lf 13355835527)) (node (lf 16040583345) (lf 1080977167783411736) (lf 16040583345) (lf 16040583345)) (node (lf 44535523156041) (lf 122608164077576) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429734148749317144652) (lf 936852086116188174) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5435924489) (lf 3506557) (lf 5435924489) (lf 5435924489)) (node (lf 105015642841239) (lf 9371873817837565493278) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 950373882530496562) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363537) (lf 936849888569327652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12684796045) (lf 112161730093132) (lf 12684796045) (lf 12684796045)) (node (lf 565315) (lf 1144019870012129344) (lf 565315) (lf 565315)) (node (lf 794719) (lf 828753600028393480) (lf 794719) (lf 794719)) (node (lf 1693419988130267224) (lf 1153025969620500522) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 97318121824421) (lf 1144037463741677664) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 9371873836529263165504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 1152999579327774732) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 129754990051436) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1099005864776204392) (lf 1138823)) (node (lf 6789194545579406164104) (lf 1008898681950502936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625468997) (lf 8855392028460266979400) (lf 59929625468997) (lf 59929625468997)) (node (lf 66527500738601) (lf 936849886958714892) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 756691606870229022) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595533) (lf 950356289404665892) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567834702) (lf 828755799856988180) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704458261) (lf 112163272884248) (lf 5704458261) (lf 5704458261)) (node (lf 172627486654490) (lf 7379562412976084877352) (lf 172627486654490) (lf 172627486654490)) (node (lf 5973385241) (lf 1044951124778221630) (lf 5973385241) (lf 5973385241)) (node (lf 16577896691) (lf 1153049058962374692) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 1144037462198173792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1153019370268934152) (lf 876647) (lf 876647)) (node (lf 141304358887615) (lf 936852088397889584) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1098986073835339844) (lf 2483134469)) (node (lf 130303739125925) (lf 918834384642424856) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 9371954907919625748556) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789159081) (lf 1153025967607234572) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13758472331) (lf 3309933) (lf 13758472331) (lf 13758472331)) (node (lf 450611) (lf 8855256897381701435422) (lf 450611) (lf 450611)) (node (lf 1745107) (lf 1044957720237375526) (lf 1745107) (lf 1745107)) (node (lf 17114718443) (lf 1098981673104474132) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 878307491057238046) (lf 12282159239) (lf 12282159239)) (node (lf 17114341567) (lf 918826691014000680) (lf 17114341567) (lf 17114341567)) (node (lf 12765570287955020955674) (lf 140753864646772) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 958549) (lf 936852087726800934) (lf 958549) (lf 958549))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 140750105935880) (lf 1990819) (lf 1990819)) (node (lf 1157564758318907584) (lf 1153035865627951152) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1105927) (lf 3457353) (lf 8560226103384309628990) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1008916274136809496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 1144030862041350228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 7674593210272011567118) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892706443) (lf 3424633) (lf 13892706443) (lf 13892706443)) (node (lf 11437260579116744491030) (lf 900806794946347038) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002017000365523092) (lf 122608164405296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 7674611236765148987428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 1144021518340046878) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 927841590339813430) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 846758102933078024) (lf 6510321749) (lf 6510321749)) (node (lf 7986798647) (lf 1153018273038991402) (lf 7986798647) (lf 7986798647))) (node (node (lf 8486322021408760414342) (lf 1008922877850550356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 900825486644019264) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 1153052355618258952) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 1098981675117740082) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3473749) (lf 8781695128555888640080) (lf 1122313)) (node (lf 16040419495) (lf 1080980466318344216) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412361) (lf 950340894631034892) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 7674701296663068655630) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023082331226124) (lf 3408255) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076653869361651925158) (lf 9371900839435329765406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023641) (lf 116011228921918) (lf 2023641) (lf 2023641)) (node (lf 132507057856721) (lf 140749837729828) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 123158389948512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 1080973873275338824) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (node (lf 208914994790492) (lf 1153049059365027882) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 101716705222823) (lf 756691601501437976) (lf 101716705222823) (lf 101716705222823)) (node (lf 7181279307) (lf 9371900858127027437632) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 7674584201973245181964) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 936853188446388286) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3326257) (lf 140753327554668) (lf 1204363)) (node (lf 8560118009301034107016) (lf 100067101294616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 9371954905720602493000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 1098979473544347660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2885902347) (lf 3195235) (lf 2885902347) (lf 2885902347)) (node (lf 11879686313) (lf 900814494077878302) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556937) (lf 116011094540324) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541540430) (lf 828760197903564820) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14295408773) (lf 123158389325848) (lf 14295408773) (lf 14295408773)) (node (lf 4362592311) (lf 8265006128515753967656) (lf 4362592311) (lf 4362592311)) (node (lf 8120901705) (lf 950373883738456132) (lf 8120901705) (lf 8120901705)) (node (lf 16577880243) (lf 846770199574429734) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1080969474624847936) (lf 1400995) (lf 1400995)) (node (lf 6912811079) (lf 7379562420672666271798) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 936849886690279432) (lf 1925349) (lf 1925349)) (node (lf 9445881521099734106334) (lf 140750106263600) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 1071971073140834384) (lf 4630814725)) (node (lf 103915728511141) (lf 100063611633688) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 8265096221399022469198) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 8707800028486463782924) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053122240674) (lf 7527136360068471586846) (lf 133053122240674) (lf 133053122240674)) (node (lf 1744981) (lf 116011094589482) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 1153035863748902932) (lf 17114718415) (lf 17114718415))) (node (node (lf 1261056275853262868) (lf 954870333990141982) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 17114325151) (lf 8265096200508301541416) (lf 17114325151) (lf 17114325151)) (node (lf 2056413) (lf 846753704886501384) (lf 2056413) (lf 2056413)) (node (lf 134706416615636) (lf 1098981674312433702) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120682653817520134) (lf 109959216431139) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754491495030974873608) (lf 8265096208204882935862) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315726437) (lf 9002893888271801679880) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 8781713125362212110384) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 8707908142365311565886) (lf 2617368583)) (node (lf 11879669927) (lf 927853678659469336) (lf 11879669927) (lf 11879669927)) (node (lf 113813078204559) (lf 1144046255204139120) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 7674638246268285353998) (lf 15772246187) (lf 15772246187))) (node (node (lf 927828394254614662) (lf 3539321) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957911) (lf 8265060166213724373022) (lf 101717107957911) (lf 101717107957911)) (node (lf 729111) (lf 1044957720908464176) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 7674638258362913259556) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1548443) (lf 927833893154439208) (lf 1548443) (lf 1548443)) (node (lf 12953559217) (lf 100067101835318) (lf 12953559217) (lf 12953559217)) (node (lf 761941) (lf 6493992579054663139336) (lf 761941) (lf 761941)) (node (lf 17114783927) (lf 1098979475557613610) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112241189) (lf 116561319755860) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 8265060184905422045248) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 6272532573176966791180) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 8707800049377184710706) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4899151881) (lf 3408215) (lf 1153051260938453072) (lf 4899151881)) (node (lf 12819161231) (lf 123153356161048) (lf 12819161231) (lf 12819161231)) (node (lf 7583965263) (lf 140751649472524) (lf 7583965263) (lf 7583965263)) (node (lf 1080994218402152652) (lf 8707800029585975410702) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1080950780041494558) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 116011631607876) (lf 1728663) (lf 1728663)) (node (lf 132507057660081) (lf 1062952877159186468) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86441664369572064459407374) (lf 139651064365182) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943859833552900) (lf 1080976072298594380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 7674611221371986198536) (lf 1843297) (lf 1843297)) (node (lf 208914994790492) (lf 828760199782613040) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 128105521160359) (lf 900806791724777496) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893214411) (lf 1080969471739166784) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 1153012773467504652) (lf 16577847527) (lf 16577847527)) (node (lf 3227941) (lf 140750240546878) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39743 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76416e8308900f068400c82c0837706ec16e9146837706ac6b28193037623843fd8dad225a069401d80371ab205bc6a141bb9ae636248a38811100e06ac6b2819305a206ec0dc85970be2001402f8dc71aa2088c13e8d7ea28f068415e81ab1aca04146ac81a1057e1c6c1658dc8837706ac6b2819305a20b746b981db037545160ec830ca2831754882513f8d8618ea89ec5270a1944ee370863ca25b06ac6b285bd0b9e44b2267c4cf0e8543ee16e830480e701cc0eb50cd80a24332455c8d1115543d61d7840b223d425640a87c321e51eee3dd800a8f7f1efc0054dc591a222d21ccc37108760e626dec36f0b9a13041bf4437886e10a42aa47ed82861f2e3e587ec92db153c22241b3833617640d948b98bbe202e0cd81b28f7b01bc286471586e20e620d6c19b0096092c0d642b98c92065c15c41b58bc606be0cd81ae835706d40cd87150366012c6a1802b03561a246de91411b5a08cc1268d7f1b8a44f404c841921f6088a38ac1ab0e2a350c1258dac8e2b06d42ef913f1afe1c546c485d91b863714369913d0b7a1a246de91410573026420c9144835706d40cd81af0bbe06aa0dacd9f0f7a066c15c85e3036a00448808d951b5a202c6bf830f1b720d3c18d480b8336178c0da8011220236540278d590096014c00782290caa202a15ccdc90572365445c8dac8573082c6e185c103e235cc2f787bd03b245040cd82b9056e0b246ac804f036a177c2f28dc51b7a0dbc4b68d7f0c9206ec2cd880911c6227a4b6d095009e066c11480a512d922e63de88b90f7a0c0418d48b9833643d23dec1d922821c546c4819b227635fc8a38d951b3e07c41058d731b8617bc6d6824b049a350c6e280990c9216fc36988b904460b4440882bf0f7a1c6c4538dc90e62188a8a4c1052201451e89d8d7f22820adc6d6824b049a350c6e280990c9222e46cf51458cde22c43de8811044522e66bf81d903e2082c6b98dc30bde06ec89582228f931f2445c514391c2201a8a0c1951ae645040f88d9ea283065c6bf819b227e177c11b81aea27f44ec0d546898336014c2f281b28357371438a8d89033643f40d781ad1b7a17640258dc31a86110c369841916fe1a240d582830e1544f66e287151b12066c32286491b8e35fc89d81ad009609f4344513b846636b289cc8b10cdd25be20580b2901736f46a18dc5088610644b747c38f86202a4b6c19b036a17946de85df1b8a1c546c48d43088610644b68688914b166c3e488a4a26f19fc89ac6510ca615520b8c1710aa944ce14e9131900e238440d512f826e0bf2896cdc9220b1c6c39d4715a20a1c546cf512b9012204e4718812a253178c892c19b2249449e0cd81b4a24b012c0da5123854e0aa45825121a22a1f3a88fc37100a617941ca511d86e2014c2f28396a23706540dd51198f7a201c0dd5117833617640d7511591c22042224c4f905f9110e224853d0885444e1b88399005215b42018444a22343140b9510f816622dc3e9c88d0fa54436293910b8ad6135287dc8110f7a43ea884c7d1220f23444255105847e36b2880c71b05851c56101819b21fa36f488081af009e35640258d43005600441b7819b0b4216f42ec85df0bc6370c6e28dc9083213041bf884710961ef43e18807113a1f4438a8d7f22070264059471584ca098c12f8dc71aa235cc32285e900be06542cd81c10e2a0b441608d94a203080c87fc19b035943f60cd80530bca06c2583c8b50fff23443ff496f92de0b146cf8d65160e06d40d78d89041607c40d58dc2960f367c10181af035a167c007822892db0a4c305896f036a177c6e2827d0da61c2c5bf41ab9ae6182c14981e3160e17bc4b6896f002200ac02581ab1a861a2487e8d7f04fa371c3668b7f0e16195434350fd813243ec3de880703760b4415b82bd1b2943ee3e780b291431f0c450859aa1f319bc87bc81111c222c287ac2bd057e00442d081b48d13350c0718d508d0b1a142cf8688a1e7065c02f81bca1e31f64876c8f50fdd304657f80cb189130168768c05181211d46084c05891211fc60250ef8342054c16150ed891e120c23c8c269d673bf41658eb2a1d7016c2f781bca1d3087410b85d90c71439e0aa80ad0aa9439638d90e38baa1ce2870c34b21bf235c46c883ca1bb15dc2c7858d0f3e153c23150db91b6436646588568c8727fc504861914151906321859d0c81435e2bb84b70a4a14326b3c1e303b6359a86ac577092a0ffc23250d38af242e2763c1950326065c76350d187b20f2428650cfa19e1b5c36a9014a19f3e2c3688f8c87e3431c3604159a14a06240ac802887d70fc427a83eaa19b0dc426785e10731432e0cd85e5036943263ca87b6a18f196432b8554a18b054c0aa8028a1872244314c8e910e5189e31485950c4d43060ac80aea17f23a4448441d87ea107285ec40708d51e6e2bd850d0f361552273c4ed09ce1e2285dc57907420ffc2498464a1730e8423450b7874215dc24c8464a16b15dc24f85650b2542ce39082c2a163050c857c7ef11ea1f8a856c575029a05ec855c78921531fdc44c88fca14f17a4325869aa14b04bc0ab8188a147175431c50a1856e0b6284fc5230ed1427636586c72089426e2b785110aae161284cc12d02f1425e2b784910a3a1622053c51d0b01028e05180a70aa942562d9859f009e06d2849c1930349) (ReplayFast.packedGroup 6 0x232c44c88570fd60f0409d83770216134a473c5230106187c0a1915f0ed921ce3a4857309621454397876511a6235447a88e911e621cc473878709861ddc34883770cc619ac5b28b6307fe4a262b28495087d4a1e3598462a50b23543b252838aea049c0bc528188ee496293fc10b027549f68f08142a4f7042c8e947ef89be1fba93cc8390691215646c8854a4ef478c09d527586063fd2939d24d028549c63f388d9107a0d1a937c4dd234149b635990b8a43b15cc90e526b91ea15cc4798788a4c715ec3589262a37315ec8dc52698ae60cb43aa8788a36b46d426f84dd2155499e25e850ca1bb1abc86e525b8102496a932c74d0ed945862be833d22c1498e19f87a2a4c3051442850b98afa037485c44c58962131292fc7332301486e2ba921a8fdf15d41a58839107a23d446c87ef11ae05e4276876ca4bb186c7de525ba49603e442a88d90fb549661ce83c2a4af235c46c88c690cf11b42ba9203093a128c92b8b6116ca2d8c42880cb073a0fd447a8866a4af480c24e8b6124962d923e2c00b111a1f128d1c57523454956093813ea4a701f40a151f788da11f42438b6523ee2d8a8ecc3a123b135de86c87e890f3226443c47df908a1f7a6b4cdcf1ad2077c6bb486790ce114a0a2c8f510cd04ee0a284df027549462508442a49f04fc926d1e11079474625b91d0a2cb12dc8b2524b8c3e147c040839d08f20f0a924c89b248f210c1a648c991962322922c1dd1b05476e24d90d296131d2491f4b058aea476a544c76905ef0bdc4734a0f9612063c5848b05031a2a24507916d8642049c8b65243868e4884920d197107548fe19790ab8ae642aa91ec7312427148c909523ba4321da28d0c573234148e628d91738ade156c3989172a46f0ffc2aa4b0b8aa2111a584cb0b161248d6398917aa4670a0c918c30d05f948be35887b8a45b225c44c88dd23f148ae05e8172a3eb15bc2ad91f4a453457c3b442f791d2235217ac2f50a160bda913c12723014896448922391d2239c910c7310ef547a68f48764a15742ac0bc521f89621cbc263516da2da464290ec7490646468290dc7f702f145a68b48348a43318a446a52178e661da290ac749230d45ee2b7851b0ab645ea886c4b72219484e09f915f213d20a616c8315105220c64748830a4230104061482791ea209a907c8d50ed1483635b9206a41715bc46988d711ba23d446c88990fde224c3f5817d0b1203a40a151938962155c84d8733232548268d588d290fb23d443e84eea40f1d643ae85baa40b1cc484f510b896e442a901c577094a14a42c952018d9a1db2421c845108547fe47d886d919621b28fec07f028547ee03f8da6a13315d41989098a3f31cc43b451f78d5e0e841ff8462a1431d3485051f58f1246b42c251f38c3219ac82251f18a3e18643b651ef822e04f22c0c519091616028f6c5fd0c7947ae03f914aa3d313a41e151e78aca128c2c950a980fe04f284cd0a9213146fe41c884111ea22643f78897237e05e28d1d1a3024e226c0bc87f9908a1fe28f2c2d91057236441551e39126478646c87e6a3bf19ac84751dd8ace474a8bec347029a20e447a917ca15342a48d351dba2da05e28cfc327233e46a28b4d16911e547663578462a3af04ac195851d0ade05348e38178a3ab1dcc3b885baa35f12ec3b887228fef1fdc8d7834889ab12dc2b484d4a3a712dc26a51d1870213428e7c5d30d01473625b84d0a397226444b51c9820a0af28e3d0af027d47160939190a38715ec19f86b10f4902561d2850c8127024c0068094a27717dc2e9913aa3831a2c36e51bf89be16128dec6b70d7616ea8ddc4b1022e131a8dcc6b10f3d46de35186a90b7546d62b991b4a2fb15cc8be51b58b0a223c47a917d8fde23cc8be51818a2e12c48c051b3868e46c644b91af913221028c1d18310e546b644791ab91ea23ca8d4c5730eaa0c9c3c451a78ae61d541988788a34b14bc3bd51a38a3a16128d0c789233f23cc47a8839068d46760a68575025a0adc1958315106223a43f88178a3370e841f75199a17e1dea8cbc8e911cd465628b84b10abe045c8c05193a186131a8c8c575064205340bc42cf856e0b3a8c7c879113223bc3bd518d90e6214e4748852a3171dec85f909a90eb236443a51898962144426390c32135461e2b9877b0f124616473918391d223da8c0c4c7027e45fe43988e90fc945f60bc84ed0f1145ee3bd8585217f42fc4735179819603e28bbc7250ef545d644c87f6a2e716148b8c76922df225c44c88dca2db0d1c8b5c7ef22d323d441c41a5807e06928b3c5270ad6134a8b2c5690702134a8b1c5230285181e30386050a1945863af87a080e706743038072a2bf23748aec8990fd5133e2f084cea2b7174c31d51598baa18ea8abc5d721a218fa8a5cdad037636540d58d65058a452a8aac655014a08f411441bb8376367a8a9d0ef0aa945260d09148a2a3192c896514f80d614328a3c4f509ee4372896c09b0445446688a87fa909b2234426443da2861fea215c42b087a15526b9c5db0e7506ee0dd8d7306ca372a6b9c1ab1aca064c8a382d105ba35cc896914f1b8617142f781df034a44643fd514f83764536108830ca29705946ac512d8356359401d80371ab2350c0b78dac9b8f17e42dd4d7f874a00a2408c36f09820df20ddcd89035635940dd81db1ae6)) (q (ReplayFast.packedGroup 6 0x1cc492d5305a60a2882978cb6d0b0a288431b91c907020fac3928089010e46bc9788b52a60b36546b282c5027544b68b28089010e058c896525196d2156c510851d0b06226c3ef8893113a22448cb815116da1cbc95992e916a60ddc09a925116c201fc9808189018a03d405884432607198c3c05301863a0cf45b7874923e949465b48a210a3a2db497483770ab6160c449889d25662d4c397889b0fbe22448cb85850c6e0fac03b8089010e4bc406280f524a21e0297fc39d08a5221e44388a8a5eb2da45b5849125ea2d8c342866b0f7241fa97ed2cf16c94bee0238392a5eb2da42ad8a210a3a2dac2488583112621540c892f516c201fc5b6861907860e6c1ce8b6507fe037423252f99ace023297bc123028547a630c91e8a5eb4bd45b3838111c2058c8a852f596d22dac24884bf16da1ee4979c72f0e7a420a978c13512d225ac19c8158a5df0ddc26148e3826e238a976c6bf0f614bae3598466a5d3155c397909b2187430c26152e7911e43b40bb52e5a35a4a3a971c5530f4d4b8641390a0a5bf116c2aa52dd8baa428c96dc5a90e7504be0978028a5b31d243c452d78cd61b6a96ac51d0b114b4e2f08394a4334864261474387fe118a39ec7430b421cf2907c5170e5e157c26391810c5213b490752d1865642aa967c3f508a54b3629a8452a597171484952c98aae1cbc963c5832186131a962c12f02114b0e3e28888a583175c1ca52bf8d8a114295ec60b0c320fac5b052bba2fe04f295cc1c3051d44be0e4912ea5634ac43b24ebd96d62d8c342866b1d794ade30592b583860872959c72f235d4a6e94d8142a197014c865529ba3c24a6a958c4e907754a6e4498588a4bb0fd4228525ba35e2d4a8ecc051072946fe3318444a317070c17a5189884a1552896c441023a100c01451138f821f42875c117144142b61d083e69acf010c02384d2961304dc47ac0690a1923a62b1859291c704c401448e18ad20e048e484430882176c200868091b3014488948d78ae24a6a468c47924b5232e2ad918a8adf15bc8df41598afa0562461c14d1611230614b925c9177155c8c448b3865e42b2457c49b23b106962e881a491470654896489983c2359a422c1e521d505ee2ba817a837306540dc45898ade16220dec195037907060ca81c08447065c111437b86de0dea1bec36f06f90dfe1b7837e88a715c422944c78962131a261c4b10985161e2b785868f1315cc3c4417f8aea05fa0bbc57502ed05f62ba817c8f1715cc3c547878ae61e1a22cc57108b1115e2b8845688a315c422844558ae21152412c8451049221644c888490ff226443f4859913221623e0c8d10f81221e47188868f7f238c3df484991c621223fec8e30ff9227e47188b290c7232c43147dd91961f72277c8d909dd227646c88d690432364410488191d2220242fc8e910bd220e47a8882905f23d44174837906e230a446c837115d213e41b884e8faf22343eb47cd911a1f323f0c8c10fc1166e470859a8f7723843dd488b91c222ea2cdc89d0b352226451859a910f227c2cd4537911614da442c8890a6d220e44285369103221c29b44ef910213ba43fc88309dd1f1e43f84ee80171f1c00547c18f82002a957c749247f053491f41bf832a06fa2c0c56f0b014a1e2ea873aa4db04b40bcc57502f1474628e85838ade160a8e4c5270ad247423c6c5730f1946be3a6909ea2cf126c9365155834247228a8c4b722cd36f601e8dbca203065c8a850dd8342440285ec579217942ce0d090b287230dc41c8439786e20e5a391c4bb0e45042625e81088363066c0d841d7833a075a2c9c5770b25135e25b84d689a712dc269440986ea10221c9c37107250e561b8839488cb15e423243ad86e60eb2114c19f0451119e2bc846688c715e423144698af211a2235c57908d51e9e2bd87a68f3f15ec3cf47a38af61e8a6b2c1ab1ac936560dd8d948587068416142c183420b0215ec1a105790afe0d082be8f4315ec3d047a58af61e9285ac759235d42960cf915491cf14a485a47eb8afa42922c2c7eb0b09219e2bb83ff250d1fae5108a0f16da4abc03e92a301261fac03e92a316c2159c2bb818d153a049c43388e70b26372c3a2874909ea11e45b790dd16c91fae03e92a316c2187c29187a916de1d243f5876ca547148c2b392030f521cc45b792a30e9248a2957cb6d141e2dac30d8a2100fa148c95687eb91ba22643f592a3831a4a8c0a152ad8e621dba955c04708814aa60a892a7826a4a9619c81898afa0622928c66306ee02c420c925116c54a8e0938a9ca3ef15ec8fb52a18746143294fc37907794a76242866b20fd4a6e0bb853508a54a6600c8120a3c704ac053c51d0ade050c8f180a6a5231474948909aa52f0ffc22252918fda226a44bd2090ed11f9e020808a8b0b28845b68b690ab61cc4507851d0ade161444b88931132236446e87e725214a562ea8739252716a431d52918ed213b4929525f822e497a041c61f0105479e2bc83a10a1937161658eea91e70f44286484b9b8a212a432c8ef1132219242bc87911dd214e2bb91e689a30e7420e83bd10a6217a1e0c5d90c79020e25b80830a4623cc27684e902861fa43f588cb1132215c46e83c10ede0ddc39284d0a51f15bc2c2528d8e9a1da2945c2f70ef52c260938b0891e712dc291861f11ce1db427588db11ba) (q (ReplayFast.packedGroup 6 0xef2323c64725851e0644886290b17157c08b90ea8b0b28842c28b610a4201fc2c5878108da2d8c5b3856b16da2da42c6849d031a2d9454e839d0196049c97e885523c20ef409e931386ee042c2694b6d944216145b0878108da2db429093118ab64bc69128582a5db148439284d725d30ddc93dd2f107792d8e2af8b6d0e5e2d8c93d8b6896c728842c28b610a42162c3c0846d094612740c68b6316ca2a741bc839d0196049c261887525f949ee51092ed0f01448e2a7844696a7072c3b086088b0b162c3c084a516d2288428e846d09422d8c2ac8583112622744489197111e46ac0a2849b16ca0fd40c881510b0a18dc97481d916da1cc48d78b5324f6031422a868b0eee448c3318708a5d31e042c8846d14422da428e85891122465c2ad922116d94b46023808ca1d71cdc2634d318ebe0cf43d34b6b829a4b422c5c78121d616342c8858b16d616145108d3116c201fc5b6861926262d9424a8b630d0a19ac8438dd504264ba49888fc11c922d9c0718d671d164c56031808ca62728846988b6100fe14845b68b6b0c321e04875846d073a0f0c42890ed028a235c0c68a9ca55b1d2495648d7824e032c46b5311897e0de497d906e9a631e04875849f0d0a2db40c68b6b0f0243ac24f8b630cd61644698849916ca0fd42b08571153a1cc43bb88e5261f0534441530d91021fc2985c86d0fe902560358094a5ef045c8c052ed88da47de28e91f6a54b11743d350eb96d643ac5b18b690cd6288428e878108da156c2c18891232e2db43988776a1d71e0487584ad0f0211b40c88b69144214742ad858316c201fc06e889323c2054498392f7254a2d4a875cb69144214743c0846d0ab6160c44991e1113a43ac5b3852722ca4724085872516da4b2609f92bd89da1da2875cb69144214743c0846d21d64b245b652ad8d221e1a951c60b07d945fe0238041088544b68bf813aa0fb10042dd4fdf8146030a75ed1ab234d3a0e3af833b0f412dbe3998117242523a629288e892d316ec352c4050d4a118a439c6450b7e1894433c66f113e22a23c0c96916c2219c5b18483144201fc3c088730ace2db40c68a9d16de2d8c5b085931b9614945b3837925f641b2433c96916c21e040c68a9d10e63a0c27a85250b1e3af423c886716c93c363a487869d7b2db49798b669d0728845b6885316df1ea44618b6e92d722743b4496994421e04439856716da148c0c68a9d024e1614294863724061ea45b7874912d22d8c4b58e8307dd25ae2ba839b07422d9423a83f50196114c435886f09de1fe4299817692d31e04439856716da480c3d48b6f0e9214a439885850c6e2884291818d153a049c2ba896912d644b45b3855f0f8e3a0e03b92a28f8f12c41f783eb07360ddc3e3862909852386021808c90e72dac3c085771442159c4398b67096e14944748b6d0f62148c39888e116c201fc247914b25ea2d4c3af92ec91c31e044398b670a4a2dac4708b63091221cc5b387810a4a23845b1856116d619ac3428b6d0e6223a43d884b71442063454e85670aee16144b4896b1d064c048d78b530ebe3af45848089218a3c348a8816520793c360448525096e15dc3af8b09070e0f741e590d7026200a4055855523aa1e440e586089d7b2db43988a210d0a2dac5b1866b20fa148c75e92bd25593af65b58b630cd61a141c38389219a3af439d91270e363c341628fdea603235497cd1970eed2386470816322c94bb658492f890e71e045b58873091e122423f8b6116c62d9447383ff07424bb42314873897e1e040c68b6b16da1cbc4398b630d0a19ac39e907c9d0739fc0658b650d7e434a439cb6d0e5e157c5108517097e2a742b38b6b26022d8403f8619229621cc5b7930306ee4c14741806301be02341ff804108813a0e5b58b6d16c218649858e831cfa175485185a90e714c2e0658b6507fe4c2635f8466a6070f148c6d18d09854c065b6872f0abe288428b812726024c0c8dd5305816e4c22981c0c510e243b40a68176a6032db439784bf21762d94065873d1d054bf63f9886b11ad4bd6983915f235d47be28b91eea5e313ac0a152e98082030c00b808ca4f704d40c4831d067a4b645b7525b8e4a49ea230d0c708c21022928c3a108c947de08b92c88f0306440a88a2116d214742ad92f523ee2d8c24385831122224c8cb889d23c22db492d878116c201fc9838b53260206249288b67260a15ac031808d0086011c8bb84d6a4a30de4974478194422da42ad851d090e160c449889d16da496c44d87df111e05140a8857d0b0a25a44b586370f022d9c25b856b0a4e1cc48d78b532602062406292510a1a0fbc1f3875f0eb61d8403b83870f6616ec07c90c705261c3a3c0c55b14421474243858311361f7c449889d1122465c39792b325d22d4c1bb930107d6062403b80c501ea10643c0525187360e8497e51f7a5ea2da42ad8a210a3a4944246847d16c22d948fb83ff07422dbc231868b251e223c8d587870e922db2928c56d25ea2da42ad819102a2288428e858512d225ac2c188911126226c8cb889d23c21f7c9288b6716da496c97880c5225a2d8403f930501ea018c058808d0086011c26b84430e4a4c0a896c56d0c6e0e04293912d07d54c262018440a5e32db45b4855b144214742c1889323c222749788b6100fe06249808b53260f04ac0a1525b826a) (ReplayFast.packedGroup 6 0x17c2e5864690eb15849f34823831e062c411830127b245cc8c7919313f6157c43a858aa3270c044119173231e4f64085919314764f7c2af9226a31f48d45df517390464f640c5873d06024554085874d27de4eec8b9918f0e624ed29f7c74d27b24eec8b98af0a773221447753b586564ed243ac87527714eee3a693baa7db08a413e93eb8ee61e9a9f4d0831fc20b1c78851d78ffe1f428c7c2b7177d208e1808823147e2f047edc5170abe1cdc8c7858a90470adc39e830122aa042c0c5882314f22bd48eb818f18a1208e2af8737059e3f5c411834f10f23f6c263832b0a2e282a9f3c73115114f960808138a533003494c53e38bc6449a9f0c00f003e04829efc733177d4f6628d93d8a38f049c8e39282a7bb014438a53db825a04ac50553d98a2a148c53a53d78aba131a9eac3df079a14329e9c5fb0bf214329e8d3d1279e146c291851f14ad4f4628885170a26295a9e7ca790a3a314239fc5e30e7d4f3642f841ea797124c22053c9832e06929e3d0551fb20b1c78253aba756160a9e2c5df049e449a850c12b21414f0e095813ea4771ccc2ae923a898b0de426248978e62225c3c453c18ed245be8b78582a6f31d243a68bc6a303157c39b937923024efe0938ab8a77b157c9bc53b7a76e23ba9ddc5150e5e157c91d52138256484a9dcc8eb24414ede8ae813e95132a2491051e5a4d20cb409582b70eaa479447c53b59fb60d3c7eb53b38742126c1f753b18922161a9d7c389023e45422f6c5ed07cd4eb63e4866ea75749ac44753a980fa04ea9c9c0dd21754de6095873723014dd61809374a6db465c3f85369801e023295ac2a525694a4603e80f8a45b02a4014520b810e00a22e6c5cd258545c606e846a97231cc4964405d8b0a063c02e4b8d8dfe164a5b3c49d0d661c3a5aec75f05612d66985845696ab1ac43d149758a7a164a4b8cebd111d1e0624b84668ed7019c3f345ed808e1c521fec3750aa901769b6805d07fa28a45158a2f14621cbc3a4917121350ff62c2818b07fa2e2c5538b97172a049c9c943fda6d22e3c5c883b18ab61d24916928e80bb16149b68b6700ba0cd43af83fd076228b21fec75f0b0a0cd41fe83b117250ff63af833526d22e341d8c7ab05631ac43d2405d831601745148a2b13f2287c936909a80bb062c02e8aa7154a4dec9d4937880bb4db42ba812700ba0ac45c58b5b16ea2e54258855f0e9a01fc39781430fc61f948ae887d0c52237426183b10ed50ac602e812726da0ac45b980a78ab6123405342b1824e1e042468b7924162d5202ec1270aea15ec9b683af056225c44ba8b9317162d6c5ca84b10abe1d343979181022a043c0a6932b0fe21fcc3148881113a478427784c307e61dac0a1805d115e170c2f6807d170618941fe8b57911a002a158c2b116b2156c936928e85632d743d581270f0211b423e9291141e0ac431b870f0d5e2e1c5ab920b8656482c959529180fa4a423c0c78127412d765ae8b9927534acc8b7909aa74f020407c53a589864e8e1bb8440a743155c2c1539f8d5e118a5b3c585031e2d9a9cec7370ef54e6e19b86bf0f494e662858188814f01fc0535397839e00a29cad1d50f3d49b6195814d111e43b493653938e922dba9c8c8f9234d4e3e0a6832f23694e2e3a48768a70b070c10c536b8c5e18d42dd52b7838a085a5b3c58526da4dac9c28a291716425c0c58893154a22748f08127271a4e2c5b38143054a01f45074b67a12e224c44e84910ab62e3c9a78b67141e1dbc03b92b6a71b1cc45c7538b94522d648d78b8ea71301f40535385a6da157c9c28a2b21361cdc8cc5387a32e1dea9c2d3690e6e045c2c5887b0c521f2c46a92c917294e0e35f828e91132224426837aa70318d41c183e6a6ff01f49a788dd26fb45740a1537b83162aaa9bcc18b15354dde0658176a6eb0a941b55373866a47543d052bb829a4aea9b8c33306d54dbe0f38f92a6db4db4514851d17154db628b851114554dae9b5936d14522e2c84b818b11262a9444e91e1024e050c03e8a0f06022d6439891aea6db4dac1b383630e7a1ccc7e28299141e0c049b68b5b14561d340958b6ea6db426c2488893113a1da43a691f7143d4dae5ca8a2f171e4da63c0909aa3c701f48f146b9909e201235ac6b90d6a16ea9b3c5dd0729436e3fc84e502ed1d9686d876496d704b45b5536591ca1dda9b1c0cb25fd4d8600680dea6bf21bc3fc817a90ff21fc46e532da65a05da9aec403088d4d6e3fc88dea6b3472c94753578e321cea9aad25102e54d4e28383eea6a30e84231534f8c361dba9a6c89d10aa4ac29a5c8ef2396161a9a4c3f511054d1e0268392a68b154422253438bc20e5a9a0c0cb02f54cfe1ce925ca67b0e5c2ee8444a677062499cc0d301b200a289cc59b22714cde0e28074a66b115c07386dca38305dc06280e7238211aa999c3ff08d54cc62f28714a65f21b444a532d89d6114a995c32b029a49b2994c691264f115c22a84eb0a6a05da992c3a109554c8e348878709d2115a990c32b21414c7e0338218a63b189498dc8a711161a6298cc50708d54c5e06588b2a47748ec26352bb865e4a0a928c04d0729215e42b8776a1d711448ff878696db1ac43d34b69a3c24bf25b3c583112622743b484ed014d2d9624d925096c70e7406592fd16c321541e14a9d822e4aec2c54a2190aa)))) (q (q (ReplayFast.packedGroup 6 0x46d619491b4906b0c5441a883122ea23dca5e47f78fee05ea9fbc46908ce0ea49fb54c991921b7aa63c7ab06d553163ae875923aa46dc3d1513d896e44f2a61d0ed0aea46440a684e51105530625b856b297f1554230c0ab08c12a263a48a88a0eb0dc42da85a30ad641d27f4cfef1c2610647f454258cd61cbc847528986e20dd49444ed38a4a158c8e64d758e5e422a6b4cd751ad207940f58ed2a0eb1cec8e64f4b8eea155278ac5130a3e277a263c72f098d3b8683a8faf0d9241da768c2050361373e4948619122935d66e78f4b03ba3c526aed42513cd22666ae8ee111323b440f38d74a6e30a849b854bd829a52ee19781798f1213b40bc5341865e4d02794c1510aa93b866ae8d8b1dc2077479454b9840e528aa5bc56b09a552d609a82fca96708c434154b182721432a57c99306f2265a263c55f10ae131a96bc48925ad42b624d90aca95b158c26946578bee195c2dd54ab8baa18faa54c01701850e6602685dd0731529e2418bd28d4f1ab435385baa94b070c17d542396461cbc58e4d338af215dca114c818af215dc6968d3328463202422c19510893266033808a98c7318c64c541f8096507aa51c5d92943012c0d8549f83d2283aa4ec43d037152360a69282994f15ec2bb87b298e70804a464c6398c631cc0f38ca698c707a4631549b8bfa525aa4cc2870c061b02a4bc6f522b5337e1f1808e9933326463581eb19bd52562fe81d6a923019c031828aa72f08949cb54838af615f4a419491065a524e1958acaa923520c2bd857d155e0cbc5d6548f902a17c402f87c303810ae62e482b8a91b17f487bc06703ad32c6324822298c707b46314c93a1ee4402632cc65196231ac0ee8c9898cb31940ed81e118c5319663281e71925522e322866ea91311348534cb7a912522c64981e9196d522e0f181db194d522664c8cdf03be32c25b5c75516d5521e0e38218a90b156c9c75483864615ec2be831f06422aeaa40c57b0aee1ed2a3fc57b0afa0d02a3ec32f164951ee1918a98a8f3016ca3154458c925112a3bc09b044506fe02d81bea8eb0ee431254738af215f40508cf8a8e31feca37d143223551b63258222a8d71b34a34c5e90c49519e02f9462a8cb017c0de54638be206f2a30c6750b75517e05080dea8bb017ca2dc5ef0379516623e84911675515e2c385890a5a136c22953a18a224e82a2ac4e90f114466446880e99f3018c06f4cd3a232088a64eccf919a607a464e545383d207ac6c154518062424aa27c5df046e1a1aa26c5cb28922c1e583866ea89717a42e29301289300dc849544787ae447a2cac5950b2e19baa22c09904453f2e1ce847708a53aa67548eef058a3f2aa21c64f0cfd1aae35583a708c5035606a90c0a8830e6c345846aa87f0f742eb8047072d50f628c84770b0550ee28c8588a87315b40608172a86f147c30c934ca86b11ec34894350f0e13742748583265e1142a1ac8fb11fa21b48e5845109b6160aa19c0470bae0f741ca5431a01a3e24369900aa85f186c30c8b28a4131d249044ec99de236840ee8f309adb232444a4d5f875e18e26aecd5f03d2078c0f68d5c9abf357c0f581df1ad9357e7648d5ea85b0ebc1bd542b80860242a14c1df03c63b72a13c6e122b550964f586191375508e21a84aaa843006c00e9206a83f177c0d852c78a224b1aa0ec4950b2545be04e83089d8b0b1c7624fcfa2de1db2764c1e51d913b9610290fe9d3f3f3c74f82cb1dc9506e0098015240d50662fc8762a82f0f9c10a83e8a82b1e8c3d2875d23a94ece31b93b2a82715642c154118ab212142c1540f894e5036388845d0e11502e0ce819b0435502602784d6a80f013c02984d2a4b715ac8e6497192e24a3a909c89d23c2496a8b2c52723924594392810b24254f369e688908a631fd443687f30aea032c1ce84ef0a62114aa02c523027d496e29191af24b604fa909c74d2425500e15f87210e3e1e82a00c0e71ce94ffe39d85e109a54ff60e38608a4131da49048786a7f712b49f984aaa7f31fac9fc818902b215441d48464a7f31424099846527ef101c01453f588d2119c284855103114fce2939164a7e3194c20453ef8a4e0fba9efc10900514f16024804d09a54efe90387a4a77b012c9e253bba3aa48363d0920d0f454ed628e928ea6433edc0768e44a6031894962c88d1009489e27c850907d9464e2e29093230310f40de51738e7a4152412c0110581208e3a693e6813b1cf404e82cf86ba0d9c3989054813b0c0404e8bc10316467457a409da2e6144441183010e6e1cf404e81170b1621ec41282cf1d6e0c645af409d947e062c04e5173831e0c048b98a7f0316314408b91808d731ae41bd415782ae4b128c7d3010ed145ce0c7830122e628ec0c582d7140d45ce0c7830122e6464c399918f2329464e0c58af0a31f04ac0c58ab4a2e7063c180812722e60b5c5df51738e6646525acc45d095527ee238877f87ea115216bc77f05ae4caa493c54f0f45248e09593be825f04cc097487f90fe1db2416c041262920ae3588708904319ac3be477f825a4c823abc11727791d460a984090aa9191e0a982bc85af45d441642cd96b205fa08cc3370f49027625893db124e248c50582b7029a0cac2ba855f0e6e0c544198835105e20844159175110a239416782cd05ae0b640bf877f023204443a88757013a) (q (ReplayFast.packedGroup 6 0x16bc39d558daaee35caab1c7190eea167c9ab54a180c6022a5b2c5e304825282167cb65059e2d94ac69562ab1f090c342558d96ca0d84ac3558b8386562617a82fd02620b0aac3c7311fe52d965b2873caaf308bcaaa55758bc255ce026871496cb063c5b250ef824e4dda177c2f105de14325b2c34302ea2d9433595792aea102cab990ef20a156163af87a4a6cb4c3c9b255839f26408c3669018ab030924342557f89e61552877c56b096e55dcabd867f0e76194c328910b221a135c279911f0aaa43bc9e3557986ce55cc3d79575068605d45b28359081655e43358feeaafb1c6c1fb55798ad655ec33f87732af155ee2ed85dd09ad55e6abb873b2886442c27b87a6aaef16842d7867eaaeb0d0c0ba8b650cd655cc20583190d0a0d841ae901eaae70d0c0ba86c3115f063c457530f8aea4c3aab8c5150a3e30529dbc515112d22be4578b652a56281c08585610a464f9c91084ed276d55be238941286630cc444b4b6585ae2d92ab6c5df224d2d96a958b64aaab02940614b6580162d94aaa8a3aaad71b8c1444b65915e2d94005523d8bc6202a5b2c12702162d943d5833705621d1491e55538a4655aa5b2c12702162d943a4923c96cb15845b29552912f1d2444b556ba44223bcab4d15d24a922be91a88af2ad2281c291874d10e955a616b88aeaacf15aca92d10d2a4955962ed8738aac71cc48125561866e40b29b9c3a908d522be91a800b115e4dcc55a555d8ad615529b9ca070a461584398922127ce2a2447288ef0e8a13a457e814510f20cd43d5858b0f4a2bc434586af26e62ba4569846f24b922be91a88af2aba28eaaafc3f3243155760059555aa5e2d74540552f8ac254ba457d23500165554457555b8af20e8489e5555aaaa15845ae9553824e230c2919553183d556639892290285555e2b593ffa7fe442aaaac8c316ba2d960a68561024e148c2ba922127ce239427190ed110605dc1f983f5018a2d9462353738a4e44348a8838720ea4dca457c561024e148c4578bb12aa701fc0a192230fc922be39885610a4615d45448bc7029a48849f388af11de138c44248af87e60fd44578bbaaaa3036c01455418e9a5502aa7c56b09ad553638486b3094d552e3459208aa930954061531fa63e087aa9ec0c5038654f29b9d3730e75551e2708452aa5f1cc4a97877aaa8b1cc43b353738eb616dc2d487ab26e5537624d94dcaa87182c95a55418a361da2a62d4c5056146668cc928ea98f0cd4a63553f8ce616ea224c4f708914c7e98f808ca72f0a3c9cb828caa7b1acc147553980ee4ad25aec3350f562d7290cc49b2431002e005818b2a72292aa9dc51b251e224c44e91e125914c961f6932507d5002e0058a4b001654e60868bf8aa6f17749ee50c386f241b24f2c1f913c3019c047448189020de486185828017002c57c810d14110fde2f1873a821b148c2b09526801754ac53e82d717861cc4093852313c227942ba8561029a48849f388e511de23ac271874b0e8e43b48ae889d110a05dc09f81430ece0fdc1fc80590226043403b860b00164ad44528617168d54d635f87a70a9e54ce233846b074212baa98c5db27d7510c9f5867eaa5f239419791ab25b154b62aa90c72a590dae150836aaa5b1afc2044b2b80fe2caa8fcc74d23f154ae2b095298a36549e912928ea707070c1529382aa4b447c26b52b586024ad2a91c32f2755497e17b8766a47f049c91f523ba47613b492f48218ac22084a90d2410691547e2948499233554762c89026aa3716447fb47ef829a0c843f79510aa330a54507551787ea032c0bb930b08a55456a6b92410699544e19491a0aa230534190921aaa1f1d7c19d87a705120a3ca87822501b6542c8e984d30bc24d5aa87c75f06761e9c144828f0ee2089406f8019026e543616182fea4bf157492f550b823a047c014526b8e920ca41a5926b1071482e294849907420f9c1f7804724155426398866b0ef1541e1919505a2d2532aa81cf9f0b223e5aa80d0510b2240f2a7fcf890b223e4aa7ec321024e52348579162a9f7148c3b654f99fd616447fa54f78c5a18cc8ea54f58d620cec14754f3853e070c4718225050d53c61b984b90a191d4600f84bd0ea1502e2d285ad0c72502aa77c26b04ce1e9aa4fcef71f26527c80c54eda012407c20c8e20a9d7167c2d3863ea9d306840ce82faa8630c84a1854e787de0fa4a72c5d70e29538e03194e18082023aa6fc15303420b042da90c4a42f145490b518d8a3e15841bc872f231a0eea3b3c76709ba1dba90cc6b326a1461e3a485610e62461a499c55d0a2a18641bc92190edd131e28a84c6926324c44998028a9b30c8ca6c54dd8d66434a239c47307ea19ac30c8860a9b71d7c3ac82c0a9b31d242ae872f230d4d363988a88a477148c08b923a90c3147c2b0872f06f24d34430841a898b15742625431863e0c8c55d50cfa19e50c28cac7372329535e2b08820a7db02a49f64a9d8a2e2a72a6ac52324a54bd629192f4a69f148c9a744618a7a1182465c737119552ce32a94b2a9a7010c04552c78aae4b1aa27c655289d4f3e9ec93cea4cb148c93254d18a464c1aa67c1f90ed5509e2fb9426a83b1594a0e54cd80ca4f9206ac40701a93b960228ee4a60b15b4982458b8a2e162a457c57b115d06960c981a4a95b1494a5654cb86464b62a5ec6910f15) (ReplayFast.packedGroup 6 0x38473050e1aa2213b487052a18ec24a82a87c0cb07ea543ab02c295168d580e11a95548fdf0a5c30d87eeac0317741c852b18a3e4ac2affc379206d57f62b0877aabf73f7475d82c51e0d571e0a683212b8e137c58255f987ea032c9b155c7864205341a38b0510c220f2239c749262d0b3e16784732b8d57960e1821aaabf126435f95e30a9e4d42aa3c14d06421fdaa97c5290932164aa87c17d26164d8aa1bc75f0676451a958c4c310ee18a486c88d525614c0e30d8766a1c343843b44821853620828e0c65f0811463614d834ca2d711d420e496ba2d605f2476c32925b1221606583f50ac215d40a6832102f61dbc3f884e511012186276896a88e711cc2b08321248511ce2718561110a292c33588ed148e12c439784732bca2912239c56709c62214525847311da291c29484990b261ec439784b10cd615849b286bf10c123b62718885149612242b088ed148a0fd4065922111ca0514aa3930e91db138c4428473275e12dc2948561121e244424c88e90f621d2c519922126da4caa430c3f307ea291424c935088e7138c4428a4b0cd612242b08a410a3e18644768a4708e60de4397918d10c22914a1b9303073613ac29a83f30fe6231c8e048ed89c622145258a410c32161433584890ac2243c48881752442239447690ed11921b6436f868b05260a64a978a13149e543c9958a32aa1f14942b381c32a1d10863bb886508414d8e23a8452a1b7120c1fa9362910b138c2b085670aea053486d866d149e1d2419792d9255e22cc47e84e501962214aaf8a44a1b7053427185610ace15d452084832a5e293c4ce8a4507ea032c1ce845310d221bc86d8880abef1d2445955f585be14328eec52523b957ce29483a109320fa26bfc3731afd57c68cb8778abdf1f6407b55ed8a4a4f14acf55eb8d164972544c5611511544e3a495128bdb12641d085290bda547aaf4c5dd0ba60f9aaf3c83d0695578e3af833b0f4d4c363af833b05614a0e05a88e289c745b427151478f520ac24d6c2a7093a2686359870a933b1ea4357849d228e164a3b7c57507ea032c23a951702ee1384986474b8ebe159c2bb91e70742126409b88e30b26431420385550f22118a336c7a92405138e33687310ac2049c291923b24424f9c47288ef11d6138c8ae889d261e050c3b783f500ee01fc3058be72a3e2f42336c9ad0ac2049c29185672bce4a0c33586670cda26744d0873124421d2c9f354c98a4601fc30c814322be1d9a941c7310ace579c2929075096e158409385230aee0534411922127ce2394477874509c643b4987915d250605dc1f983f5027e0c74062810b295a47742f093570e761e9c2aa85b72bc64ebc85b90c529922e8aaf1c5230d7e578aaf3c7a911d2480c24e8561024e148c91093e711ca23bc271930f22ba0fd40a1807f179d26b639895e70cd6199c33689ac93630a8c25286370e1526b63988561024e148ca97922127ce26b44d8874b91de23ac3a5874722ba22742cd814329aa1dbc453807f0c49579e2b081270a46463c3bb84e30e92239447790ed261e45740a6817707e60fd40a180c517de01fc85b8bd8abc715848c7877909c623ac44e876f2bc657961fa9364abc72fac30c8bceabc31d7c19d87a4898f045c26355df8ba618e2aeec12d1609572629f95c8abb71cbc3bd55d98aa205caaebc7a1245e1e9aa64c13729910b663a68523107220f4413889d23c20b648d782c9027d57560aa8554aba71c9488652578ece495c36c55d187ea051444184e124b9573e190832f17f957362d285b70e75572e3af86b103861e9c3b89588ab93154c0b941c98032072409b90dd05fd571e167817503215716025923ca5b7167496d55c391c65322ae0ceeb1f8e0b1475255bf8b4616d439d55bd8c0e075aaddc5a30b5618eaacdc59d2b353d2e2da85b106ea3d2aadcc5a30b5618e2adbc5a50b5a18ea5b2c20516c956d61188684ab6709047724cf585fa0bd43ad82c2992332ac64882c519e94cc60299330ab630e4c1c8911f008e175c10f55af8b3e169c31d55ad809e202aad5c3e30c8156a62cf85a10ee9554e08282c2a6ab15ac26b910d2af64d52914c5232452554aad3c0db00e9567e29291dd25a652b2aa9c523024e0502807c6c9201d53261d2913ca6b7066c0cf8252a69f0cbc1958bc6a5bf46bc9ad932aa583186483c500d85323e0a801d4c911d93bce1ea92c0859f1cc416748af81c605da167c18f059d133628a921e859f133416788af0cd6042c2b08ef3059e133439e809d02ca3fca779c4c70eee29d459f88eb113a4d3a70dcf8d20361b3c80644cd831e0b3c08e811f115e19ac2b0840b099a3bcc70d81650d86400c361908f2aee0b0c45c93c6a00756348284e1b8216386a779c3670999386e18082d72aa628ea266c8af0cd61b0c20584cd203e563481244cd859e22bc36187af02c6056c1ac83690af615ac25b866b0d86102c266901d1c36149c8e68387226d386e361840b095e567a266c56b096e12fc33586c308164334ac684cd2006386c7c690750826403425784ab075e4b7c77982992b454b7eac8857b0336178c903935725be1e9aad2c7710aa9568e01f85d106fa568642688030349567e2449010ab3b195433f559b8b4e19faaccc04f0241565e38c8774915f0d0c0ba88aeab2b0e9404383ecab27071410d55918b3e))) (q (ReplayFast.packedGroup 6 0x123461040fb86c20d6428e96d31126226c8f087df25364b8c35f93832bc6154c07d807f00fa2cb2971c3ff0a3a2ecc03f86bf027a11ac0858b5f0a0e4b8ca1c529b8f56147494d8c20854b15fc2568c132dbe2ef403f875f2296024c89781c3054a023414785f72bbe45fa95ac6bf234f4c643d241198f56046284cc70f085a1c2282dc4e90f1941662008660854b0ccc1529385256a44bc022808c871f156cb55435f8a3a425c2c4847d18910d760a691ab21da52ea1a8d23525d6156c1a8888f276a5b621a8d23506a24d0482c90ed06ba42ec062905a86bb48d42bf93d121da5bd42ad938f2cc62a1a1a8d23525d64d0482c95d906a2223cb6c96ed212e30821a8d23525d64d0482c95d9213212dc2bf87af02ea06442b691a706ba0d7c18c816502be0d4491b95a926ae135426b84f709f20e3c17c964d0e421dd42d38639263e527a8d3d23525d64d0482c95d921da5bd428c857f02ea06448d39663824e4a6a975d2352cc60ffc24b96f32432156c2bf93d1251e223c87692eaade7598c91a95d92de643b444796ed290a308ab7acc232576296ab79d2352cc6125c1ff92eba5d6416e0a6817b02ee0cbc82d5099829a5bcc876888f2dda2ecc84c8c22ade74cac51f92bb1795598e91a9059268311f4b69888f21da032c0a6934102ee416e0938a86a0b352146265057a0b6416436290568eab04b43aa44558196598c22a56f1871a4d5ab77c67b088d5bb6246943aadd719ec2508444add346ac3c556e7a46a2a1a994c0e31c45469e91a8a8309222a1c2bf87af2db2223c876814523564ca48d38a71147e57649ba8a5b1436190404980810c3a374ab72c1052b315b8e0e3821cac9b4f8cb269126adc30dd41b88446adbf12446244e5f9bd203b472f56dda536304ab6dc07f16595a363f18142ad070ffc9b950aba1565a0c5ea50ab89165a325aac7ab16a91d563aa90aa81f715b409e810b02e650e405880fb0532283ab6cd6d309222a0a966c14521da032c0be817b09d64b32b6bc12702f95b5628e9624ada7156c2c356398af20ffc24b96390e85487e28d921ea36346c42c456d1a0120edc80c56cb8c625b2ab67c04b2c0536ee0708dbaad9b13e417f56cb8c5616ea981c72f26055b2620180aead8f15b4060867d088a111c1c184ac87fb12e41fe56c5824e5442b61c6af0f015b0633d8444ad7f0304b5c56bd86520d1ab5dc48d09222f52b5cc44708860ffc25656b785461612b5ad6a102e55ace1ff8466ad6312442c456af8afe064290fc557243d5ab62ad96252d5742fc3be56a98642585ab53c4bd09760b02b52c3ff2c7211aab51c3ff092e1112b20c63707cd33d608e811f11c633d23c0c3ff0f0148de2bc9236a333156c8cc52398e9248e2aecc3ff0926576294dc48d00fe4a6a994c0cb2651549e2ad9526817b02f4b205149a7e645248e4555181ae5542b50c56d0aa20574223569f909222a2b4ed50b2aad4c9e0659326ad370cd49c151e980fe47a2b4cc56d018219f412e85e5088d4aae9558172ad2f007c85956958d7e5a4a973d2e72c495a4e1ff849326a14fb69f68288a623146c98856918ab648829bac33326e94b1e08b92c6ad1f1afcac2532d81964cb2975c0c525d557662b6838127e6058c2204119abb2141c3578118abb30ffc24b939ea87b57642204a2188ee2884a1e568389165a0a6e1cdc31e1607747a25685ad0a23dab46c47b179d5a2e0db868b05155a261d3850caa77155c08b87332a755a1e0e18216ad0b20c418b568388ee2faab40c5dd0e2959fe2458588acfb20dc40752d389a64b4c8e94b33859e2ccab3dd359108122f602790fe913f227c45e5679825a0c940be56778342067417f56759ada1b72528c2cf14a159ce0f09478ace3542c886566f809e48f2b36c293069959ae2eb863aacd30e7423783bcaccf01b40eb56658bba176c8e6566390de1fe40bb56618bba1a0243fc5230e9a21fab2fd36d0ef9597619591a2a747472c43c8583098611b49d152ab8ada154495590c4acb7049c8588176a29f01bc8a751a38ab6468ab2cc7030f71595e98783f308894abe9578be4acab018c01449338e5e24ca801d0030ef14cf699e8440a68f10bc9a356538e4a182c3b35651864a04b490d564fa1e203e2a7ac1c329e9576e2af95daabaf1d7c19d95d6ac9b0e3426b55f1abe22242b25c29b069159260a69340ac8f45748b15641871e359cb20564581461022b21c3891ace4f14b20d40700a926764ce86af093a14f429f84630a0e1e7a99fc46f267d58fe8de95e2ac7b070c3af833b05f958ee28d9624899b157c26653a591ca23bc987887907e64e92b1cc4fb0aa958de1c083eaac6b0e049f993052b8546fe8df8778ac67157c3bd5521aa421deab18c29b01961fdab17c38d1da528865108892ab874ebcae1950aac531cf42a7853f26ae0e34b14562d863658ae33d80c1088958a62ed843eac4f14b491056258ab64a3ab11c837100958862ad93c18a364f02b0fc6b12bc558761088640852f4c0c14b9247a48e237ab0dc117241d58660939194ac2f1cc41a3883d113a4af4921852f16094af626f92bcac2b1afcaf156138ac21df2b08c6b30e11583e0e1830c90c3137c4304b9f85ae2e7ab06c39d2a1d582e1bc9608a6c70fd49b156098a2a157426150e1a1c2137ca8850e186424382b03ce0d1b1e) (q (ReplayFast.packedGroup 6 0x484e095921297870c840a68bc2add30ca4b7453238ff223fc3fa886d01964c8abbdc529093225d49a8519191ee1fc42739190aef301f427684dd028550260299408aeef01fc23c80f4aeeb04bc286527986520d7493c521b829a486ab9dc39d08f2115a8c2c77d230a1e2a8d3d24d0275249e49391a6abcf02348a552ed8aca1254220527f88f24bfa752d27f25d92f2635f973a9787045c8e3496b865225acb5e46598cb210225d4d1e12bcd2ade0938ea4947b2f0c51e818d156d28f65e48ba922da28f2bb9c14d23452f260c78bc3978648d45e457718342067417a53198b864c62b87c5f10c965c3abb7d143222a43cc2cb88a2aedb084431e4dc3aeda3b3c0f28dc2aedb068c0f58dc29cf706f488c86229aa335441db8e7aaed748d416757698ba619fab52c5790ada5a92bb3c33f01ba1e9c2a7855308d614240c454f5838653d435893eca4ef49dc94745318e6214c2bb2c6492e7a02646695763806e5d863248099016654468908222a5c304b4a88486189760b0a419c0672855137e39882b70e9a20cc297922127ce239426f92e090671d3418a882910c220cabafc79705155d765f08ac72eb70b3c5ff575997ba0b3c561574f8e625d3a7d2c7310e6e2bd27d1c57b0f22028cba485549f433e847d286c51f4552bea57898ea2134424059575782a224dc49a90c4aeab59142aa57538e621cdc5fa5751879e01a41d6574f8e6e277aba6c19d033e0a2aba5c7310e6e3152a96c57b0f2254b2ba4d0c708b61022858c5f921a2190284ed0b1213a40ec362903ca16340fc82386d120993a9603e8517216252326e2cea51b8a3fcaba3ceeb058e3f1aba2c207222d0b361ce847901960b32a4ac1ff29295d0e01881bf087a424a0d7c203035d5d0611f8ee4ae7f010c10794a0ae7b172ca2452d78d2211fc96b88c524bb05148d5925d09d21e1a8fac51d23e9504e85f9412906b05341978834a6b313749ac573b892a5acab9cc201011d59ee2ad851d2cf64b8ab9bc4bb0a195cd613682850e1d5c0e19c9702acff146424586df119a472cb3f57338e9246828d8c51d23620d1ab98c10102414e669cc87a68cef19dc2dd4a218a320e74510572f8ac6359cacf572d817202fc014572b88e2504c3a0888e91130dbc4445095a12a228ab94d57b09ae474c21d852724a151de3249476ae4f10441da837aae4b13e41749706aae7175cab941af847e06bab91c5fd2e0d5c861f288f2ae0f01cc0eb80710a193b9e1ee97069d43005c007808e9d233a847488f0305923b9a750d7211d420b1c75b572185960b147eb571f802e003c045571d8d92522ab8dc2e7042a0d4c18257198d8e522ab8bc2eb18e55c561f28092ae270f7c32047d78fae205ab88c80f10325c3e0de800504455c3609a93352e17154c0c45709867e1afc06e93f4ae0f175c31f57058a52164a8fec52123f95c0e09a80dd2bdf05440c4516f819645bcaf7512da25a1312b80c117225a162a1a7c34f060d5bfe16d82bcadfb3abc1628fd0adf707740f38f2aadf33c1475c82c51fb15bde6db83b720715bd62f09250ade71b34369908cadbf566c8ad4fcf8a363f3ab6ec689101617641f656218e625882b6cd19729ad4f361fa84710cd64f342c356c7a2ee4772b5dc8ef23964e82b55d6ab1f7a1b2c7db56ab8d9e1b3483c56638e360afab15c56d07fe125cb1556618b7e17bc1dc86d10c49590e2e1884506f657664248808aae3083c045556d89be13ac1e155438a4e590aa65c65d04510ff62be815107f946b6a5d91ad299552ee28d8588a93f01140d953d183d251229c2c06703e602429c1cedb1de2078c7654e8f9d1e0b2477a537f828a43b499653498ab2121c2c35341918a23340a291cb0b0e162429684db08a11d062b885592691138625b84bb0e81113e270844f11014cd63af87a68f1b174c31f445982fa05ec27584ed0a6a11648ff878ca64f175496d863ea63f00b42df841926330edc1bd52eb846e55b2973d6bb17a6123c5fc52e3863e0d1a964c29b24924ec295ac14d064205ea94dd1d52c7d46d6197832117dd45be0a290ed264d304603593e496ab45bc18344618aa21182596c51b2ae1131628984c493a711fc99a48958a464dfa298c523259113462ad91b486bf11e429842a588de134208cd661088103ee28e8127029a03ec08c90bb018a4b9a08cc351246a0464152835f25c611f4b6f435fa46a0d4408c82a521da223c07d851d02ea15fc0c884a10ab6160c23e89d513a60cdc5aa86b105520ac43b9870d0cee481a152c14d024e15fc995948d02ee0a9418e80cb13aa274c5de875f0f421e942a787710ee61aec2dd96c7170d046607d814d0a3a049c1a881750afe064491a835906d21eac1b0835f111e2244449889521da465c8f088c9265605dc06280cb182227544e996df177a156c5c381190d162cb409e810b27e64e746204b2d80ee01f40738b3d2a861b7208cd5e3051e153c3b8877303a25a642dd40fb86a205d42bf8191246a03ec94d8119165a4ad4971d0ed111e4b5295ac3ff029a049ca468177063a031495a529b829a1474093929b02ee032cb6e529ba1da223c94d96ed18254a6e876888f08fa4b52152c14d265605dc065930d177903ee0a6812706a205d42bf8191246a0d641b383690f562cb4b69888f21da4cac0bb80c5019603ec1524b2d8922) (ReplayFast.packedGroup 6 0x1a762b384b90aee3d2c1b88375094605742204617a2da255c30b893e8d270e744e6895308de1d0230bc323276d17360a7811502ff063449c916d1229053e0a789bb246a270a0a7c14f02fe246428c956f112621542058477002a00742538617011e1a4c925914b0b9a242a349c9650d1f02048a546178a3255bc4478145267e1a2c44988551122465c2ac877d0cc65a444bd82ad0e16182c34e807f125108a609a95ee82ff053c11496ed1122465c2ad817e8453246408a814f08ee146474f82290b12224c44d897b10aa210c971924b12ce283c272c33b0ebe0a9ca7a42299d3e25ec8d6897e82ff48844e6414f829e271474f8976829f053c48c840b094e11bc00a801d2bcd053e03f891e825341d44eb412581160fa208ac2291356246446b899b0d1e26cc0bf87490a3611f44ac890106e20db400a8373003a2444045807d2976223c44991ab113a21548f087870ed21db492594d502761a54349860b0c2e263c2728129024a452c1f684a10a4e264c4cb972b0e5204540a792c28d1f26ac46b899b0a36246423e868f0afa08a44ac83730ab6160c449889d10aa492c4c789112712478c09184ed13021d7c89e9217132d235e0c6868f845225644d58919126e032c48885232f21131e293907488af1cbc4cb4311867a5c32114c9190452268c0bf857b062224444d5837106e6114c4cb84570c1618644c7852907ce127c4c9866b098d115e4d58453132e1cbc2af852308fe1dec22b88ef11d614a442c889d23d2263a22bc5230ef6113c472874509d21d34876814529e2235c4c08135126d114e2929074889f1dec8cb9284862308a44d1899b02fe2464188868b089e265c4889097111e43b42598937067e1ee483a84f70f49113e4d189ab133611fc9d0888f112643b444e8911096624dc19f87b9256656144c04311922224644d589a308fe266c18891f7132d0c464d5899b08fe244484b9341111e224c0a28855062241d4293898e82ff24644d1847f135626cc3488f0d11fa472c0bf94bb133505fe4d18919135626cc3488f0d11f621b447e917508fe113c2758d21029a0cbc065817e889f115c0658d20862311fc28f8619073a274a114c9ab12321a3c4d9822908e6159c2bb801509720074bab8f4a845326ac4d987491336146c3d9847d136615c42d885b5004e008c756899307ea1564ab793ab2a46223c448831d065a24dc0a2925d054e26043458135038657bc14480c50452114c7e5844f131e0c4431b8709058608ec7ec4ead8b0a3a7e2b6837106ea0304b774e8f86e20dcc74f468f8d1e3a3c4cd4e9f8a521294b204e8f8f52246400a801d0ace2444901898f011a11e403f8e8f1326128c6e54e8f92321ea42b39203131e11e41ce89110e8234860c689368e83053409395168d1f156c488891908fa26ac91291d08d1b0cf48b081352e15173603f807d12b512062888480896b032c23f905a8967053487740cf9d5a3a7c1638e8e819b19ac876855b08f615c40a68177019a033c3a095d1279a12cc25a8d210d1a1a3c01c85cc86d70cdc1b5417182c205c29b2c72526c91dbe093876ea0b71fe447f87f510da1a44197905b08ad27468908cb08adf15bc1a349cfa1b259a226fc31f09bd246648c89d11fb6273a4e8c37113a256fc769549f8a3a549a77ad2170e5e23544ead1972c6527464e8923513a93ab674f8ead058a3bd2940c20d293d1a7e2be813529e115162a585450a191a7628c92808b2f1a742cb869eaf4715942c9553f824e5e8a408c6792a7d17062e083b710215ebe1158ed0af5b082491e57ab81c639d2b5dc55b2d764e72bd4c5292425274e4e99258a4c30e741bc83f52cd24984229478989ba1e22bd3c1950be22292a5ecd6303c23b32926c045012147c692691fc975301fc2908ba902852c265848d6701152ee603f8619091e47c446d88dd21b245745dc512d80fe44b29dcc551087d26763d4899c88b311fc22c44ef89de51e29bbd1ab29794c8e0c7858488b30ca422c4533a772535a22cc6912646032c22c44ef887a51421afc35f09de14cc9bb50a98a4242a2bd2c33d2b092da60658479073a049c5b491fcaf47148403f8b62acf31d34b3c812d06bd5e861f184ae905304b4414579f9b0635bc0ed8d60af3b1d6415f531980664c62bcdcf3103d23c8abccc37905495e5e0218120a25b045c89652538a3a04ac9294829856e0534414579589364d42bc9c5a90c7d487e08b921eaf1f032cbc7579180fa5e3e0a6965aaf1b145c5e1578b8ba61b8434046838c9e1b9c341576d87aa5db2779c42f1de55e262eb9250af0f143417595bca23317bc88c563b8bd21894b1d88a6a233189488c90f28f77065c04d80590f755e16445869aaf070104a504811807a2042892c5d922495e06032808aaeff0f5c04651ed83f647b2886c04d072a443438a4e7b8bde39ea768c0451da15df60239366ac77450c422551d875e02328f3d51d205930c603f848f0c320d2c41e885523c22ee6ab691fc85b304ac16c4b9194d20d0c5dc8c37172258ea5dcc18d2efa2b925c8c89323c2215444e953b18622e442b58c0d00fe12348fe8ea525792e4644991e1113a148c5dc810b17212ee6449889d0afe443439291af213e2ee43a284e90322149c25b8891232e223c0a28151026a0ce48f381891856031423e84530a5a1deabbed16d14d1))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4641826d197112e602084b9097a0284b2a51c789e255fa8d1c56d088944c62b48444a25717c4a33905bacfa1a6a7f1c5e9006207ac1dc8fcba602424a7a5c3b928953cc67498be49e4f176c2704c09891a12446044f15896e5572785cf51211607946ec4edf8ada4cf2762c4890922301a756cead1c7641b420a906e9d8715e427d845f0aa93ab6756907f08263922756c41108323912749cb9118793a3eba38ff29d0f120c5ea4dd18b2212ba6e7c5f12e85371e1d793669b7f192ca3c912b0445360e3ad8dc69aeb0ecc35c438f871e16226a8c72f2c15348637c958097871bcc5ac4b638a165c92596c0332c851ae601f86b893eb1494b9749ef8b925c9a240c5590901255e2e8895693cf193cbc549d785b60afa4eac2152e29274e0229384938b1c5c94344618a9211824ddc0452f5926e612094b89317093ca0f40ad815a47024c4d2890199260628f91e892cf14449d1474b8a521d2a4b2d74d272d15c62b895d092c70cecae549618ad259324adc55f273925662b195ec92af00fc1bf47878f0e47fcb9d494383a20bf249fc56d0ad61c5235cc5d10d72069249cc04d073210ec9f793669263172c84949299de20794765492183c25e7a48dc2c505923c6a05ec5690179246648c891b1dbe078c785491b83be076c7d749199e8a3c9c0f48ece922f1b1c8114915922a35bc79181ed1e61245648a81e103c6368248acd8303ca3e2a488c91512224e0a48ad79b1d9524460ed81df1f15242e7628e92920f121c2418a5692073b0c1628fe29203172ca2848d789fe155243fc29d2262446a3b6cac30e5e2b2234fc5a125251a7635f97668d270cfc35f80dd124e5d9c3c793988c2f41e483f86c5210114de25c8f4a86db1cbc904414f91f24ab2094c72f137104560608680821b1b943718e4501c63eda066c10d022a185c066810d029e27ac08a814d0ab624a49c791a313ea0cac09440cd821a053c4f5890312320dc41b685b10b4627c429b89cd0cfe1a4c494866b0ab64ed4093888f1122033497c4693821a185c08a4537923204340a789eb0a6e27c230bc18b12a514de2b6847b0ab6161c4bd80c12dc2198c1c7412996ba262a086c115031e48d448f810d022a14dc46189ef02521eac0ba89190046007406f80cb066e39e229bc14f0a6e48d44f34537a46a053c086891f022a246429b860b0c362584065861713121cc496f4617829a54e4291965a8a6f053c086891f123212cc3f9889d2a8911de23b86190c3e258a23bc9bd0c36256a0bfc72f13b1053e0c7811482530cac5ae8988821b04a40a7892f120e3a7c49e817f021a250a0bfc90706e200542da85a3003a04942298939011a24fc39c837900fe1cbc6df414f822a063c48c81291286252c23d93108253062c08ac6170d3a05fc0a78115123204a434981750eda032c95a87f9029a0c842b8837106e614a423b89210a4653f48e3807702160fa4a56849f13b2271c258855d07ea14da349c14f0d2614a434e817f022a24641b88373031a252c23f829b0d3e16441f383e92b76085410994fe8d3f239c49e894b0b6216d42d184530e7219fca12893e8d2704a430b869d02fe053c08a85b50b46279c4a1829b026a1a7c293950713ae27bc19e87b90e7257bcac2872f04e23f12094c69d02fe045448c812908ee0b5c51e4477829a0c84b1841298c2e00540138023003a04a4498818d131104a630b869d0252252c0c689e6825304540a7817f0c2e0c7c3a6964b107a22748f08477031a1a4c90b850f025111de1b88373128614a4483926508ee534234ec17f246a053c092869d0d3e149c3fac9d71fb6247a3b6c14f0d3e149c4eb8115123e05fc2918bc312851a7e08a817f243a27bc3af869f03211a760bf814f022a185c0928989123e148c349c74d06e24b8c41e889d251a485c39285cd13ad185e91a817e8b9b149c92d444f8e5e113a092c371002a0dcc00e85291d1e1294092447780ee4a8a0bfc17f13d6246423e817f13d6053c26396bb13bd05fe4948115029e246426389df0abe05fc47290ed238a06344a9417f8ace0dc41ba877d0cc6063446b849f087d053e0bf814f12321ee42e684770c2e27ac4ef847b2d75185e2da85a302fe053c3dc85cd0e7256e430b8d5d1aea275a30bc919029e05fc3dc85cd08ee11ec596855b0b0622448cb974f0ef511de4de89f113ce276423b93a10e5e275444845cd923217344de89f113ce11dc2ad92252875173648c837106ea17344f589c308f650ec2ad8891232e535c3be89cd0cc615a4256843e8b9b56e439895bf211645ec6ae4533825621fa166c57107ea14ca0bfc11502fe053c08a818d002a007404695b9123216d401185a301be114c78a87390b9a0b344a9894b127e01fc30c872f1ba10b368e287f50fba049c0a6832108f201fc06582cd29fa2d8c07c86cd13e117362da85a30e7256e449489071242246c0658dcf0e5e3a1a0a7c1151232008c00e814f0b9a185c0c680df0f5216d42d184530e721a4c494891b120e1cbc0658e8c8d2716d42d184530e723c5400a801d011a0dc434e89530d2611e403f81270196128c6a88b628d3b005400e808d0f5245b449f807f0e5e376230bc567123216c42da84530eea0ff434e88d70c2e1db246bc9cd110a254a3b6c5670b6a16c43ba83fd0eda24f44ab94d9127d1db62bf82cf122d) (q (ReplayFast.packedGroup 6 0x4a8e2429293a826535a944d19d147932fe65f8d70a50b599433f525d89225aea912cffb0d8a3ff2180c3012b1547de0a6965ca3d30c04b1e51d18bae17548e65181863e40b2893c2651ed93f3e2df86452636188a65fccbf1e7133162dd81d12b110be617f8cc505f1334629293fe999f1cc439b8bc099970a0c7a04cc9809e06ca08cc1190d0933160f88e90997f07ac7664861897a218265ec3212a4132ee15b8fc699730c8c1a391a126b22102656c5c9194b1b2432284190cdd31c664f81e91a09318663081e903ce31c2630cc6103da329264ac549096e14ec998911d07aa1112644c1e328b931e625b84fb09e25a04b00804707dd319e2f8911a966316443d945998b32088a1adc64b28da1b342f48819106e1a620d7d1091b7906b61ad8c95035a4a041ad8c95035a01140d78cb90a9212ec25b84bd0a7633246338cc5197e31e439f8ccf197a49741048c8911721304665844708322cc40f182c9195a32ec16e82c08e7f12ec25b873e99870114104808a997f05a465f4c6786b6325465f85e5198612dc1ad8c95223a06b41eb9331197e152429d8445049a432a0d6c35b192a32fc65e8c67035e32e4668820b035a3f3a668cc67035e32e46648cd11f9d3b9642688b7115a16543124cd1835e32e463381ed06b6325465f8cbd0096092c8fb81ad277a05bc89393e3219607c46658c890b7a333c6628cad0da617042f78ccdad3e1892661c04b0496449a641c04f02e52dce10581b2836b12dc27d84f107da0fbc2179330835f0d6c64a81af047e32fa0d7c35b192a06bc0da835b190632520d7c35b192a333c0d78b731907080c65e4b7386b622f464a41af86b632542a6853b197a080c5b98cc90bb2528c0d7817296e732241ad8c95197a080c87e8cc50982320c63384fb09e2182c1db83ed096e2dca641c35b192a3b941ad8c951906153429d8241047e05ca641c04506c712dc25e812086b712dc25e835b06c65e5c64447858df619fa1b1ccc3190600ec3c28cc9199a0d8c65681df0bde017c8c092b286c70d6c65e820f01260d8c3c284fb09e2326402383e70a9a13fc133818925460642666ccbd06b6330c64182cb199e00ec3c28cc9244a068c65c91d103d2010495987fb2286517465681fd1931330e1658ccf00761e1466485c506b6489465e81a309f613c40318cc319a232e40f492b3100a22348e8804109721f9c98a819d075e505c656946b26022e3466686c325462d62668ccbd244a152c27e826d06c609c415187a70f623342661ccbd06b60b2c6678063007612dc0239343075e55c43c28cc90b8a32e40f492b3100a330c4468cad28d647a28e8cf2704ad331e023968099871e1466485ef03be0d6c0238805111a1fec8a19225034612dc65c94651906330c1cb83af07ae2e3436b8cc6998716942ee84b904ad2e362e281df0bde18923c2c7851912438c1658cce8f0b49741ad46f1875e024a1adcc6706b6331c9498c670f0a32e41348cad03ba00c4661435b8f0a32e4633803106b609a465681dd19850d6e3c28cb9197a0d8c1ad878519721c1465e82110de248942a484fb0a762e348e88cc5250a0ebc25784ad08d617dc96f96bea50b15342a484fb09fe1ae4205819109560624137846aa3a31c142a484fb07aa175cbb684ad0bee11aa5c6cc6703ba32b43c28cb90de2152c27e94ef0f6e33421adc78519721bc46339225197a068c6649285075e0ee48fb8cc718f203845c691d11906096c1ad854b09fa334438387b7254a12b2942ccc918ce00c40f592b3100a22342e2878519721bc49128cbd0a9613f49428ccd0bd2189436186c519a2332c1b282490f6e31e48e887a6a50b1e1465c86f1197a153427f928506c606441378188a50b1e1465c8cc918ce00c40f58cc3a5661fec8a192888f0b319c9428c670f0a039c641478598ce0a4c66192f919921e1437583af0de21174256478598ce0a4c66192f919920ebc01881e725661fec8a18cbd199a59cc65680e703fe17f464192df0f0a1b246654cc398ce330c7e7c0ed18f1330e63381e700624acc0738c830ff6450c3788cbd2622332498093410f0a2d3e3758b588f0b33242368c670062079c95987fb22861bc465e854b096e3334b398cad19a207fc03694950e022d0417195e3168e2d3c5a6855719861e147e753418d862d6466696730d9232b46688ccb03fe526a988c1e700624acc0738c83100a22343fd91430b8a51ac6668283108a32b297cd225034647dc5c682568de31bc497c8c66a603102c21786b919894be665c92a325094b7e2e986f70c794a160798cc68de3319c0189225197a1bc494281d9042207dc9598cc9195a201444692a3198e59840778ccb049231e2951c59119a12e3625b83af076e331421696008de300c43618b8d1996172c9518cc903d64acc402888d19a21bc43838ccd198e17a4a3a52a38a7613c438187050b254a16668859118ce00c494292a32567424c2e785c5199e438c66452a3998e1fec8a19289252703a4641528984e209a4666947919594a1663384fb09e207ac0ee8cc9195a19042fe966b07d147de25b91f6a4bb12dc25e9796965b0edc5964b8d8a7613c437e8b8ca1c712ec25b90e2a497153429d8172a44b12dc912873d199d489625b91ff8e6e4e328fbc3af076e0ee46629347198d47a61418ccca3c705a412b51d181c2) (ReplayFast.packedGroup 6 0x414c366904aaf971a146888d15016a05ac0ae91372b52174c2aa904b0d9a1b5c829948920855f2662d8c3315f253ee2b0835d29f55f1ea6b8ade986b4144be497c7186e298c4618c34af932be43358adeaf8f19ac1678c58af8b09e48165121a24251b2be1ca63140e0b3c53f4e7b8da616fc73d57c1972619ac5be57bf8cba1dd2227c749089d556e523872f14994cb62ba88810fe221a4996494383c23b521acc76112850d561ac83552ab50d667fa83591fcd5ef62b28247048a57b2bddd70317d12c5e03f807d162d5ee65dc84ed299141f6b17907caab70d9c8164969a42623e23c3c49b12d2556a0a7c6190a3e123c3a48787029e0e7436e885501ce0f0abdbc6c108ba0a1abdad2811b6d5ece5ff866b17c55ec63358ae2af5b238caad53998afa4e62bd2c63704355e7e1a3909f107a13b48f09404af370bdc95e57938c7e1c2a351d4f70c661a8c3d357919b0a038472e578b8c965db602d94758be206f4b3e8698a6cf187c60d52b1a6ce0972923c41920a11b7630c86dca007071ca3a48c58e5e186424792b106ee10fc33190028ed3491c3b446dd8d221b7446291ab25595d268b68acca1bf571c4ff509f868e437c84f566180fe020450e4829865620a234dc5f10d3552262a49748a7ef51749fb538d8b7e4e321b2c3652cb14f46365948896c713fc5b1538583ca598234ac3730d294e0e01893829de710649c249ef806627ba357c5c527a11aa60268ef288c3150c23046a38d521a8c35780cd0b7533d6bb88cf4aecf02d43424981891e26024b3c55712cd0436373810cac770794b1d57498a7a5d223a0c4750e8130c614d8c30a3230cbc8c84ab786422ada439c5e910e554fe23c953eaeaf1d844b4574d9afe0fbaba3c1cb05e95d0e1908a0cae5f27141f349698a0e1d6c4b4572b889a44aab93c0e31aa55a7eb4f904aae4b1d9c3698778ae1b1d648dc570b867e4832b7ec4371da547468e886389b87370c8a556ef8ebe1a72b44c0c5116559de2bc87612d114bfe1fa92fe8d2b168c2da869497bb1d7c09a833d2cee2f72b74d1d50f4d4c0614d927895bb0dcc1ba8adca41b4c0490656c1a71e2a1ab5fc38108855a7e2c8903a960b049c58252ff88de4bfa8b4c32722d12c2625b8b08acd7024c6db5605891e47aa997c29b2c09135639284d4a36742d48de49fba3664d22238c471265e27ea927d1a1068e13b426e924eaccb12dcb329136a65f4cbc2c3565d88ca0332ad0c66b2b414986289846f24c155fe2b2957ea2e31accb2646958d4e0dd48b880cc87f711e41ce92ff2e764d8c1fd8694acab18041f8564d892a1d0ab24c0dd2d65590e1318f6cac83175c31e5633873a11bc0a292ceac171ea442954618cfa5182b00c5652bdb125494b55e78bba0faa044c089043552d63af833d29691e963dc87a4aba31e943d1850b2e1510ce19f828c884f109c2198554ab970954a7a8258a37b1afc06691bc9f8f3f1c79682d31fcd568624286daab1749c49e1557f89465b02ab7c70b0b221c22ab0c7b92f4949f641e84ed24f94e06b4983a127021ad2a7dc8e50ef95356a7f906c8c37186ca6a84ed29f51fb63f6885a96c313a45b0530ba1b64c2cb24555d8a364a8aaa2ce0d1bde03ac722553980fe596aa99d53309554b0e25a9648985b1b2c7cc4357985a3e7c1ab902c985b0d6461647878d221e1a936c75f273546de1959560a27349b4b584f958646549a617c53f0a9e1102616c3691f291a5634a913897bb18cca7b91b7266919de338867695bb11ac0664a618cea089c12c4753885e097239ac51d235245a409588f911fa47848e5814301e616220a5c14b0e6a30b20a5c7530296063c5ee4753831a2b7239ad235185d052e8b68a6082930a6cb62402f824e0ca4b5e872b0e6a20e441d883d23422c1487696e9232e478426e87530292052cb6b877d028649543228059005e4b0aa93c51d2a4746ccb125169a2d246a2a90c29500fa0d248d0883d09da137493e551783be35baa86c25d04a65994ace55078aca48daa7fd5a112ad24564888915008a22e2a7ac04b036553c60d0819b1d213dfe6db8f0503d6412a74dce9b1f220b247bf52778a3a49da3b1c7170ec5528ea518fd0a9731684bc954a39dee0b1c812549589ea13dc304548b8a7a150405754758d4e0a229b7cef726de369aa2ec37306ea118c066534fa69e2ad41968afc8d4f1acc06686a6a83f16dc3ad941f0051509615d82fea83f0aec3914f5f8b521d84a864f59a28651e274bce971ebe0b247ac5417adfa3bdaa09d3d30c7d4fbe8128eaf9d5e0b2c77b53e3a642372a9ecc29301e6039c72f53cf8c32568a9e6c07f151d4efe3b887170f4d4eee248848716692cae02795530b42202a50ccb2b14311e762a7879d08d53bc67c581e71de144e62e39138a697156ca6b848526954eae2b4935ca517157c3a4872f2516485a9d1c321063e2ae29ccd4bf031115be0a683210add4e5e09a83392675476676991d923b949ee290885523c249ea9c6c6c529154e162e4803906f521ce3628872a70717140f59092a6b302640ee8dbea68715a494b534185ca143298dc5d9040e18f2988c0cd27761b02288d3cf27b2144428b8a7ea6031dc43b991bd277d4be62f79094a54b3714aa98e8e8c874fcc3214fd9a05a4a947ec52df8da2407a959c19d033e0a22952c30f1ed9))) (q (ReplayFast.packedGroup 6 0x2f8c5eb86670906127482146118ace480c3088b168c2b30c44ff808113ed18462b382d124063a1c61d807f1b6e024c0e18f410c222b8c5818323225a493c57a810b13e918460ec8ff5042a08248258f050c22185488d88090ffa51240d290931c5a40e401581632b3e4bea743ca0d243a282a61dcad9243a2b5a58bc2d10d862b2c4fe8abf157a2c5c24181d9054e070c8218f9f15923d0424e874915820fd41ce90eb0be221fa61ac887286e103a618c07d27992cce09591f1068d199e5f18bd70cce2fb258bc093162e36da519cbd716d22fb24a5d19d174d103e4a58a332b9e103c8be8b0896532ccc5a44b09986e0b3c62e4a3392962b1457e921d15f5252e4a5814d261a103c19095dd176e0b3c5e2494b95f64c34562875589be2ad2333c39d0e810b360f48f04856b063c333894b029a0b3462e832f0eaa0ad24a5c0950cce0aa47cf8adf15fa2bec4a59375156a0cb41aa494b940e3454549807d1b6e3fd41aa8093065a2ad44a5923b1e822bc4175856b0a4e2c224a5c1e303b6078482597b51e09208e03f8b288ccf063c04a882316ba199c8db8bc48ccf0b3c3334823940e2b7c57d85610a462d744118ab492930b3c9574945aeb62f82464ca43059e2932457c1170a2e4f5a443c3071fe922061358f40859b5dac61b88c314c50ad68168333178902561668095056a063c5038af915be5f1c44088eb113a122482184ab15f6148c150939b0d7e3e7c3a2920120a50b3604a82cd0569220634297c120a10b360c78343059a30cc0058c58859b343c0a68881059e1584a6b82cd11ca43b49958c4524da2f12440c74724da199e3338bb68e8f12ac612847f2085199e19583548c1b2804502837913fd15c6397925e881f2f7c189c2cf17f5025615a8191012a103c306894715c228244a4894512961584457831d063e28f4ac2920d0d7e1adc2d085bd186a2bac1d7847515522bfc2918313052a2a5444081c326d606a48288f4120963c1433393e70bde2e343a3888686271a2c7cf834d04ca20e47b683130ae122be2b0924315fd1836306883f85365452410d1972c251b6eb6c883a8c1b06442b38d111a2a280414d8f9f10420c7418f8ab30ebe561434586bf04e209ac1328c3515b639d47a08f6d1fb214a423f859315c63fd41a682df107a20fc9ea889d23c22324825861b0db618343329094904328040c88567205a592c41d883d232e2b8c61895db2e92052c294921306762aca207c40f064240b48ce88ae881f103c1908820881f103ca4748af867628f2207c321205a0534207829b2ca20cec51b440f824e0a6c90d40958322159c6878d13012a2b1c41a8abf13fa41442b0848929ae410c472858d115e051c0ae82cd110638b4560840f093240e455e85dd072a01fc0238db6915f2b1c41a90511a22345489b96650bb61db482a4095832202541678bff0ace22bc18e8d0f146630d4195968f175530d660284a9208528cea978561029a0b345f648afa05a535c47290ed291a4cac19d8a32812b06446888d1517c222bc18e832b17421d7cac287a10d7e2f6c23f80cb208639d42c684a9012a09f406f96971fb122be52181270322159c816948d0fe622748f088af23fa2f32457cbe12a5e2f6c0658e7504da0a147cf833b20a62e84366926517c50ad6be48c35236a3e7c61d97d3053646d47cf82b520a230ecbe997cb1c5a159c74397d10ac21df447290ed065e293c0a68127115d30ee15a932d26da4644a7d8c3b150a52342b0965ea9f753eca47d16d14c922062b385292aee3454ac6905511025d2a9b6cbe1180253ec563532d856a41448da8f9f265a0a6c2b38e87957e1224821858d1d0d4cb67cf829b265a2f94527936d29194cb6a7d8a432543230c5f14e87aaee3454ac690552ea62206b32815b27fd0ad68da8f9f056a5f4cbeb829b106b19ac55f42b5a36a3e7c816948f056a4a846878d13110245f441a488197c2292c6008bd51d0e1584290923f291a05341ae807f09d21fc442883bd081a220215ad1b51f3e40b4a478341056a4a86563919196025ccc57f42b58ace14a42c9846d2a5e34446878d15265a0ad441acc3b059e317a15ac5290cc6159c15a8b7f110a2e1215ac0cd106a05348c882b510620c5c110825904aa02d40b1815d0176066c4718109254235fc01483f10a1a073c14587452d114cb65f08beb029a15841fa932ca91f0d0416886c920a60a14140827b1cea3d047b6805f28ee20543e18299037146d6be6948f236a5f4c81651b5a0a256d47b686850526159c687829f291e40b48da80931b6e4b5e96b97d906462a6403e9742afb32c5c4fe52d786422c5c1978a4ea36b54bc8da92d72f9e15841918aef06260b32be7c32315c94b5e55f8acb25ae2b028dad7d1236a0fd42b0877d261e2392be6d7cd2f9e5f4ebe9832f06423002be6d7cd291e40b4bed829f2fb15f6e33597d115415f660498db72fae19ac566807f14015f5e33597d1865e0c845f257cd8ace54bcbe697d12f9d5f561018ff4afa35f4c8da97d1065e221460057d3958e0c8c58057d1865e30eabe7d48f20595f36a47902d0cd63cc41978323157d523e1a0826104de09b413382d11eda414c73a8f41291e4402be4c18f18694db69b694d6986b064461a86850cc60a847cf97c92f9a5f2c71657cd81e2038c07690431cea36dc2578b5907c6) (q (ReplayFast.packedGroup 6 0x9743888b7e8d2f039434b48a183be2e34962973c8c4341447168db72402104c81c8e2d073e18846db83af007a15fc394904307aa412c2df88a11cea2f0c82986c52c763d040f78688914303847164729a38638b2310cdb724023c146db83af007a15fc8e1904307aa412c7bf80e11cea2f0c82986c52895104e1cf925f075e104c58b8e2d1f3e3b448288ef307c6412c2e1846d00720dbc01e857f24c63db40cb8099109e15640718e750e5a414c366864b0bd251b41ad88151156441c450862106fa1d3c39493c0a4c701149754ef39f3e38b407890429da30ebc61a85c91de62134078884f01c622dc82180991cea498c7b64b178826497c58b905119a7177c5abc2431da12c5e92f839f075e38b461a8b1720860f8c8258ef3109a22dc2e4803d0afe213c9c6809720a62f0c73a4b179de6213445b85c9109e5c6404c80970fab414c58b8f6c8827497c716839f075e00f42bf8f050ba21f5482884131f3e03c482183e320961abc0f48805111a038c45dd46b1cea414c396c6e516b1104e716839f24be1f548288ccb1e0a17441d7803d0afe213c20990430dfe0f3c1f184ab209656d47b6888920a617a439688bb03be2d5a45dc64b19a60692396d0530c9617440c98e2d00720dbc73a846b220214f42a8881502e6441c450810b06fa1cb445d4889978609ac73a8f4103be5dbc3fd81a4909f00e444447d580720ebc61a8ef3109a213c45b87d50166026404b8f6d1cea498c82180f104c63e7a931c3e304fa412c9c69052a4bf38b46db9201073e497c931926d0dfe563a936c24324d9498e6db8e2d00720e7c1d7905108323bcc42787d524c549c613e9052a4db0ddcba283eaa4c703840598e750132590a92fcdb71c5a0e7c1d78f0524be414422ec0ef08ba410a5a5c0e11ce91176665803d0afe117482593830ff644540708e751786098c829946d1ed9117637f803d0afe174ca598f6d01c212ac73a845d1695497e7828db708321ae40ee92519e824426070869784d239d21cfce2d0d2e3e7c884839f2072011c0719241a62a39d21cfd1090d2e3e7c7169241073d491e6618ff4a48301140718e7500c6023c8d6c2091fe920761d9837a873f491c361839f1c5a1a5c7cf803d0afe3c142e88ca50ff620143fe888b111a207407890430dee1b94253904b20a6112c0f485e90c46165c8d6829c994b3c140d286af03b2076c8258f410ba617f431f439f9c5a442434b92412086491c1cf8f9f007a15fc25397ab16e30114031940d041a023a1cfd247248238b434b910900ee00f412e905108323e7c5b885190d86410c2e4857f094e038cb76844b1cea224c22e940d10aa414c3058645194a0f0c458839f2f09491e9209043007a15fc25743c18bee0f02920ce2d0d2e486e0788f9e878308341e0520181da3e7a8dbc6491ed9442634b8f9f1c5a03b46db49b584ea39d2444d10906f51a5e34b8093108f083c7fa472784e239d234bce2d236e1a5c8288db70dfe46d234bc6c31b6e00f42bf80ef20861c1437990530d2e112c25346978c8a412c2f48db7007a1a5c81c911f1e0a3dfc48097850ff51a5e32285e90b7e00b420c83b7263e26d4423884d1112222c45686970c421d242ad87272781332e04c80971995470e0778db6a36f36dc716803d0afe12bc8dac0ef20853a4e82190510e22104474951918bba4942749d78920713a1e33f97692bcd332eb218e74986b105420c904318630f5c81c4b5784d23d025a5c26920a64d647a04b1784fa39d24c2cccb20a521fe0b18eb88ccf028473a4611a0a63d04322912a8beb25244ff4473a19640e2166c3af094d01862fa806103790ad6017877b24825af2154c04102e503269978bf905322c7a063c0f3208502560738db6807b02540c68095056a30c401e8339205a062cb81813502a2062406c80c701923fd419180cd026a054419c818901b2034c68a89ed186e311c62e84752476410c62984a70ad64ebc293950b09a64e5c1e3810905c244f2064c3231501031e16886c317be2fa423a9043094e5adc7cf80c703b2070c31b8f41209617bc43f40c794922c7c03e8db707c6022c8258045059900f66188095056a11cc333902d030e39d423982a91f3e1b0c14a80eb01ce038c8218db71c5a01045a5803d011a129c0e2844b0d663d04829828b225642943229050807b0aa47cf80e31c5a058c75c80e71b6e11cc33380eb20860a5436183af22ce0f5c1f1903922a2412c1b7803d0c222c5c8cf9733130a2efc5dd8627021e03240638b56962f2f1c629812b0a2e2c5a5a5cb4b233e2c42239c18b08e50aa615382a924e9208e03e882298630ad4986809502a20ad48e186b1067e498c34984f70a0e5744066818b01a649d415392b31fea5c2ca7b87090e1e19e42ee84a729960fb40fe8288962f49c40a14a51adee412a3a3d039248e38b215ac095031a0ad43a380948ccf0c8c333474783165c0c4434667863e2f1a308ca7f243a2a02239cba7149247945fe440f82a21a4a15ac4ab20860ad4619847518850ad6255904309121d1a04ac095056a103c4438c350c22199c8b68472905b0b3ca898e9288e7159c901814d064220b44a4847314e2299c9858a8688e70b3c749847314bd25265288a5a905b480c24e86b32086164c27a8469018a1fdc07980f11b6e20b471646678ace480c46481271292) (ReplayFast.packedGroup 6 0x18944548849090e4c62308cd21021d117608786ff2b010fe66b69410821f4ef46db8f9f018e36dc7cf8f050afe043c82583f9075e4e0c2e281e7100a223407388ba87f33c142e28db71f3e079c25786e520a6464481c96f728d622a43fe81a4821f3c147cf86a9207217442bf86f7095e0ebc23681e70cc602c4a2895a30d721fec2ab93a12286445444880e710be39d420f872d07f2414ca369673013e3db2003c39f007a001c08795b320a23c1430886670afe3c14379904303b201042e59433207200fc20887bb075e0dec42688b708b91eeea19903908220104abc8f6d0c921a5ca7186c30dda39d43378c9320a51bce2098667a096077ca678f4085d70bac2864611a0a215fc3089043108e283c15193ba8c230104abc8f6d0b961924209904b0c220ebc1eb9039111206948298805111a21fa308c41320960104abc8f6d095e1bcc82985e90c22538c0478e7500ce42547a04611808255e47b681f9055a3d0406190950ccd104e38297a0821f0e7c003803d1f3e043c20992812096078c30845ebaf02023c1e783e12f0d104e8288f9f0afe104c82186d50082580c7b686490bd60ebc3dd904b0e2216fc20693bb03e63d023ddd04320a250cc106903927761044386847d0d662cba2f5c57f0826410c34b87111d2608342468b2688273e7c0209051288e40e42e496031eda17ac1d783e30826412c73a86d3223218467a08067248d17ae82884af094e112c5b88e752c221b0c106811b0dd6019c308410f9f3e001c1cf8d111a2a3c1408781d903d2076c7fa904b1e82019c639971705d25c84a70411b8082337a087d0511f3e3c14003839f007a043c1d7811b20861b542f5903928661c443dd848716fd1eee8288f051f3e043c1d7904304aa1eec3f0c0eb1ce91eee82185eb207250cc825848710e649c22f5c4110d71046e1d785cb08da0f5c1f1903920960694ad186d3100a4e8444688930c4a189c44e85eb242d043e8288f05021e410c08d87110d2f121c604411ba86640e4208848d0d71043e8288f05008215fc25784a70896584436194330dd640e482981a50c8a1fec445869b1e82019cb9c4007873e001c025810f0482046c310c1d921fd046e82889b920960904025957901863db405086491cea283c0f792f91e81043e1cf8007009636dc01e8f9f021e07640f681b32095043e7cf8db70afe043c0638f9f1b6e046c1d794010827414482585bf1f3e1b4c02580a1018608d47b68649081a3d0414190530e1251ac2f484ab114e112cbc2440d8bde1894446971082373e7c6db9401281e12ba087cf9f1b6e41440638f9f1b6e50042bf8db7021e0f7c1e683af0d5240e401985c906de012c0508b4f0186414c11a8f6d02363d040fa96dc8237065c32286c900b659cc2f8978b101a203c8a188a50f9a206c3a78085053a0c8c8fa410fa802176402584af094e2d3c361844b20a619140248f4103ea202a024d6732cfa1a6a003cdb720a20e7c01e8f050b96043c7cf81e7120220144468007075e039c73a804920961b4ca358b8d1309012606381e712020ebc0738e750ff644542bf8d0f1a2611b435490390d72568c2ac840d2742223c5a790530092079c48080e71cea1fec8a19673013f09d47a040079b6e00f41cf810f0afe104c003954d095d001e01e839f1e0a3e7c0f390511202104c23687fb222a450c2bf8d0f1a265e2481c80070d72568c2ac840d2742223c25786eb20a659cc7a0862100933db4a36809f1105001e1cf9789207200f478280311f3e079c8288901082620143e488010fc21fec88a85cb0afe1a5c7b682550c9251dc73a80a1018612bc02486c30dd63ae4337905306f251b4003807f02351a5e7cf81e712021fec8a1803d0afe12bc37590532ce63d04310c0e71369104e0638f9e821f414478285cb1b6e15fc20990430c42240408787fb100a1aa4026888b111a412cabc8f6d0d2e0ebc43f9053178639d4bb788808d2f410c2bf84af094e1b0c379844b214e414a310cf051b6e344468a81d91efe07743828f411fea12ac25782690bfa5c4c5b183a10a1a0bac34f941904d6099c493410fa0720dbc82185cb1b6e00c42bf81a50ff6200c40287cd111a188425783af2b461a5c05d8a0f0f76412c43f90531786099473a810f1ed921fe36294688f7708447fa4697a072410c2bf8db70b960694402888d0c4212bc1d780b12af21a5c7b6410f80b21eec042810f10fd1a5ead193a111361f7c0d287fb222a0a4c34b8f4104d251dc73a4697aede03da310c6c30e0a1bcc8259053076e51a2209cf051b6e344468a846d082640e4026862103b23dfc0ee97890bae0f641e48f411fea539c2fe8b63227a0bac31d95bd054652a2310c04d0b9636dc48088050f92117624384912af246dc33744139e0a172c6db83b5082227bc35c884d03ba22dc7a0971904d6414a1cfce2d073e104c81c86210bba11741eb90430d2e2d5c90d46979e0a104c81c845d2866412c716839f07ae410c023803d24361714716803719961a5c3e887ff2126077c7fa8f4100ce55c234bc487016511767168db72402104c81c845d0c42090c865445d9c5a36dc31092011e0a38b422e8db68c43104c81c839f075e38b4828862107ae50cc61a90430d2e486c1028688914302643248eb90cde00d48874697a096414482186d11c5a3c144508f410d2e)))) (q (q (ReplayFast.packedGroup 6 0xebc22e410f847a043a04fc00528ba414c001809d000e102c6888d1504ea3db40d88e2d006e027a0d8c20118e617f40ce85d300820284a7188e307a20f9431d850d0ce21d6cb6540058006001404e8045000e10d4716842d207200e47cf840b0362414c01e904b0b860b547b680990166213c3e883af0f86274c7a08c8924810b560d890530006001c21a8e2d0dce3e7a0d8c003000a177c04e8045000e10d4716842d207200e4205809f1eda08dc8d681b0813f026489080b2800b000c00384351c5a10b481c80391f3e102c78285d1000a1f443ff9107285a3292002c00520a6000c00384351c5a10b481c80391f3e102c07180b31cea02641e040058006001c21a8f051c5a10b481c80391f3e102c16a904b03d21abc2f487fb1006450c3e980e3016639d400280991eda06f404f42d58006001c21a8f051c5a10b481c8039013a3e7c20583e3194a1fec40191430fa6038c0598e75000a02647b682751e82076ca3140038c9a410c8288595209616fc7cf86d3000e102c00182d51e82078c2f780eb0c210f0613e8f6c85ab0f048284003a0a2414c322864d0b2a410c7cf904b0da60274001800708160b549c688b11116199c7a081e30d3611e44394667808a07cca50464da0a2165482585bf1f3e1b4c001809d000e102c3268e2d0cce1a0c82989d31e82078c2f785f31eda1b9e13e97aa8d074144003809d000616543268e2d0cce3e7c82586d3081619142f4938d11621f248a191151116207c4e98f4103c63224b878c670d320a7473a8f6d064e5f12333c09d1f3e3b44618464da0a2412c2df8f9f0da6102c3118f4103c617bc2f98f6d046a3fd41048a0e8c47011403381f301151656001841fa5020272030c063011d00f61f1803c80073c147cf8003209607a4030905120861b542e58007081616547a085ef083e03ac82986119cea09f47b685f38c924eb4b8845959e0a3e7c001904b03d20184828809d000e45fc2f9827704aa165450745f3813a019c7cf904b03d2001c205905310e60ebc047859583fa3fd21cfc0f11c59000e8288f9f00c2410c36a80071e0a172c205839f1e82076c20f905301d639d413e8f6d0c9219bc45888b5222a1ffc65880031261107e0ed85cb2e3222c445a91430ffe518c0008930873f0274100839e87830a0c13b8e751eda192487c9476873f02747cf8061000e45fca5082d58fc2410a030d0511f3e3c14003840b00c238b416a8f41073e412c36981e9289a1914324905304ee3db216ac0371f3e172c003840b03b624c43fd8805222a1f24a2282d4873f02741f1806718e608047fa82dd28565be216ac0e32e3a1f52030d0511f3e3c142e5809d000e102c2179039007e018482586d303d224c4a7f8805097e1f2444685950c461cbc8b940619e0a00fc8288f9f0b96182c0638f4103b624c435c94ff0ff6201428991430f925c74829806104aa043e50782151fe9018623680771a1e344c13e8e7500be519403081b90be60f0c428887d05aa09ec81640c780ce080408d409d813a36dc7cf810f018d0a0685d82812621043e0038435073d02766db8f9f073e36dc7cf80c720a202746db8f9f000e102c21790390b92043c892904b0da607b4b7b8ee5263102766db8f9f000e02741cf8f9f086a031a04ecdb71f3e02741cfc0ed1c5902767cf8db7018e001c2058f9f20a23c142e58db70062079c49888050f925c748298803109a10bc81c8957097e043ca008f051f3e36dc0f38a0f006224c43fd914305063d0410b805b013a06e42c282852301043e060800681870f5488f403d8dd60f02003c03d073e001c087841f01863c14102898a8187107c124810f0082030c326904b014255e47b686110cce1b9cac046678b8a410c73a90530d96113432590a7117e22ac33381d92e3d199e2f4912b0c4a3d041d781f91d41193637c97668c23107c08780410c21107e9de810f083e410c7cf80410c9a030c05087e08c9b043c20f90431e0a3e7c020823d016a3db4326904b0dae07a4341864f0de60ebc333903906e20e642ee893f101a3d043dd867e901b07a440047bb9a22345403387bb0fc120062e285ef171a229c45491430ffa06f400090928f77067430190c5102259c438c94be8de707a4bbe90390766199a341d04b0b8a3e7c0f4904320a61c3c34b83af28d6229c45491150ffa51b400190928c9b08f47b694332072193482986e10d060764a1346838d2e0ebca198667207119360208d111a2a19341d783d107ca199c0ec81db1fea3d04b8b97810a19199e24386b88c9b010422e81d903b6023c0338f4088bb4f243fd9143222a5c3c8808f411cea0804a71441f9e0a3e7c020857f083e55547b6866720a61b94342441f8afe117482581e908da198c058823d1eda199c82986e516b212bc73a83af07ae026c81c93c92b461ae43fd855727424454448822310be193420f466788ba412c2e281e90cce0ebc1eb946b207222a43fe93c88ccf117482586cd03d2129cbbe844b2072429cb1193c888bb1bdcbd0410f821e092422e804b131626e42ef81d903de412c34190530c22410c36590531e82012cb0180c31eda0284325972b1ce9184612486ff2ece030a22ecf050c22412c2e28f7f08ba410c6db810f0492344468a866707d601342ee893f1fbe19443434667877215fc34b91911d8a1b9c81c90530bd2) (q (ReplayFast.packedGroup 6 0x2c1c4804097875e0e52024c0f301ce39ba01ec5f120b651e2003c16b02ba1552002c6450091000e001803d012e334c6db8007037a38b41e080070816000c002803d012e090c6698db72e8a412c135839f1e8106f6bea898a812f0014001803d1e0a025c0ec826b1e82077ca13904a813b0104bc040979e0a00f40028003000e102c04b8db706a63db404e8e2d006e06f43e887ff212606942e290392096084c1ee913a813b09ac7a08f05049209c473a89e7209617bc0fd95d921e5025e0028003012e410c0748726812f3c1401e8007081610b421a90391c5a17441a98f6d037a475ca28403d800a000c003840b20a200f482585bf040238b4159809d03b20b546db80972086110c36885e52f5e56b44508f6c812f001400182d51b6e02740ec800720a200f482582011c5a102c13882651cea3db404b8cb1102e1f4c88180391862024a04ec003000a414401e809d2095107e324909485ab00f482580070006001482882011c5a2d2c001827100090ace01e904b000a000c78282b303be2202159c00700060014828803d2096080416a8e2c84030804782804b048218841008f0508160acc6db826b1e8217bc120820521fa40e45b2905504d63d041328f6d2f0609bc73a90f3101221246de8fd916563ae2159c2011e0a0904205826b1e82107c1599042883f102c217839f965a40e2159d3851152212498c8472840309ac7a081df013b09ac7a085ef04ca3db432490950e4d00f682880050006001c37685f7013a3d041598e2d073e4c6c01e8003000a09947b68099000e102c0168200873f001c0018005013a3d041598e2d20a2102c78283532ec63db21a9c00304ca001201ecdb7007a0f7422142d588165cf440187d3037a449a159c5f70dda414420589b91e0a09947b6864906a607640ee8db704e239d402f809b1146205416a82b320710b5601f82d486a726e478282651eda17dc37682711cea5dbc3fd8901034a36dc81c821305670f74b20409d800a09ac00140058006001c2059053013a00146698db70566412c1a98f4103ca0e7c7168b2d20720f0621691b4873f17a46db840b086a10ec82190392dee1b2c2e18ccd26310d4e001809d000a334c6db81ef1316442471642b38006027400282432e8907ee2e2840b086a10ec8219039007e20720d8cb3b021f124459c40059e0a0274003840b03f6412c2e280051eda06c47a081df021e38b4140c1bd23ae5122087c40b086a10ec0879042836302741408db720a6192c001800708163fd40d88067008255c2140c00708164e0c40187d3109a06f498c8280800b3c140fd904b0b8a02748298003000e098c73a80051e82077ca3388090ffa0694a248281a07210ec71641fb9e0a0a0404e90530006001c20586f9073e3db432581fb03b20f047a08ff503ba36dc15981b19c5a332c0d842b385665e0c1a98290878302742e980030df2414c003840b04d247b473a83af2202205440b91070fa606f4716843b207200fc2e8837a83f73db48298a0f042607ec6db8f4126b251e4716880908761ff40d29038873f000c04e86f91e0a0a0432a91ce85ab441c0c9836f12ae1f0425f80fd02225e5c75c4281813a414c0018007081609241188e2d1eda332c32581b1aa2206f204ed05320a2000c003840b013a412c9c688b1116a445488381b1050236dc102804505aa3db488094a11ce90b5610297af0456178c2f29055207236f445e8eb8850306c4829800708164e3445b87d3116a441c4589143263240e414088451e810a060018007081607bc12f90fd1eda09047168099005a02ca0d8d053000e102c9c688b1222a450c0018f0503623db48808e7504d23d040ef970e837b00dc88141b1800e102c9c688b50ffe3c149c18db7115622c48a186c5000a3d040ef8b8d28ce06941d78e752072018c968409da0a20274bda8003137238b4003840b005a0a04103822b222d027682890530006001c2058f05013a36dc0de8e2d006e06c4140d7611ed908064e880b28363001c001905320a202740d88db6837b084c78285cb0c8a102c0d88f6d037a39d488088190f925c6433790430d8656aa0dec5cb00c6538c08d83af07ba410c81c9719007e212c1bd41b19e0a172c322840b04c6097c73a8f410be2027c82186c72e321134bc288b0813f084c38295aa813b3c142e590530006027c716809d24a1027e2e590530006001c0d88f6d013e00c42e5840b04d207ec73a9101102a206488387c92e32410c217903912ae0dec39b83af264e41520d8c5cb000a027e7a0809d83ba13ba002c25f00073e7c00290430362412c04f8003013a001c1cf8f9f0dae102c21d898b207207640f985c307663d042f78625114e22a48a18849037a00041bd41b1883e027e7828f9f013e412c0f480052086000c003840b0361027e7828f9f000e0274001809f000a410c1cf8f9f04023d040ed86e10bee102c21d90390d720ebcaef42018dc217dc2e9864f033a080489d82830501027e00290431f3e414c3678003013a001c04f841f20960b547b6864b073e10ec4c5903903b207cc1d985c3081a3d0216ac09f0006498c04e409f800a410c0018f9f000e102c782809f209607a40d8c0f11c5a10ec087cd752071027e782800520863e7c3f0800520863e7c8298003013a001c205809f1e82076c0788e2d0876043c81c8f6d0d72) (ReplayFast.packedGroup 6 0x4af41a6860b22c607b4a8f8a192816086c0e5946123aa12eca834c3586860c6a604c17d0afe2c145c68c31126e2f0c2b082cf244223940a2852327ce13a42c78165181248ec5758af3248611d4aab91dd063a57ac9df4c318d562a0a604c57f126e2f0c2b082cf24762bcc921955723ba0c7435f93be978745b45704b8d950a45b45804b7182ca2dbe39291dd2e950ad619482b4960b0d0c0be87830f610ad615a852f16092c6623f92cc92930c8c9bb894894cb45b45714949a4f22bb249bd16d15fd21d627d87428f8f0b9c9a046ab94120b3c532467782fa1ec205cc403017255fa0e4c6e328b905f60e487ad02fa19dc0c68ac88cef07243d6817d149a07243d687a902fa300c33b8fdb17ea2f8c2b0816516325b1a33bc4a31fb62fd425b815f02ca15ce8ee93f32c52541c519417d83921ea43d6817d149e15fc2b9818d12d915ce2b9818d159515ce251961917ee12dc0af816523ba4fcc5ec96292a0e2da45f7417d831a05f2227c55d2f3105f63a481c90f5a15fc0be861f0a46230c43a8abe82fb07243d6817d089e58ac3a481c90f5a48fc98b8a44889f07243d6858482fb27f43d681c9126e24d4251856702fa163c0b4815f02ca113c55e807f229611e456083ff0d665a8c35596390cee1c648ee876d0ae5113e29193f315861db4227979b2bb515ce8a58d8d01e23512227c7490ae6157c3e3860b089d07263d481c912922a1c3d48b57831a45b458149db818a276a5a5ca0b14ce221453849dbadae43b441c96bc929307243d48591031a05945a589db16ae252457185612d8e23c44218b6586460d1a5abca0b14ce2c642b096c6969705940af818d02d2159c2bb8b4b096e47749f98b5712922b5c03f914b08f22bb491b95ed226a565a5abd1dd0e4a4fcc2b38a0b14b60ca458c96c70ef214bc29686632d4629c4065935f24fd25261948b052d7a14bc4a4883a969706344edcb2b13b627767ed8af493b70ca47ed8b052d7a27744ed852f107600bc9c34b2b941629e42af939d16330d7447248898ac2052a0e4c18d0b1e16443d4857702be05945a58b19164e4874398916d09be3f6c55d8af7296e4774aab8b2b0bc24d5c38b82951e2a2a640558b4f063a072406f93b32c562b6444497ce969f3f6c57b909f24860d1c2768561107a2b948f0838123fa2b6258cc7a9243a2ab48b68b18969705940b4858f0b221ea4593921d0e6245b47ed8af7296e2cac9ec914b165b03ac0788d389657148c1a68769107620f4276919723c257f48fe8ae5070230ea593d21d141a5d0cb0b4b199462544c4fc4b1781de3782583c74925b223e444e920492db2b2c1678be491932324561923b157d2326167812716de052a30fc8c913f905f64b6861f0f522c1c0c680c505260a9c1518b9d02fa0d3441c883d21da478458b832915552c5eb6b91a12ef22a5a0beca0b06520d2441c90ed2356139c0be4b078f520a4c151818d160e2ab43d482930546063458396c514612c1ea828329069a20f44fc889d13df1d24902461f854e1c1c3d6861f02d20c346cf8d3d01ca352a4e8ca451582138c5ed498597ae120c5f14949a32e5b1a30fc7070e061bf43d682a3130a283c87e83eb0c3e0c344e8461f93ce15fc30f8169031a110c03e89490c29279e03e808114b5274680580e91cd126163838703130a05a44e88e7d01c238f24e8c0e901de37aa4c2c2a3130a283a4dad6db143525664ac8e52930b26143d681eb0e0e0c3477749858f5a07ac074830d1ca125b63d696b692b303846fb495792ae3a040778dec92af03a40708e40916b22d470180e91bbd22d607080ef1cb118fe1d7863e8f7b1ef445a42eb816a43140b193de85d30ba417548a188ea121c5f447278d7e03340cf8726847b08f44504927ae62143245bc107057922d681d8dad076e40ba452c8b5114a22da47ac045101522f62b6943c91770dcc1ba965c916b22d46f248b79cba03947cb48b59c1203ac71248ab802e4da2452c0f101c639ba451c56d2555228605292109113120c8f545958b2a361470480ef1f2d184690386108ddb004c012812084031bb41008f249107121c58c488182e605440c8487d8e2e0fda1a9c3531f050ace1598edd1b0a07ac7cc46678092199c6c246e783ea0f8c02289e089df13bc37348678c8a51d2428c5bf270a192443346678cce3e5a426c3af095d212e03288f4908f2754bc093d2903b15049dc46ed84021bb476e481b8a7e25b2401c53f22451f862a093448f33431c2ff87990d811f562b692368fa3123c76247bd8f7a40c41dc8daa8f83026442747bd87660ed46d747bb997e1eec0ef81e51ac51eee77e8daf03ba3ce2393c27b24191bce0ae90c70ce11bb60ee8d848dd7454485184d68dcf5e44704466781d239722cac6670b291abe2be97748d0704bc0c4437fabb20dfa338c16b2c8a001a333c0f301da389232ac2ff0eb61a9a024c0491b5a03ac6a6464d82c6256217dc8e305f51886b2684f5283911ce06f84730f79184630493948bd74cc41ea88e88b2b34fc07881aa89df13bc69f80e31a9913be07380ed1bc911ce03580de88bb1c5c3cf444d830e06421e0cd0d19fe1304645439fa22a5c3a1cad1332ce50d4e7f681ed1b310b5603380410bd50ace1598d6303da3bf2159c1e903ce36ba100d4bd03ce076c6b841fb8bd217c479c41bd8b96))) (q (ReplayFast.packedGroup 6 0xd840be8077132a06345648abf106a542439885230ac223bc67f918e932b063456348db89ba35d2444c55f1111058626e81230ace0d840be80770aee1ec46f588db0a4a359c83a8cbf011a4c5400d80691a8a43543a2878f0eba1d64aab8a33021605849148f150e4a41f246dcdeb024e048c1b0817d00ee236c54e8bf491b705f403b8361024613746f688db06c213746f581232ea605f403b8ded0a46049c44a87b10ace15dc294849f02be380c4ca8997163a3484bc78c089c07049c03b8a9c9bdb5c045f94deb82fa063426e812306c201dc5638ac90e6234945618cbf2f722af265fc16527e51376091836102fa01dc2bf87a9031a32fc4b68de1024e0d7426e923e9bc32b2455f8a898a461cc45444cbf82fa06343d4812306c201dc6ac8ddf192632fc09385230e9255626efcbf72c322b2a08cc4950ace04626b2c4b321e2256a0a0c12b0a4605048af928c994b5c0457b4b71ae022bd249dc5771ac9048e5b8818d0536048c49d8ca50692282a652c18d024624ec5b889f585360d3441d91972a120d24500493b82462dc40c6893b13e92f262928d6714f52f0e5e48a0a8c871cc41a6883d113a1d9c30c90de824727d45b8818d0246190a5b8c12316e205f403b8123031a15fc6528c311b2a2f0c669c5230ac257f466993e6994b048c0c68ca515065aa45044ca5824606344fa817d00ee5c042b3858f02ca2dbc6ca92f5147a1d7c652916d15e532966b393f314f7351404649f59aea048e09187a913ea37846ef87a913ea15fc1678b911ab245b453d412382ca163c6ef817d031a1ea44fa856706c201dc5818a0d15ee1cc46b38d5923ba555c79892d30e2e57f465288ef0246591a6efc18d0f5227d42b383610afe36b46f0859102d2377a6f0d16d150d377e2af831b0e6214541678b912c5a19ec1f9844306ee130ca6188709b9329ec57b84e318ad35660be852502ca4774a5b955727e635649684dad9606586c5064d95926e2a0a6c6cf851ff61b4c7fc4d7586c21ec26b6d4990519359624f9634823305a40af811893eb063490e817d064627d48be8a0a93eb0c8c03b89f49ab31c5c6a2c06500d2435a69cc329276d349629195db1dea23bc67fc4ed26f927d693789f499a713b4b2388ee994b4fcc46e49f5868e49f48d0495b88fe45e233bc677157d23762bb94ad13ea0f2c89e46db887e09442204677957a2b244998ac28963291c33b84b10abe256c331965711c919de526955b148e1de425885150abe4e921ddc3bb194915ce2b0814d0edd0eee6698c890f1623f48ba83bb25762b021ddcfdb09662b0a0e5ca0d059e29a20bec18d06c2159c0e5817d0afe0eec5ff8a4b158e049c1678be10e62586c5f988dd17aa2da48fe8beb0fca12541ff919702d246fa1ddc1690cee0d840e5817d0b22163c0af81650636159c2bb857f077615cc67f84b720ea59948ee94b72aae1c94ae6959106ee1dc478a83f31a4a5ee469c93af1a8a2afc41a848929ae158436d4d4587e615fc167919d029a2e843a58bdb081211fc0658455015639fa69ccbcd2ed62af2692cac92f662f8c3bc84890ac22394692930e99ff324c46484ed232a5d62649cfdb17e915ce1dd85670aee15cc67f93f319265d4c39e830d1a72586c5614d39824e46544cb89951a422f9c23f829f1a1934869c083ff09765692686ce431b9203b47da4cff8aee236c25b91dd296e555c39296290eb25ee478a84372a0e2af41f98403179e0534239847f0196115473f48dbaea65ee4b0d8bd08ae72b24093919517ea12dc2b943bb8afe293430f8731077629049f98a470abe256c28a857111de182c43c92ef07d50eee5268731091e186428f85710ece291c46d84b723ba52dc86c962906ee541c1dd839d148915c62b895da89bb1374b464cdf9fb62fca669c691181125b64b68c02999b4a8455f4ccba8fa2a3265fcfdb158530265228fdb17cd2eb66049493175919de1b08676994b2fdc7ed8a4e991332247ed832f158530261978c0899130cbc4fe48dd8a4632249f988dd021655a222ac47f26fe234c95e87670d8a1152649d7530e7a369480880ef1c3d32268e49653118930d603f8ad698130cb45574b05a42620f497148c5893e58da43ac55f11892196397814a823315dc1ff95ed0232193c43a9134839706340e546db90ca106a0e5c1cb068605f43d886db0c8716440b48165160a0a6c6048a0b069a1cc441d883d232e22744ad87670c862812604c29b17921cc48704bc98536053419087f72c6203145e48a70960b159c205829b069a20e441d883d028a18a48cb889d0b1645b450c8731052e589c95e94c9240a1d9c3bc84e910e6198c368929708a22b9c9f98ace94332bd49f994ad15ae0ddc03f848f24f524f643984508db70d0c0be87b1039624ec14d83492a2a28021a4c3212c2e0d2436d8a669277059417bc29b069a20e441d883d028a18a48cb889d10aa162c8b694d714ca052c49d893d0e62589c90291af0ece260425b94ad0ef213a455986c5159a0e24368874b08a22b6a0e5c18d181205f45828b8d0ace30d4060859102be05945b781cb1412571c54141cb96de24dc2918a192bda072c3318a3d0ef20bdc8fc4a19a2da2bac7ed8af327e62b5403f84791aca35641628d9483970ffcaf697bd0882198c126867d06e21de447788eb11e2457444e88430ece) (q (ReplayFast.packedGroup 6 0x465460c8b691881214e61a8b70907f302c0a58a67106b01fcb804733831a20d4183873d024615fc41f81230232052c39990248963052c2588a42907f1cf41678fa52049190e70686431f8120d6a1b835e905b58cc42e444f8a26113a3f6c5210fda59a23b7d7271a8d1d2e6e08d4708323752321c4191f5913ae0ef8d78898b45b456d44b1957e1d2c5e643bd987a299c95d8ae286bf063c08c81230c8612c45268c0306be26145eb807f098a14840c68165159252b495d832f06ee1fcc3fc885511fe51541de44c58c8612c4526812306be2f5c03f8119130a2f8c5fa851706f2045c262887710f643643e583bd09d647ba1afc567240654bc0c68bff06be2fb2258c643023215fc25886430ede138c08c857f031a37844b6476f82323cc40c68ccc8c87190c3b78a870232048c0c68b4b14162cac98088e9093a2a0a3b7c64316ae159c3218119024615dc3b7818d064629942b0895b11d2057c0b2959f19a2477400785af0e4a558c3bd8f1511e21024421849d2c9624da3b7c567240654bc0c6893706460a6cb25894910711b76290807f09064a7a321c643023215fc90e8b91059e063450646438232048c32186dd02ca4774a56872506ee0634474846d0a46159c2bf882d0ac220fc9a68b8d24422d3c90188eb106a01fc93d46dd8c8615fc4168a89031a36b46e44643a43a3cc22baced323ba0ddc085876f2cd115c609380cb12d513760c68aac87774d342b08aa086bf300c9618ac882fb0e7428f8575025a1d341af92fc829f147c06596788233063c1dd817d09ba046409188e71482293430c8a190ae2291a08cc4dd02fa0eec5268a4f0246239c520848f0d86053c5228495132a04641498169264113760be83bb0246292c25184dd148a23a452388e7127a29020bec17d07761b740c68bc30246239c1dd817d031a0a6c32146dd82fa0a6c36183bb0246239c0c686dd10a6123c43a8119115629c208cc123092a3edcbde8118915749ac53948758aca282c501849507fe23a443a8a0490a729744ff926b14b51b7614d812311ce11fc42986dd08b22c9c54346dd941a1b74505485394ba11644ff417d90a60eec0c6817d1156236c4eed6a91505236e091818d02fa239c45588db094627740a683212bba50dc51c48db94b2053419095dd286e28d2455c12311ce282c4ff8a091406128c23c88e925e62812429c123077622ac429849511d213745428a831a7229da429c8530a4a236c0b294b72de24772429c3bb1156214c5388a731a7229aa429c3bb1156063442989dd09462a1454197d3276e29da4eec4790196048c47389dd1d0a05a4040932104d2098c13682711e8e3dd482e908106465e2a49ec73d08f2048c39b90829157048c0c68a0b141a282425188e925162812429c12311ce297452c84a314b623a40c68a551a7227fa3b3c33b24190eee0c6876710a6048c473893d00fe123c4ca83bb14321cf4ba98dd9012622ac67c8e8d0636030414f8b6f1c9926562b2812311ce12541ff88e91b9605a422080471dbd0eee4298767031a0eec46d81652ac6477249ec12311ce2af45eb852311862f640be8a1915391d9e3b3807f031a214c0b0893d132a2dc450cc56511b605943b88cd0927b058403f893d132b049c03f852124e6463249ecb0316e22d9425f883d02ca28620b0c07f0a42058246dc1230aee23a4292815f02ca3c5421194b68ecf214c09188e7031a236c0be829b08165b148c6883d23c2227441d91971072051456b8acf2c4e186c902873108fe13a43bc893d0ecd236e0c688530536048c473918d107a2274b628ad913de2b5a429c12311ce063446d8853132a2f54563817d16d22faa0bec12302f926562bb8b61132a14940af8165296e4774211838d17734d5c78a4995831a214c5b084950246239c18d873d2e9603048128e4d061a265403f8dd9115633e41078bad9d1a2dbe0718fc496c3214c0c6812311ce23a40b48165132a01fc4748b6f0e7a39346ec9025210603c4049820f1f8926564ca8ad4953b2af45eb8bcf17a2049c39992f7022e14bc92a90af21dd29ee07180f11d09214e09188db0946214c27b85652c5a153c8dc4a339c42404c0728e6c93bb032c23c8dcb1d0a22ac67c4995af1a305a46dc18d11b626545c68c00932b063446d8123132a5f4cb998936932b239c5ea8cdf158e2da4474849517d5236e09184a311d2239c4ca8ddf11b601fc8b68ca4932b26546498c89160d265690e895ba2da27724a2d4311759236e56c916d17b11f763ee8e36906b0c8461d47dda0ba03c47d3476f9aee04ea3a5c12700fe2a7226ec123283a13d48b8417d8d7e18820b0c48f231a2ee430c8b611079048e0be816102460d842bf84b1831a187a0bec1610246159c1b0817d0e961dbc5268a4b09ba12c42928d67197e023498a8a4100d2351430c90d50ebe1d74522830723a2032c73444b182c20d8409184dd0ace0c6c060859109611dbe6ba874b82c2048c1b087a9149a293c6ac928b148d13760c689fc82c3048c2b3836102fa01dc2bf84dd02c220d409388db128a1f742b082cf134e26ac54e8bf5096e14946b3814d233a1dbc5d58bed0ebe1d2c53d47dd824e05d42b3807717c6264c4c88a9d0a461cc497a97b90296050c5d08bcd096e14946b387e50fd21f2c3a591970fba237c4e8972512b520d60b084dd0246) (ReplayFast.packedGroup 6 0x1ebe1ab82ab03160c645ab83430ebe0cd441492350fca1ebc56f866b0e623fcca988fee8f5f0aac0c58357246a5f0c1a1831910521f945ab83350ebe062c09387311fe62254549918b0e360c02055c0ab1e290d5e491891f246a03040c5831916ae0d5c57e8a070e92148c4f793e71c26234c7fa852d028a1ebc1b4867b2c563e0c5c68ae901c649fc56943579246247c91a80c105560c645ab835726e21ebc33d962b171a230c6238b69183d0d5e540874911660cbc199932906ad247e48f82ab12462d5c19a9771063220a491a80c10ada291c1508a550c82024c4118a4f168e4d9c6d04a55866a1d7c897918b03860c048f485a90e3613e487488e123a5293e3208093104650bc6d04a47a39256fc4b8491f8556248c5ab83352ee20c64414875f246a030448f897114fa295c30c82ab06322d5c39882a1201a285c8c583010b4216a438d8639209125c625b875f0af615b48e4838127e6570c0ad8403275615543b88d7292470c645ab87310e7a3fca266c72f0abe15b43149197099914c68f0889d0a61214e155831916ae293a414cb5714a9133626684c30eee042c1bb86632d691f960058c328557063c155476f890e12345d7475788fa2baa1b5d60705af1dbc07380ed1bdd0aae0c582ab18120aac1b582d70a3a58942ad888f10a643b45e5932b16050cc6060833128710b5e1558c0905560c645ab855b06d614744919625111e224444990ed232e478416b8ab9029a5234259877b02ee0c745de872502860a8406286bf187601dc277823505190b5e15582d706d61474b12889323c222448cb89230ab64c1c09f810b23ee1decae98c3486d728fc8ce8a0a8557062c155923506d62f1c55a88c314750dae91a82ab06d61d5c57e934f160d1d5e91a82ab26f220a21b5c2ab246a281c5b58a8085570b5c91a836b156a28ec09382cf176e0c645ab82ab147a1eac7fa42ab8e620c645ab97b9112a2ec458893f30556042ca0287e50f96465c46f97251f050dae18c8b570e623fccb318cba866319ec3f042d785ae062c288836b06622f14628875714fd0cc6288818b05ae0dac9bc8b4b26f20cc4902961b113a2c9c9c88c52866328ec1988a8086d748d42ad928f112218a41b5885319265b9a1b5c55b251e2244314836b115f3e945718a0b115e2bd21b5d28f112218a4523858b18ae25c45e042d78542062c595836b2f860b5c5e28ca58eae314216bc2d7164d0dae0c5851106322d5c5b19235251e2244314836b0a2229e42c58c5515ea44e45e04b2b83160c645ab80c116560dac6524b2b965630266048bc496571cc439e8b2b1f22387c07692f5164d329628892350ab64a3c448862914f2324e2c580fb15e93226398873718a130f63688f9898773a3c8aa8dc4982f04042864c09a33a2bea5e1cbc30a120ea40ac4bc3a17a11ac2a88682971b1284b5f4b7181265284a69954294d7123c5354b0996122bf25b7d1e517612d9638b850c96c715642ab814a96c3045c93b4b518ab64e3c91a8b5096af0c641b380029513281c56f8a8915f90c260ec8308964f2c9c0938ab4969f3f6c62892a3029529e65418a7924ba29fa16bc74d05ae2d2e77a8af08917121c2454b2b940e28ec16b8a7e96535734a7845418bfa250a127c5510a821104127843e92872cac59496fb12850db628a836c8397072c5434b2b965235ac0ed8d789653363cb7d8ee28ea710b43a9417d819605f2593d195177d2a4e5948a92961701f407a4add8ab2121c9c44aad9df20b147e94a9d85823a3a542c0c52d8529ce32786c090a74a3c447835d10a62ae2245c49115c10f0e2488299010218742459441078529ae14c93a694cb15143d34a55855e531a527c7af26e10dae3d5836a948f28fc4b88a868b0311f45f5448b8b02122c30e967494731b147d9475989ee1d649ff4a19a23e4ac2502c1c704ee5ba2188c27704ea0c421cac1e107290b560fe82d49003077c40049f5808e5dfa4e8c1192d3d1cd6193873492b717a44ad4995823254024c2c11929f122ee45d93f890ff16fc43f45eb8bd6447a4b6c1190f71232614988c8813b083c04e496b8a0a2d8a34ac43b232116e62dc869492cb2b744b2495b8d8a3f3a180c3330601252608c91e688e31564238493d8b6a507a48ac1d9122924de0ee8dce9243158c66848db8232540a464c1b7124122ae06e80cd267121d6049835290af49ec4494853a5ca49a241fc47d17b51d9e2a08b0a8e8348d45ce42f78ece0bdc0664733891a121c5e646ab867a08a233bc75f03864fb495c44b18e6e1cc453c4119831e04621afc2cf14e10d2628b91ba85ef1afcaf041239c9e398c1628e5482330bdc2b3812306be04642bb84b711d214940c6815f02ca555ca5b85af0eb21dc43cf87a10aaa116ca448751002e003c96983c721ae0cec09c42f782321ccc25882f72ea62fd45ff8be3149a15742c5866b10ad0bde0c684b10e660d7c08c81651b2a0bdc505829b06910bde17b89368963063439981190afe1d0435584b1059e19dc56347418246159ca97818d0e6604642bf86ab0c3e15fc4e888c92c3613a40a5874115851aae0b2835f023215fc41f89f50d5520fe2bf961b02960b3c17b8af28e67159c091835f02322674901818d0e6650dc41f8bed17ae2b245b48a4c907f20fc4298a0b147e296c53893db064a5832429c92310a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dda2b8c31d00ba04d4af780c50ae25c0c5c2847d10ea0d322b8c05d0a3a4924b58455f85362e6228ac3070439137626e85850a2a59ec02e451580ba1474b128891232e5a445af44dd8776062c5af91f700b9062e0c58aab077748d402e43b1809644a44b0956682c301740b083b113f21474b128893113a27bc55543b1a90a01720b0c3b1031616140b0919f143d0ec60b0805d2e06289c23e8a2f0e9258820b0c18b02c2017428e83b082c316142be832302c2214c02e897912f61cd48d88b5f234227ec236848d0e8a2e04b1a8b7882c3232c02ec05d26460eec517851502c2137409391f12d7905860b083bb09ba145402e8b79094a28bc2af8b8707420ca435989db08d1157e28a83bb145e15c426e41618a2a13741dd834302c201742b387b11732157c5bc952f08b22e1a2afc515077628bc0938b9909ba0ca414d8ba88a3f1af4b26451580ba0eec0c68aaa89bb0eec0b08b9c8777017428f83bb0a2a586402e816109b91456491805c8777017428f855f0a2a4d34518816180ba05842c283bb0f5206343f4851f0e5e157c4598a2d13f20a6c65e48b380ba1fa4b0d851e8fd301740b0858507761ea40c68a2f155605245cc43bb80ba0eec486805d077605842c28119064240b48ce833b143d0eee02e8161031a16143f483bb22da2aaa3f4c11923fe45ca0b0c18f00bb1fa402e8585063e05845ad47e980ba1614515816116b60d1c16c8b9482c30584553805d123e161202ec18b14562a9c02e8b9711862e5202ec18b154e0534515834300ba2e5429182cf0e622df43f493f316ea2da403f97b91706596c5428b928fd3062c553834300ba25cc4bb919d16b62e541678b7d0e6228ac093810b02c650144b887e90f962dd486c88df13022d745c9416182c222cc5ca4161831605842c248b3972e04d40a8897312ee1d2419c9703145606245c18523018a034c06c934d240a586c296856111a6214c5be81452a1649fc459416194562e540b0961b10a505865ca8a2b125a149c5ba8161172604d40a8833d0312031434984e51706283ca8c88d0925b0d0c25b813502a20cf40c4875f0afa25cc4bb850d00de575c06987712d39247e8b68a2a91674fcc5ba48af865e5a1496c43158a5e0c5242bc07f2dda123442b4685a75e35fc89e451f90a60eee0c6818f0b0a147c45785250ac624bc49689f9153e148c342866d094a137448f8a9b07760e048e4893b0a0e5cba342c51f115e2a7c2928563155222cc2c988e708da1a14550866b132922ce0c788af1552147c54f89f902321ec42c888b312921a1455084892079252654f892d22ca4fcc54d8163148d22ce331866b15420e0445993f28a3f063c457890d0b0a058429285630106283c03f89490a3e22bc0c68aa92c1626745508aa30aea1c9497a84e51535252645784dd1247063c90e8584923f25a48d4490d831a27e2457c8af264522ce0b18442915f15fc167852520ea544c0a6916d064257745188a25121a287ca1b875f067628b449d8949091e288a429c85317164c8c4298b8b115e063455248afa2da28a244aca0f2a324a4243ac839108205148e5945690a748d45c743fb85260fec25a482987960f6c28647e59ba607747a6435186a2452a365c6cb0d8e3c4c7a481dd1b991f4636286c720f11b46b558fc321121b5c84046978d2e3ebc7dc86c71f751a5e34b86d10d963efa34bca391f6112d677086cf0daa42121fdc6cd0dae41ea1abc35701c603ac70b43579cce03c46f143519eea3c447a3908126b23912199c4010889009e0088027020a0bea18cc4b529190abe34b87d08557593cb6b40fb831e0aac0c580fb06ae2bea155c0fb06ae0aac0c587e516ae0c6419983fb15c64d2444991e1112218a41578a0b0a3a121c457856b23320e3c392866306a254946e2435192a6042c0b193a904b22a5c112835087f70aac3f2831901820abc33d825d04b258ac74f856d0ab62d5ca6386c301f60d5c0c58333044a25344a88b0315da282c7ed847d0a3a46641c78af52da61c943958b8d111e2b5c61a814514420fec1bb80c509ae13bc4e98cf48fcb0d5c0c580fb15f62bfc2488a0b0a3a1f949498ae28fcb0d5c0c580fb141615b40608afb15fe425c44991e110aa1474248838f2d7646643318af50e4a472456b8c3525d25ae23e8c7d11836120c61947af8ad602ec0b192d2877b02ec9414355a75e5eb2180cfdb189d0a86bb88cc481f70c6415080fb06ae31741978354854303ec1de835706320aac4148c5916ae0a844f589e91fb631442b587af0fca0c048068b488fcb03044b847af94aa190443a8b48877b03ec1ab8a7e86a3070c67a40fb8f5e03ec1ab82ab03160d443f282af0666156c9da888f21da0ef4243812727122d449c78127029a12cc0bb953d18990d4607d83508fcb03ec42947af81f6156c1ab96c081f71ebc0938319055620a41ab80fb0fca0c0444a8c3915ba2d3244ac51d0ab612449c4889486030a842b58b5705560cd4bb8831910521d7c2bd912f060247a452a85b50ee24ebc3d390c5298253ca44ad293166d1f963d7835701f60c6415588290ab64ed444886290a3a162c5a78c548f5f0d5c18c82ab1052156c5ab8a8309225b4c448919714f215ac3bd94d70efa1c94533866323920a84060825d2d7229543444357831648d41ab87af1512062c58488c32f85) (q (ReplayFast.packedGroup 6 0x1ae600a96708d6b0054b654687802a58fa340c01529ed19de00a950a8caf0054905463d802a238a31cc0150cad16ee00a936a8b73005435a45b7802a481a2dac01523a916c600a91108b5700548624159802a05622d1c0150b7500a600a80288b13406477b81eb1b4d161657882cf18a115c608c87b48a6f0ebc31e44e58f6a505a263cc9b19f60b1c67444c182323222240c555246e15ec360447782ca4fba22bcf7d1d3213047b8445382be1552208c5691ae6135a1fec90714c50f0e7558fcd059240721d8d66327dd0dd66508ca30aa90cbe1b9832f08ea11f4619437388fe12242488c24865f310c2438c26863704940b2829f82ae22aa092c29f0abe269c91a8124853f0a7c0929235124a156c0cf819b0a3a4a3c448889b232e210c3be834d0cc60a4c8f1805c853f04945949235124a1474b12889b108659b412a412982ca033a092c29f0252049418d8941062a261c26f89e886370c84b0b89e8862b1d7c0ce81a1067a04d417f429f824a573414f832122da0cba14fc11929e2042c0cf81a1031a24144a787312f3e3dac1878fd683934d5c76941258abe266409281190b6e066c2d281a10e764f1a092c55f0252266448781c9023216dc0cd85a503421ea4092873b133e269c4908e8f059e1cc4186825513225ee41078211118a26320e4c55f053d04a62af8129062a0c6c0e489a686e31bfc0c541258b6e169409241c98abe2c1c487412983920c5418d818d02522414583894e825304a414996c5062a0cbeb0b892486370c540e4818d12aa157c4d7961713e50c560e4855f062a26bc190818d12a90c560e4855f06460cbc14fc18d1269096e48d890a84ab05940b18114825304a40e4c9ed0abe266490e89e882ff1eccb7c4129823204540b18b28824b1cec37694f0822b4d6c02e40cd84aa0172011c015033e48b200ac0150b72008c229801d8abe064200ac02308a603342af80230f72045483a802306e200542d585a3003a143c293808d055e18e4257907920da372ca2e8d5d076e1a2c4db89bd05360ec208ac55f0f72168c06685b10cfe008c4cd899313464a7426384ae819b157c01180cd08a6064406e80230ad203342af845303220ff40a8907509f215e41b981890f3a14da07dc10b0a61008eba780cd062a008c00a801d0ace54bc04685a30b56049431c80fb0b6a1ce41b8908b1bb241cc1db89bd138611dc14d805d053e3f12011c315019a008c08a849d0391045601185a30b62045433f4023862a26240928129004656e2094c125062a262408c85b50b461ce406685ed04b605fc4de89c30cd604a4827417f862a2624092825b062a04641b8817f0cd647cc819837913bd05fe18a81190b6a168c39c837113b205fcaff425b8b460c5406685ed023216d439c8585139a271c4db8619209103ee2af80fb08ae26aa092c4e5062903ee18a80cd04b603ec08a855f1325045618a85b10b46262408a831a81f7102c07d80230abe0492011c5a30b6219fc18a8119019a0dc400a8375004657cc24c90b70bda5174138827d2b7609641069548824b26ac4cb898f1266268a07dc315019a267424e945d0d16049407d87ad1356265c4d9898f1e1a460c6a840fb824a033418a849d081616d42d1873906e216c483990830822423c34380fb295d04960928315819a0dd42af87f5062a0f0c4d5899713261cbc240898f2432157c1e189ab132e1cbc18a89930b6a168c39c85b10cfe1ee48ef89a287875d3c3fa8315078648d44e643c38ae21fd406686b306ea48641e189df0902270a2b8c7f50ae248d44f845718abe1ee42d185b50e7215c4ba7829b1f89161643289cc8ae30c543fa855b2762224c44e805d053e4d2c4e6814b260625721fcc29f00b90f0e3fa855b0a36517423685831122465cafe43b187f2568218ac3150b62168c1d886810cc6102c3fa801506ea15b406083c3267a11b4ba7857113be259c47787788ae316d42d187390b5618e42af87b9211639343fa855b0a3611dc2c181d91122465c2b895db13b115c61b890730b8618644c7884f0d720a6c04c8f1b1f8a08ac7be43b1876201720bfc17f13e1157e07d805c89cb033412dc49d04b513765d68e4c876303041d844978ab64b221e1c0cd06e20dd42b680c127950ec62b696e0866b5c0c0c8425984b2017218dc0cd06e20dd49764315819a125c12dc6b328b9062e12d805d8316017418d4161863e4b8c15b8839108220bc8e58315251d017602e833500ba058491a83b126f50eee18f964a876346745af418b8316017419ad235145d062e26e83b10b0a05860b0805d0a3a58944498855111e43b40c58127096605341dd8177018a2d7402e855b0ebe0cd42bf8b87173254d4b4d969507fe283c1e18b7882c305843a0805c87630ec4a93805c87630d0c02e857f03220c741a1805d09ba04d4af780c50a3a05842729703171211f443a858911361f7c44a83b1231a2e6a1d8c16109ba2e740e1805d0a3a15fcb818b8908fa16244488629026a57bc06980d912fa25fc06282a7243e214ca8583b10ad622021d8c05d0a3a11f42c4889b0fbe058405883b12eee03d45bd80772f49139602e84dd0a3a157cb12889b10860d3427295188abf0c7402e84dd026a57bc3af80c50ae20a4ca8c829b2e0619dc0e18b850d160bfc2af847d08e254eca5d8b7f10a6223c8a481452e76) (ReplayFast.packedGroup 6 0x19cc603857101b2034c204858102963f6c53145818cf215f40a8812517721ae22b8c119051a10cc19c8c3714c647945db43fd92f2046423690b92e1203746038c37051a0c8c19c83fd16662eda26cc48b062625a41a2846d0232157c33d8301091e11fc26c897d2d262b4a26cc1192c92303c65f89808917104424586630922136433d96ad0a3a14d226cc47d246a30a2245c41106260d14236823b048e122c85c970901ba0a34b598339091a1dbc8cf8c0c89170c4c4b4834509b21d5cb49848a89b3104418989690cf648d45714411890e157c123846d068a04642448301082219cc33c8475062625a411d812509b216dc2b8935122ce153c57d95e30ea915c6092897b08660cfc06c80d30f4e26049ab86b889b30464244830108ea0c4c26c8c470646461c62244d988220c4c4b4811922ce2bf4191918715f510461898969068a11b411d82470232121c241847515a6303cb8480dd183e0a3419c8b6f14ad0c4e08c855f09b20c4c24394a6862713642af8119068a1044243847517d2459c1898ac489b3157c08c8345082219ec2368663024a2f7c2ad873308fa2f6c869935122ce036c06b83f3157e21b40a596ad0d7213649b2441188224b9c2b885812d26232a2c0c94b0b0115c61808bdf2d26252a1a2c3450db61f742b885cc8eaf12442468ad48ae3157c1a286b3048e094409286bd0fd215b425d87570ae2057c0b292370e421c644a680f11291173635985cd2885232e2488be08b9b176c2ee8119055e1734465814a8db71f742af8757068a046436d8979186e2f7cb81919f176d1b6e2af846d068a04643ab86b30d160944123866307fe15b436d88ff17fa25fc56295cf0f1623dc8cb87790e622fea4bfd39325cd23fe1ff86b30ae223fc9c980dd08ca0ea4968836a91ff25a4345866302322bf4191878b11ee465c3bc873115f51f761a286b302321046243848906010d163ab868b0cc6157c2088345090e20fc23e84871856156c3ee43458eae10444bf868b04a2091c33181190abe0c0437086e3068a11d45f48c470ac21f761919184868b11b408c8c3717be0c8c3c587dd11fe5cd4421954501e20d124bfc64f0d86566c36044118eae193c33d86c10b521dd433d875708220464180847d189648e462444118eae193c33d86c10232157c3da824d082216a44bf8339057e4b6c1a794a288231d5c327867b0d8216a42af823b048e04946b6897f0afa036406981510922261c25b8677086e10423abc55f0d6225b43ab498788fe260608c8c3f1fb629b24a5c49108fe2fa23abc6b10d7e04643ab867d065d1d5e35886bf024a04642af82f710221d5c4c092890232252c23d919d174526065628ac108f62b1a3abc55f0d7e1ac40928811023225a43ab897f892225f623f897a8eaf1d5c180497b82322ba44b48be892f3046456f896917bd25de7ad82c51d3125ce37a857092e348d462f4179907220ec87691ab232e46940bc45858b0a052a4b4c1750686259e08c819092cb0d041474961864245f24aec10900511a5e2df85ef03ca189225ad3d91cbe038470543fb8d2e0fec36984b492ab09ec34149538bb21c2a4a8c6090b4525367088df5059239324a4ce9d1f020b247e248fd844a02ba47dc6810e1123b67038f8d05723e1a29ac53511da0c0229ac535031a2822476d235150521b684d87372be114d629a8301031e2774525453582ea157cb5743bd8e6e05ee3c183bd0602241c53b8a4b0a4a2a0c3d8818d141230c419488ed283a239c47d88fd14de29644369175019649fc29a817a928301bc01443bda4722a0a005cbe100162ffa02ec3bd00b91ebe3d7805c92775bac02e424f849e0172198c33100b922ce459805c8ea71d4c02e49339432017236dc6db00b90bae175805c817302e402e47e98fd20172497d57f00b924b6ae5805c924b298402e46ed8dda0172491d62b00b9247eb4c805c923726c402e490f92ca0172486d43900b919d633a805c849b093402e4243848601720d3c1a700b9091e123805c847f08fc02e425184a20172125c24b00b908d611a805c847308e402e424184820172122c24500b90926124805c817f02fc02e40c18182017205dc0bb00b908ee11d805c846f08dc02e423384660172115c22b00b908c6118805c845f08bc02e4227844e0172116c22d00b90896112805c816b02d402e46738ce60172156c2ad00b90a8e151805c8cf719ec02e425d84ba017212bc25700b919f633e805c835306a402e46798cf20172129c25300b9242ea86805c920f063c180c55f060228f45fc84df18b1241633b910a8603241c62d875f00ba278c19d890515f204d453e95ef0602034c06c856b0cee1ee4ab0923305ee09c413e957b0352478c066490597f20c84482490794fa2fe41918b0718b12416b0b8c5891c706343da47418f521d02469c18d128922be4f389b4873f450c1cf4355829a22ba00ac01506a90ef600a83bc8543005415048d1802a5542462c015178522ce00a972c9147005494d4895802a2812432c01512750bae00a82ea8c2300543084853802a228a420c01528290bee00a82fa8d5f00543574683802a1a0a3c3c0150f0d1a8e00a86a2905f0054bab4811802a5c2a3fac01517b91fa600a94608efb00549cb4745802a4cea3a0c01529891cd600a920c8dff00546c146ed802a2042097c015025d))) (q (ReplayFast.packedGroup 6 0xbf4b4394a5034e0aec01442fd928a0d046cd41af8d6612740a3886d0f5a119c2038469074e0ea43c094dd061a04640cf81af00520a8c05d83571f0506be08c819f00220bf439e82a3035e085a17ec6772b3d085e9528c3b05763a3a0d7c8cb046e5e4a0a3c0dd028e06bc17e826304ea09e42af899d128a1274183821704323e147fb8637262a03c405d8e14828f06bc11382630d6612740cf894b122a1d6c0cf86b3035e252c24e8263044e24542d0827905fa037413a80db133a1ca439985090742117c17f86470e3602ec49791d90722031424e86c30ace3b0c22481470abe04644988fa52ea625d44a987f692eb0c84ba94931a0923c0c820903712623cfa399c0db04f209d40cf849d0d66098c11381af1296245439482fd08c614f439980bb08911ca6054819f004618f4a124449893a046412e86f50b2611244ea872892e703bc6c747298e52410a4a9ce2301e2409a399c6b3093a118c2a7853d033e06bc4a58263044e245413c82fd04ea02a45b3821b0432254c39982ff0e4618f46b3873c92a712ec2bb82df0b1e14324a5c3a711fd245637685a30c661c2a47fc62d16a506be113855f05fa098c06e827504f2036c05486b3093a067c48a81af0cf24294417856711fe1bb41d386090dea164c186844891ff127433c882f0abe23fc284923091ff157c3598567093a19ec4ce81190d86118c2a8817329a619dca9b95f329722d9c18688ff25ae3fb48a58d611b3a35bc498c3b3100106be24e870d02320974385855f033e163c05d805d00460bac15d830d035e1ad4a5592a4922b157c4ce80dd128a0bf4131827504f2036c359849d0d860c14498870b122a19ec33c90a51296024c7768e151b363fe47fb8f4b1ff9252ebca951f0bda14f45b849318abe0c1424e8119126209743f38d9b1f0a03cc7fb49318abe429437a977b093a0c14049893085fb098c06e827504f21acc24e899d0232232c11b870d0e161eb411a82fd08c614f42a8894b190606ca4a5c6b3093a267406d827904ea037413188cb046e1c3438587ad046a089c0cf81a7041618b410680230b46252c15d82f492972514498ce151b3603bc7fb42fd846a15dc27a850909f60e84a09820b041a141c28482fd128a23fea8d8e1501de366a465c5df12a521b6234846709ea25d23eec0a100da00a23b7c62d2dc51d5e39693d903551d566358c690aa91cce27b96cc8e5b4f64596446f88de41b222dc45b0cb11b6e3ff8930825304a474746bd8d7a1b3c36a908c8d7b41fc36490808cab04d445b46478e421dd2048c3af0121180e2da87a68b031feca2444b58ac2490a240c0eb01ca34ea229c0e9096910c672f80f3162d0d1608c857b0f663242189cf171d820b2c84542f79db23a641658f7c85433b8c74e82cb1f8909364308cf319520b1c69b42479de20d140f58eda835f59dc25e8f5e830300e40d7405582ca060433d855f12da015211dc1250b6e1dc43c982a1057d0226218918880ab060433a867d0cf608ec1268247024a0c4c218842500aa114c88293ef011216a425d872105ee191c24042f785ba0bdc16d97b6811306041898431085a19f42af8247049a08ec33d805508a6441426b93ef024a04643f489d70bfe180c2fb86bd0c020a1c4b3857d095a0c1c16f830d0b02022428684bd1155160608c830d0a560f84af24453884a10c4229405583020c4c21284310cfa093402a845384b6324479382518e761c64229405583020c4c2128431085a08ec1268251048e157c2c085a909761c8438d871f0f3e4fbc2e6865505120a3418d806d2cce07f402a86db29be155236dc55f290519561a0857d1e5116060c0867d0476093412381250abe1fa439d93ef0b9a275c2c082888627060433e8313049a3c4475f82cb058a420c8828fe08b9b0b7416d82888b03071c182448b8ebe0bfa12dc25b1dd2122c7f24571928a0d048358f07058e3f72204c5f70bfa0a220c0c18107fb157c4b3434583da3bc218dd06b1e0e0b2c75d4283879e1aba0c0c57d0626093408c855f08120a0cabb818102be4a9c18d8165095e0d14ab28307019d0c6e2b892a7060d060606e80d327e2093418984090506046425585710302061c2be823b04a2091c2af816d02ca0c6c1fe8f270aa90c6e18d811901ba12ac06995770afa152c32891370eea17742ed80550b020a24a9693e88b0307f4186457182ca3aa2141c28308120c4c12681651d521beca0b42838822091c11d8339026a19e420481250abe57bc141960f05110a0e1418654881308ec12381250812160419c813505ba0a242e686790d4e12ec390816d0ae1173608c85810672091c11d840905ba0a24143872d0302034c06e864f06260934abb959b28861b042ed88612aa605b4a9684d88b031024208c55f060d10262be823b049a091c2af84092cc60af48aa82bf02a205b400c80110b5216bcabb87210ea21acc06e869329ba0a2c04681d7043e25cc9f74409867204d41ac857d062609341288247024a0464430815102da0594af791352e06034c20485550e420b0c3ba85a30dda0044b1e85db095652848a584111f1115c6144828703024e6226ccf1121060b2c75f448b85963a8a208cd0d01da37dc1658df287fb15541ba8cef058e34a21a2c56b0a4e5992189c23b048e04642af83450626104424584d912f20ff4612832f08f2) (q (ReplayFast.packedGroup 6 0x19820b8c357216a15ec02a8125075e1ad431b877302e2033c1e1823304961a242dd41718d2e0d5c664816f00aa131c12b865f02e116ee74b848b0b7619823fbc3610fed26460b285d50bb20d841ab8119019e1ee4319830c8d2f0d8434b435786c20d5a34bc1192cb10d5e08c87b90dd21fdc0928357061a0c1c16d86810d2d0d5e4b387f702321ee4380965900aa05a41ab86e9030e264434b82570bb21dcc11d49918dd226443c787710f260afc13a9588932309e434b498f82323f6c5f849818b8e24da20bc33d082d22b611386fe8f9b16dc3d340858132021234bc7a7266a5e72330d0071d4e0b247e4448b930237c220bc13509150dee1b4914c837f1c0cb0e41818ada1982042c419030100ce2df86d30bde016c01983b70d2e229c45488ad228621243e681bf06f60df4042812b082e4bda4c4c2db068125c615187b89283055c34189410d5d241e6008971120d261e09787449303387c1648e0e92ff04643da825a92fb1d8430485091ebd1c9e393879e92f718f424549758d7a3f047e186c71f6d258631e82fe92a75ec457f42c79ac6364c1638db4929f345c68d86c51a31252e0cd819f0199189e3138554927738d471886c51c6524c62b6922a925f23449b9802889cb04642724923860e505a48dd4910115238646893f691b305443be442b82d644d4215867091a70c14441c217153921de2db879e90e3098c0c545578aae2d82431cf171daa07946b5484791062c7a416cf5b1d320b247be47f782321eca3eeccb916051f5e9d18ac906562eaa39fc5a12aad1ade76d92451e45193e32d864f0199198606084468b9333ac64f82c51915161e2a6884b0b550d8e25e8006850b098c3994199848208fc25b84bd2b32492a064c4b701924cc427d84f103321a24104805316e60fbc24f855f033612dc2a684bd03221df45aa419981921a2406484b7266213ec278855f0332081c10283ef0942127c11f87b9000506660cc84b701924cc40cd8285049601541b18c9504390d8e2a484bd0a760f5c04388b308890a160648053096e4cc42a684bd024224320ccc4b701924cc427d84f103ea07cc1f7842d033106d62df85ef0be506660da855f096e032499885490a76111449d849f0331078e05a8028835b06b414a829917e506b658e829b1681032606880c9075e12ec25e85870e7e015411981ad0586078c1b182850b77172420c87c08b0f14ec064854d01a205ca1b1cc7718fa0b2463d4285991e34bc1648cf083c7348c64682c919d906663dc8cfc81a312dc25e9598819309042af93bd009606640cd854b0a9212ec27d84f101920fb41f496dd0c6e2dcc2dd81f5046a198425e84fd01a202845ac80290d6e0a1489788d319ed034605a87328193066427d84f125020f9c12596cf035a066c25c8077277a012c05883af097a02d401480572b2a019c40585bd019216441868cfc819306440ba8cd51a0e12dc06486c3190a32cc68281e32231032623684ab0192112c5b1858711361f7c07a947701361f5c06841998a9a152429d80c1088e0154486804f0a9a0d8c4864195832a065c0cc8f1c8f5f284419589f6820712f40818436855f11b419790d3055d1cce27f84fb097a1cca1b8c37104a51eb631e926700511e2605693f101991e1e18f8b328553018c1544757a34e0d2a273c34b107220f48d591e109ce1d5a3c0c18d15ad1d5e03b878902851cb62b18bc88de7078c73d46eb81821eba013c01f004d05f623c817c8caf15ac37542a78b5a0a9a323c55f28fd189e39097be8c2b06743ee459583fa1daa0d0c1a10e36168a2bac5210ae9128e09288d888df05ac379440d83c61032175c0bb05d5107610a8846866311d41bc833101da039c416841c889f0de42898d51089321dc4e7887710c621c40a283790aba45ac07092fe88430de42374331a4c2038c22742b58c2a59aa017c18d12c20ad41919187141600bc8d0834709da47c2194c33104a50ad605c818d243a272c4e48a67056a2b8a017c02f031a0ca44a78a0b084245a455c8449152e0c8ca904449a9ba035c3598529017218dc9d9894b135a42b432b85dd198e04c43c34421a43215441f994dd01ae036c359856701722b8c2b0894f0a52046414a8a970c6e4ecc48d90ad0cae198c1bb8cc7023a1ae40b9872501621082194caed01722b8c23a84a506861b0c08c919f130a2ae418681d9038618dc79b8627207500be05c8c0b0ac2063456b8329138226fc2bf802f0be902e60c680b8817f02fc22442a78b521674153900286631bf40c540b9924602e4198816309461cb41538119114a33e4251872d054e04642ca86468663128c08c83308c4f189c2f7946f114d1cce03a80288e5b0304251867b08861a2408c8647818219ec240c2a304b90d5e1ab8e071cb603947c4445f80c6008a0bcc43103561d5c22f402f805e05e4b5e445f89023522229c0bb0893069c12e42fd8862452c240872d1a9106beaf28307043d051e0d782a7093a1acc0a3886d0f5a119c203865f0aa2153c29e8469074e0ea428384f50f02537408c819f05fa0c1c95c82db122a1c8c39e86770f5e05ca17ec119028e537424e86b308d20ea4233853d0aa20aa40d7818d10da1eb4203865f074e141c2848781133a0a9c0cf891505fa10c4b679687128a0d0473280e91fed10c6229843085532384154808c85fb) (ReplayFast.packedGroup 6 0x46457d87250466015411c822d0abe049406795850ebe1a2c3d087710c4e4d5c46085e1100625e4756866b08da3c6492b93cf20dd0c6e0058969023202f41808055047208b40678afb0e620c5e1aa908e856f002c4b482e5019e046418d8ab5063e0adc7ee94032cc60c5a18dc00b05ca08cc2af80cf060e259c7ff872522f64e8a18bc2330abe033c18d91550ae10b9e2978055045a088406783231f4e419c18b86c9106223dc3c5400b80160ec41a782e70abe13745d5838f17c64a8c28e8a4c871f156c02a82390abe033c1c7880303020fcc1ff8e8317da50d4601438f8abe08e402a847b135226942ad8233045a033c1bb838117ae50ec28c889111260e3c8cb88550cd219943bd872b149a1214369860f0c3a3834771859b0b01121603f83c488f711b4242847b17c64d0c5f644dda46a0d3a005c3b1069e02f402a82390abe04645ff800b0a365a442ad88ef2396160c236934308860e0485543b1869e02f402a8239045a157c067873d2ea6423c1aa923517fd0d567e286c9212209f426e434f8abe046452482e7174e02f4180822117f61cc4291834f17fa0d549048ac50d225eea1a7c55f02322fec524898f05ce2e9c172805504720494067875f2b0a1e8413e868d158a0b3c4bc834590060e3439a42e785a208cc2af80cf060e259cb3182b71fa10b9617282330e7a0b9c0b280cf12da4fba173c2e50e7a02f42af8233045a033c4b3816504b6275c13985a10e421c7c13d872704f20ec44b242e5819e09ec17295e102ca157c2b58233019e1d643cf8771057e248a172c55f045a1394139827b04f2089411984c7069e25944c482e505ce02f4119855f024a05940af897f068a042434292dc869f0ce41a743fd9322422484386c91f7908a606794db2dfe1e8205ec0bd11ae08cc02a8239045a157c067830d060e07640e182d1132e260413d827d04520ff24c0c1d90e1208544cd8fc11dc6363c79589811f85266e4cd899f9af203b46ff499b933e266c6b580ed1bf1266e2e7899a933f392c0768dd6933724dc6338d4710121ff4a244997a11e393478d8f5109ba5cf413e87fb2122450c6334993aea625a47d240bd8e7a089c02a822d019e264c41595970e1209f413d8711044a157c08c80bd0321264e46b855f060e157c46b85d5220a0c3410a81ff138a264c17f813507f9264e11c822d019e09e41b548d78466131c4cb8993044e08941198055045a157c067870910561c4413e82772b2e244410c873d017a197c7ff40bd8ad604940a881890d06235c0b284f9017a116a4cbc23308ef033c23b49938466015411680cf04f6131c38448d78afa054446b818892cf033ca51915527dd0b160678e111bf20b146fa44e582ca0154067827b0e1208cc4b383b1819e0ce41a783b109c92646b798fc10d8a1b4c7e1496d85b6096a4b1c04f16e525567cb8c2d1f3925462d285b30cfe252a476c4f726a5109e052815d000e109c8e048a180fe3592430cdc5019e4fba189c0cf0626218c78582cb03d6356a34bced505963d42330ce490da6391a32ac27d06d5189e2ea86388c47028423945bd8b7a1b5461e45bda0761b4c7cb44c19f364114366904c843b0714a48821c836306c4a2c847f06010d861658efe819f0d84067448b9f42122c36986c920c1122e34b905e87872f4408b8a4086b7089433b4283805a5d82067c0cf12cd05c64308626819f033c18680cf02e208cc0f88283060d0d66324840c850725b4151811906721ecc358828882e305a402a896d0546054409281710232095c1128359254e070caf287b32bae09f420b875f21661c2c008828307c24c521acc307019d0c4627d84bb12a10a0e00c8011097a0a0c04640cf8232033c3d9423b91422f7a067c0cf12da1b0c0b8811902be05b40b281690eb2015418882a30d260cfc38587a70ee21dccaab8527094e200c264838d04760f0a188c6b112d9033e1ac805512da05a406794b50c460a8c1888256819f05a439e8119019e0af400c801101160ab41ad8f911c3e038c735844d12a90d6e08c85110981033e0b481650e7a04642888783019e122c11f82331d363a5c04c80f106b61306ba984c102c2333a1adc0cf04663a5c11f8e9b02e2405c808835b0dde40821acc73d06b216f40b280cf091608fc74d80ed1b2236941648d548b7b05bc12580ce87870154092816502d20f0c067848b02ae08cc1468e9711560ae4029866086b301544b687830d8604940b881190caa05a419f89550ebe52d4151869d2c3e1ac41ac896306221c2c12b854f0b6a1a242de8181094e0ebc4768d3d1b4635ec15c8d9c91db264c4c8899703da23b24cbd0151c320ae4800499193223e2c0768e18932738040768f52932326442f4864b2639264680d8e1d057240124aac2bf0ee21c7c5b647f79c7e38f43628e408dd348947fc46b59b42514c6b046978d9a419232fcccb12d251ea2ddc27d12a9131e0b2817127de4504a0b817186c204640c8836102e204643d992870f721ba419f93be86af09e417e417186ae04641b081710f6642d43dc830d060e1fd40c8417182ca0d8408c87b906ae1fdc85a8991024a131c2da81710b45131e1ab80cf0496122c1198e9700aa0f0c361862d0d12131a0b8c357019e08cc74b869706c204643dc86e900aa0f0c125848b0fee05c436194eb20b2559cad884c78572)))) (q (q (ReplayFast.packedGroup 6 0x23247654055848e1ad2019c2a3105500b6764802d2a2e3582016c1eb1251002e2af816502f6033c02a80fd047e00cc00581691ba9002e019815f010a046407e8123047e092c02a802d0d1248f41fb81f700561c6c076800b032a033c7ab8e9d0c863eb47958f810132440c1b7805b01fe444a016c23f0496015400580cf016607dc01680ed1eae190c0b6910283ef01540bd800b019e36046ad874b006a5d82059c20b034e048c2f1823f02f6002c06780b31b02356c6c78d791ba6192401a85bf0da65d84206840b012d02ce0d381230bc624fc10581d909c208fc125800b019e00b40768ce71eae3ef479580990bde36fc20f8fc31cc205b4059840b08c209420b6c0cf00163d5c02a87cf222a0b92019c15f01fa08fc1258055023202140bd800b019e351c7028e491c1a37fc32481e102da082c3308e470b7e17bc019840d0be643d471d416d861a04620afc11901fa092c00580cf03e20c1416e82e302be381471b830f1c21057e08c80fd03e20214091923d00561a24125815f00aa05ec00580cf1b0205b46ea415f810a046407e812303e248f40158689047e092c02a800b019e057c0768f5682df0edc7bb415f82be05a60768fc082bf5d840768642824708fc125815e81fb015408c808502f6002c0678169048a03f47be8dd91e36393412d908f03ee3d440ee976481fb05a412280fd058a01540678239045257ec136812302de05ec06780e11ad508a602a800b019e05bc76c830f1dd105be0b79765045108e68a281188453033c481416f8016033c4bb40fd82d2091402a817b0016033c07e8ed91bf235ac78c802d220a1784bb084191e1103f60b4824500aa05ec00580cf01fa36046a38dd5220a00dc2f0816d8e965d8207ec00b0232598c16e8ec721ba03f41688169048a0154067816d1e423d3c6ff85cb220a17542f08f4d1e8607ac20c828082db00c412280550016033c02d81dd02da3de472480990372202440985990f7d05b60ee805b293a24020b4c1690541057e0bd80cf1bb23f140768e4c823305ec0678da702d2388408c80cf02d2388402a901f02f6002c7b08ef7098e0ada042c08502da05ec067815f1b4d05b6067824b02de3aba0afc08502ca08e40678eaf023308fc0768f92810b046411f824b0e4a033c0b28411010a0b74164408582ca046412580550e4a05ec00580cf010a36046ad8d471baa00d4bb0840b0e96559c998408582ca046411f824b00aa002c067815f03b21a2404281e11eae38341418fc082bf10440b681650232092c392800b019e09345b9820b00225024029808502be20b422b82db216608a458e8b4506463dba0afc05b08220b440af816d02ca046411f824b00aa1c9406781b91012203c409884904ae31fc4a68df51c9238ec16f82db216608a416185c70c920dbc6de8e370cbe1c4cbd3840b2732392a12bc09901da32c47e0408580aa002c0678f211e9e3a546ff80851e850936168823f0496002c067824d04ae016c02a80cf0596202440982e501da392472387310de50b9670694451f810b2e02d81b8859325344a480ed02f6033c6ad82c91b2d095e7ab80ed1c09093611f824b02f6033c4cf8f2a82331c94067816502d2096c150811903ef07dc87d41198e4a01540b482a1019e059412d800b05ee095c126817b02320b2c17282d105be0b84173831303ba32ac6fc8f19005a5d842058419082a3c2426c90d10e0a12ba173c05b037220243fe881305ce173ca2842e79bf2511478c42e587f20c12165c0cf1d2a033c34b42838c860a0a15bc5892ec9095e0bd80cf1ad6356c1658dd882f7095c0bd80cf02d2388212bc16904ae0ae2150c00b056d095e005820f04120ada0bdc00b01620154150825702f6083c15cc55f0619048e067812282f70a84067817b05721c6c0b290dd00320044046873d0a4e555a15cc00b0162015415082570abe0ae4107830c85730a8423b42b780aa095a150c0b12e82157c119800b019e3e4c7b0805504ae407c94090190da60a8434482b920110a8680f85bf0da619240ec81f31e6617bc20685f3075e102c88f94ec8473033c710423384120c32116c20911e902f62db87268017002c05e96630466157c067830702f70594a0b40bd819e0b940bd8119026a57bc13e958502ca002c0a8857d017a015411c873d25b6558c25b8f152e06036405693fb27e6110c1d6838d09922d9439d400b85ca05ec00580bd019e046411683010a6a156cb6a8891232e0a8409a95ef04fa56149108f9518bd0a86119855f054108b6119855f045a0a861838966845b033c119824d05ca05ec2be80bd00aa08b408c813502ca57bc12d93ef054209f417083fd0d7a5c0c9ea84ac82f7002c17280bd0abe0b9c2ad817b056e0c6c18b873112d21f7218dc969019e2c04be98f95077a41aa15bc2e7001625a405e82b7246a2bfa15bc2b70ebe0b9406787a102f60b9c0058969017a015411c855f024a0c5c3988a0b0a3a5ab44c9834512a50c5e02a8239045a033c18b417b85ce156c15b800b12d20b9405e80550472033c392817b0ebe1e849ab877b0bc223bc40191cb2daa14d4505955d140105ee05e800b05ce1c9439e84bf12d20c6c1a7817b16010d3e005849705cd0c6e28e919885cf0adc00582e5017a0464180831b0e4a25a408c8afb069e2bf419182e724290d3e39e84bf12d2) (q (ReplayFast.packedGroup 6 0xc6005825107f20c3412340018016000481e8031006a38a401b80ef1b62018c6618fee806f002c01a8e29000240f40728e72806b002c000903d006209047cd803501d639ca01ac00b0062012c01b8db1006a528201bc00b006209047cd80370003002c018806100023cec0f88fee8003002c01f8db100023e6c0738e73013a016423689950899027600580011f3600fc6d881b70d1600c40768e29011f08d41444061801600fc6d880011f36018479d9673101221240768e29006207dc005804b03661a24ae29045206617048274061801600fc6d880011f36039c739803101da38a4025806d01420164236819b1fde26540c8812f21f60baa02cc00b20a20d9c7f7403f801600c401a800b011e3cec01f806300023e6c02c8f670c96096401880450d16018408d83af07ae411426090330b861032047c00b0002016412c8d071a12064a01fc00b000201647b38031008a3e6c01f8e7301365a2c79d81f313c21b9c1d783d7208a40cc2e1946b114e4454a364059801600047cd8031046a38a4123805900c6330a02cc0e31ce500d61048fee800300c4115800b00623d9c00082031fdd0006005864b0062090471480990446205440b87c30fa601646d8800112de002c12d816d00b236c43258031048238a404c8223103220dc2c88707082612ac822844b0bd21a843c187b68003002c01f8001006a00e4a318eb520663cec1eb883280b3002c01882411c52016479d826901c239ca02cc00b007e00c41208dbf013238a201fc00b03b20164047825b007e39cc018822b1ece440440a87c3008a022c02b80671e7617c40e082d106063fba047c00b0062016401f8e73048209346d84059801607640188f9b00b2023c6d881ed208a08d4496408f8062016402581d90d1608d448d4059801600fc7398f9b01c638a201fc00b006200fc6d88059011e3e6c0bd8258811f002c018803f1b6201640ec808f1fde02742ec82a30c75027600580311b6209a479d805b022238a42d4826304da3d9c815864b0132088c40a87c303820b441698fd5104a2dca047c00b007e36c482281e501390166005805904823e6a02cc00b03b207b4a7a9044807f00c40ec8045294100c60058eff0062016401f808f1b62018c04f887104b9027e00581d91a0e342408d904503be06fa047c00b03ce077404f403f801600c402c808f04ba00fc6d880631f363bfc0ae816b13ea40cc2e881a5100a223409183af07c651ac822403f801605a401f8f3a82d3002c018808f04ea033201fc00b011e09747cd80591dfe59cc21e803e8223002c2f8809c818f11b44ca408f80163bfc0478db1006209a479d947910121ff402c8263007e062a047c00b1fde002c02c80311dfe5cfc1078eb50076023c361826904c63cec7b3839f2b561fec9659044811f002c77f80312e7e3ad401d805904ae0ebc1f190450b8a17a47e54059801600c477f868b207a01646d88063048e04440b4973f041e031c75a9045213a00ec2e285e9259620144468625075e0ecc0478047206505a6005803100b236c4123825d2f0607840058031207a01646d882471f36097436781691dfe41140209315075e20020b4c2152f0504460058eff02223e6c06681db02d1044600581d91dfe031c82281df0139031e005973f1d6a341c68482630316010420e90510e0645641b0904e813f3e6c04ec2691e7501660058eff013a01647f7409d801640f43459045213a17147f14059801601647cd855f22990166005803781e640f2018c00b1ce600c47cd803701ce36c201fc00b2706069482286a9206500de00580311f3600dc77f809d007e015c0338f3b03b6518c40487fd034a40cc21783d72dea08a201fc00b013a016401b804100623e6c77f8195208a0234005803e813b002c0188f9b013a39ca02cc00b00623e6c7398059013b03ac81e40598016016404e81fd1fdd0276005805903b200dc7398eff1e76017ca3188090ffa002c23681a5206610bc1eb8995095d016600580311f3639cc77f80591e76017c0ed946310121ff40d2903307ae024a02cc00b006e01040188f9b1dfe031c4f09045007f0ebc1eb85c503d251ac81988a9007e1ff48494031801600dc7398eff1a0e34240188db1045e3d9c88088150f86016481e809d0222027c0dfcf3b03270b547f74111801607640fc8238813f002ca3381df2b56411204ec00b0e0e414202cc00b006236c401b822f1ece39cc8808819106e4f4482280411a0e3424828805918e627941e883e505d23fba02cc00b0d16341c68482911fde02744ea81bf2e3623ca018c077001639cc01b8eff1b6200c402c819301d240f40b18eb5045e3d9c04d9101102a205c3ff910727064114354903306de17440d287c5010204441be4037801639cc71482450496002c12e809f0016062c12e8eff208a00dc0ef823e806f002c0c5825d04be002c77f90451c5200dc79d946710121ff4965425b8016094212bc20f012509461b49050849b0384714424b81c236c2123c00b1fdd09160058e731c52039481e423f84be3cea11cd4671e7508a6827800b06c207de0b18eb483c307f479d419580161c04828417b801607840b4416d801641420b4c2751e7505960058343110d057e00587372081048e00582a8823304942d140ff8b5235ca07ec4fd0621033e00593c68167002c240408583ce) (ReplayFast.packedGroup 6 0x1072326c55102e5192e058825c8a231b0436841a5834a00021aac50f296e14420d2c1a50d8a0d52321ce491d1603846ea400b80162552313c00b0f79189600588bc8b7b002c2de437180160dc2307c00b12a1183600589308beb002c4a545c9801617222f9c00b110517a600587ba842f002c10b42c780160b1a2e7c00b11a5172e005864e88a7002c22940bf801602fa2e3c00b0f11170600586668653002c19445b1801624322ccc00b14a1165e005888082ff002c0bf4115801604522c1c00b254916060059586899b002c266453380161d4a297c00b1265146600588a486a7002c1a942b380160aca277c00b09dd1396005885283f7002c0fd4049801601221e0c00b078113760058fc689b3002c49244c980163452263c00b121513060058fd884b3002c12c42f980160be2257c00b1fd112160058e908903002c84e447b80165be212ec00b04b911de00595c888bb002c48f445780165702213c00b26a9094e0058252883f002c759441d801616c220ac00b1bf5104e0058ecc87ef002c71343f380163ce21f2c00b1e7d0ef600590288763002c81c43ad801636aa1d5c00b1e690e7e0058e6e871f002c81a437d801640fa1b7c00b1f390da60058db286cf002c8234361801638aa1aac00b20a50d3e0058ff0868b002c79e418b8016062a1a1c00b1dd5033600580cc866f002c75b43318016330218dc00b19a90c5e0058cd68627002c681431180163402187c00b204d0c160058c6c85ef002c68842e7801631ba0b9c00b02e50b960058da885bf002c81d42db801636ba16ac00b1f310b4e00590488597002c7f642c9801636d2162c00b1fe50ade0058f02856b002c79242a980163b72150c00b1f2d0a0e0058f3684b7002c7124257801634fa128c00b1df509360058d708497002c7f5424780163822122c00b1b0908fe0058e708473002c6f2422980163da2111c00b1ec508060058f1e83ef002c7b241f180163d520f6c00b1af907960058d4c83c3002c7c141db8016384a0dfc00b1b3106f60058fe68373002c71641b78016410a0d2c00b209506560058ff48327002c6db4191801641520c7c00b1f3d05ee0058f9f2f5638b20b6c4032ba902568de809482d3332c190947a829f002c12984350199000e005800282370554b64411180162ab475840eb9ad21b2c6e140c7875614340388608812b16dc3d2406180165a8448640598ee25c3201dc5b50f6500160058ff11f063cb40028d988067002ca148f9903b63bf2018c00b00661e0c36180010d620a8c12e805902c600c40309783018e03ac01d8f011ac61914bb6403b80161b0c01d890102221fec7ac8f9c8077002c6d98d570c8a17c401d80950d310446005855f00b624043fd914328f221140dc9053208e0b44079870106163faa075c00b018e1b0c7a08f3d1d9a35c43228901037a1fec44585970d3207ec23a87011e6d031e005820080c3002c3c1828f0f263e7c7828f4103b6018201bc55f060900c600580310546252c12e80cd00b2154c2af80a504e609d405d803681670cec4bd409f8c8a17c4337889f0d31016600586b12bc60a8c06682270abe0974019803101820164385809f032215ecb848670813f002c25d90e311a5016600582a304ba02ec06680a512961ac43c186c30002016427e84bd1a22335468587a700521c04139805718e2219c659405980160a8c12e80c1019a089c2bd805902a21a4c0b5975480b300c400e40338166016400582a3019a09e413a80a512961ac42bd8227018e00cc385821b013e010425c806301ba04bc046842707c20f3c3c78544818f18cc34087cc813f002c15180cd04ea0294358870b043601040318cf90936023202cc03100b2027619b833f0321025636d88be80c3002c8298e751e82017c433405980160a8c4a586b100b223ec3d1405980161eac15180b3019a002c052894b0062057422980378d06064201ac00b24e900c63d4930d00161ea41518f9f00661ac401a818f1fea00c41858e75042a025201ac037031a00d42bf82cf133a1ea405c805922da297c986814f146d01662bf85670cda02e401fd16d0be900d600585670cda1ea40c680b9056a016456682ad08a600fc3268ad10d6200cc397803520a9016600587a9031a159c33682b5133a02e4151806115b6120c02c406180160e7423c87a91a26343c05c8059140200cc986860b0a662aca02cc00b0f52114c82185670cda02e401f864d268e40e4306807f0066261410a8db6807f002c02c40378016159c33687a9031a26740c780b90afe00dc2b082a31f3e00fc1678ac1157a0ad419884531586193402cc9330e8d00fe0c7899d031a159c33687a9017215fc30f8ac917da2f5ca9f860b006500de5ed8abf179a2da45214035a50e1c6422e403180161ea4af085670cda063c018803501260c2c6cc403580160a8c4a580330c66210413c80cd041608346cc403180160a8c4a587a90066159c33687830d8622bc4f38633108209fc13c80cd0416408c7ae978b1e5900060058001209a00c47cd803f1ce6038c7148035006e414437780591a0e01840ae816b1f461ed2030c00b00623e6c01f8e7301c60304714403f80160004826827d001600048268037006a41443778b590062030412c4037818e00d60058001209a00c47cd903d01d639cc0798db100c6091c661827d0199))) (q (ReplayFast.packedGroup 6 0x1c428a40058546001424e8015134100162ec80150546051c12c804b000a18dc4054005802a0a8c0a382590d661274025808d0366082c0fa86b30546005422586c3000a000200ac49d002a1bd4370886d2ef6036c2cb856703fe083492645978b2e159c0ffc55f093a005437a86e110da051c37c825302c6036c0ff818711d226742c984f9024a0bac87288610b9a0d022cbc673093a005437a86e111d21be40cd93bd0ace164c27a84f708c6153c2a8817312c61cf466496e50ede1c8c48a41ff8ace07fa204c20d042a218410a820d21ca115a0ffc49d002a1bd42c984f50d4a1b84bbd85d30df2051c14484090f1a07fc0fa825302c62184271c1a108ad005600a82a316cd005637e84e30b2e02e424e80152a3e00fc88f862689c7127400a951f007e1a5431343078e7a24f45aa42a78342042200ac49d0b32010427186e3011a166427186e30cf202e411e93bd133a476c1d085ed00c602842b1818d02c61f9cb9482a7024a0052153c55f0dc623fc1a082a6802b157c33c86730dda068438b8457002a0c1a271c4e30b33127405c86790b3223a42f68093055a2d9a2ccc679093a02e437e86e3022a16640228567011a476c2f6979500c6101c33b841c811b023498a83a908d1166637e8597828e094a271c24916cd13462fa843b022912a673080e51f6d125e2fa871907861c4431c870c8787157c3d940c9896e032488e43bb8d3a12aa1b6c22504b10cd61f5803e856309d41294297a6a200fa0bbc5990df6189a091c48f258103ee12c82530bbe19fa01fc2b1066a05dc1b68297031a048c0a8803f0a3a59ec7ed91992d5a48d460c87250cc62ecc355803101a6036433b8690807f0a5c0a8803f066a05dc34980fb14b50db619a8297031a048c0bb8315122659ec4c14297807e2b5c01f8177066a0ac414b899d06d90ac619a82b102ee00fc56a81510952308201fc03f056205dc0bad16d0a6900fe01f8123246a05dc190803f02465dcc52d403f817215fc0ba803f02ed0cd619a83c30776048a19ac4d106690f0e26883c3066b0cd40bb43c389a22b646118a5d02ee59ec07d970317690eee26884e285630ac41e1818d02450b6637385c6856305dc2cb82b1063e27fc56b82d907750ac624b82b10b2e0634558459782ee0a6c9708597056228d22cbc14902ed138e0c68ad8892f048c1e1c49702ed0ac61e184d109c60ac456c44e382ee0f0c2688335a2da2972158c55f07861b0c0c684e3066a12b415843c382ee0f0cb548621031a165a310c177078603ec4ff92350e623f6c0918ad10a4a1bac8c6883b232e535c3bc8acd0cc658021e1c3c30f02165c56b43c38786296a2cbc6ab018a05dc27181232dde1bdc43a918c8a5b4924b6a44e3824611f4b8186f689a305dc271852d15ae05342cb84d10245165e296817709c62b5c0179301184114b690e817689c705dc0c6859714b6048c0a88323249e27ec08585b1181511560178534878745b40bb43a781820fe417e436da46a048a0bbc55f02ee048c91a8bd682ef157c0bb8bcd031a2af452084e317ad05de2af818d157a2f5c5cf855f1482063455e812708aa0ffc1b684952612031435f964d029a05dc3f991e117ae0e9c291898d2c2a16d4b14962f078649521b6c55f017211541b687b10c410db6345855f17b2115424a80b917ae1ec4474836d17a111562af8bd70dee063455e8a4101722f540a684b30fe2465c39892210ef214b422a46918b62559a2cbd239024512a634980fa861b0fe412e41238abe048c5698bd306420c32091c55f17a6048c5d884df1839048e2af8bd30952307c0ba8c1d2e06048a254c55f17a6487460e41e38176078a186d61718390ac62af88e3036d0a5e56b80fb852e03ec00e429781f6048c14b8c1f06462c1c52b4297824648e4a4f8a5c8247157c0a880fb09be0a5c35583150ebe0cf4254853f0ee2048c26a923514ae0ac4b0d8791182a036406986770b2e023c1868823037d023e151875f03861a8c04795e489ab157c3dc80028953157c8b0922f1a610a5e5d8949f146903ee07d8297031a3f6c56840fb81f60a5e0c689fe81f7157c29185250dee0a5c38187b111d206342548ad915aa4ab434888f9241203ec26a4703831a00bc56c4297831a1bdc38191dd0e4a14942918563160a2ac4a1b8ad508fe0a5c14d918d130a236c5478769107220ec10884e9028a465c4e89627257e1de2381c18d0216137c3988ab10ebe14c4bcf883d063a46348a38ad48def1bdc6078703031a2b3a381c55f179e45b452946f7a46a304a20cc1510afa34c4a6086aa87631bd437b83b088270eb420c825683d300cc15a81e908250c2e2af81cd03aa0c2a379c7210e3212120bfc55f02fd1b9e05a86a08db719ec060825c8d970b7440381d68d7b061c14441b9831e03b40dc46b58022437423d46a1844a094a1d8c3b103260ed40db43038abe054495383028d2f0544341468d8b562572342c21904ee094a336c0b501a6089486046698ea252c2055c56b024a501c97585ab005202ac14546678372236c07681928ccb1b9412c423b8abe08ec243883e806b157c01a451f874e147a330c55f0cc22c445088b0d0cca28f414d96c5031a2a2a332c55f0cc22c445088567161a00bc58a866d0f520c2c587809323f5198691a8b128cbf157c3d980028c9f049400b800f27c2) (q (ReplayFast.packedGroup 6 0x65c453888d222a222c40f8cb10d320a7400483230b361d3c8d0405b80b60b541b785bf2c75016e07381090c92016a084c2510451016e02d810906ce08fc4338395064611341de41f1848a093416d81ed0b7e0d6201ec03f223e129c1d5838f089619140fd803d03da1a6c41b9710813f00cc37d80010dde1c1c23686c304b209740f8809f05060dbc46d825180b60942141c05b01da0d842c8825190ce088e3c183c2813f13bc361824505b60da42df85ef0c8a088c029809f0a5e0ebca358279114e223417291431116207c88d8699064e0a7204fc6450bde16fc361840b013e0944337422386d217bc2df82450826088c04f825191621f248a1881f2236467c14e4223848a0eb412b8cad06d107c612682b501da10520dac7a7078504262df840c80670a8c31385c1047a01340508033277a066c2f2870b036a447c998852707de5d3428483a502a6047408486b90e361a9a0dac23d277a0004361840b046a091c0da82d5056a0a8442881f0836b03cc14182df036a088a123c24d05b606d40f640338546170411e821b00661c2c13e80cc847b08f412882a101de091a128c0f301da096a11ec245229603c412b41b18dc21ee43898805258d06b612e85db106105de2dc846a828f1e9c17f87fe81271bec349406da8421a72024c05b0bde077c8c94041891211fc597403382ba058c0b580330dea1efc02085d30dea205a020c6f5049212dc18d8399035a4a541e040338066010485283308083010439b804102d60574124818d0b1e164403681770b8223b4a8f80490c4501b63f38093074a01240a395e9087644da020c2490dc601b402080b90fce08f4a48406d8dc61bec12481770762170421d893918f213d428483a1074a4294a2f82e70d79010609280410125012627d84b707320f9a020c04900821bec0ae97830fce5c7c00e83a500ca1a0c1f3843b18f20a9c414404980821b8c37d815d09e25e0c3f3971f01260074869801b00da1a0a019c15d0092010401984f109e6163cbc187e72e3e024c00e801b07c21a0c39b86e321a601b61e18793085500ce02480930d2a09244c5806d006605ac0ae82a9036209441d095e907ce10ec1824251818209244c5806d00660aa40d883af009205ac0ae82510fce0e940a395e9060b31e489b42518492262c03680330362057419782a106220b7c12882830856203434986cd0f220df20d8c5770af206c418942a98dc6012402082490442246a153c79507850126036822102d60574124817705520eec15380490c4e0fbc8cd843b18f2177428083a528be44d40c3956b0cfd0a9e37d8d33054d0aa60bb8249131601b418b831b05aa0aa415a830502d6057489a8177075e0a9c313843b1d0e1b0c40042a782d6057421a86fb0b224c94b32839880db05ac0ae824900da0c5c18d9135054e05dc1dd82e70a12489c1f7843b0bba1e121ddc177060b13dc2c78527003a0e6431384350df60eec34942e782ee05ac0ae9135033a0b9c006801700320e94ba683ed0a1a1bec2c885dd0b6e1a4a173c60702ee09240b5815d226a06740b195bd05ce063495383392e06028418284350df612aa182c62711da10ec02683990bba25040d0842685cf0074a8f859128be1702153c2490b2a0782036c76b033a05ac0b1815d02ee0a9c23680f30092189c18282e700d90a9e0bb816b02c6057434a819d0092189c189831100db028403680bb018224e41cc85dd226a00a428483a3054e109a34ac6fb0b221cda0bbc03f0d2a05dc31384351ba10d0e27c863d2e4507a62db83c283cf06fc1a181e703c100ce01981e907e50ec619a8177876205da364c6c90d8a0b521c7c369071e0edc1b343ab849a0eac1db83f28c4f0fac313803e87ef09041fb483f876e00fa419c4b72df920c612e959d04a5021e043803e905b090c221482b874200fa047c6b1011d209615c81e090471a4c00148198786065240bc0c1226d14a6294803e90275c1401f480f84fa09c4129480b833a003400b806d0d05202633d869c821b551408680e501e23982086c10d1d09051e29483e6800b051c0024015809a0972002c005002a0a8c066455f85461c2c13e82588467157c119403b8abe00ea04ac55f0129201e2af8970835b157c0d647d78abe1f5a2e7c55f0b9d20162af88469007157cbae41af8abe06ba2b8c55f0ae11ffe2af894482d3157c0b4461f8abe187a226c55f08991db62af876c8f4b157c3d247fd8abe2cc23fdc55f1e611f762af96588fa7157ca1147cf8abe5d4a3e2c55f2bad1efe2af94808f7b157c65347bb8abe43223dcc55f163d1ede2af89348f6b157c4cc47b38abe2f923d8c55f17b51eae2af8abe8f47157c5f147a18abe2e823cfc55f17bd1e362af8bec8f17157c5f347898abe2faa3c0c55f17dd1de62af8a448edf157c58d47698abe2b023acc55f17451d4e2af8be88ea3157c5fb474b8abe2e923a3c55f17e11cee2af8bf48e6f157c3dc472b8abe2c82393c55f15191c4e2af8b1c8e1b157c59147058abe2c92381c55f14851bf62af8a4c8def157c52446e18abe284a34ec55f0f611a4e2af87b68d23157c56446398abe2b12310c55f158d17b62af8aae8b8f157c56145998abe2b2a2cbc55f13f90d062af83408a2b157c5d5449d8abe2ffa0ffc55f17f507d62af8bf28367157c5fe408d8abe2e9a025c55f00ca) (ReplayFast.packedGroup 6 0x8e44c2449f90560f7c9cf449da86e034a24dc531112512662b387a909270da4409447d86c2204a232c75f0af61eb20a1c3ff0285112e023839283e316dc0f84449913a478430d443f8b6210f60a8801c886b20ac23484338d66034a217c67b01a510ae29d854d02e5109e0608096811f023c06944158546034a209c3df10560f9a206c2ad01a50e3e3af833b0d0e070c38d8960862b1a2412e430187460f9a0fac82b08d106e60978029074a4cda069c0d303ea208a09fc0dd254d034e0dc838f027e05442d881f50602103435583150a6a147406980d9233219dcba5438f83ea0c0423e8487027e103c61341b9871e14d40fa830125aa104c14981630216224c8f0813b0e6e06e21c7c38f03ea0c042968534882704fc0a885b1027e07d420784ab03ea1cdc0db440d871e14d451e81f52cf60c021cac03f29ca0f8a178c2f10e3e0b021c7c1f5071e0c020fac18d027d05d6201866c829b063439b41439056119209fc4d502860e5424e8535024e148c2bf8803029a1e242598b690fe21fcc1b091e1027e042c06084cd0c4a0e040fa414d82ea15fc4018143029a1274291849507fe1afc9848463018a54e441543f38a0259521f7c51308910c4e2a38586826f15dc419404b826e012a0b6c19f0b75009e2b6816c804b009401342b58a760c4a08dc04d056902de05b811a87db2e443d943af875e12b21f5c3af0a550e461d78390872f0ebc1cb4393875e0e4a1f4c3af0c8100fe1f7803e87cf0f9c01f43e387d200fa1c4c389007d0f86249803e87bf126c01f43d587aa00fa1ebc3d7007d0e061c0803e870b0e1401f43d987b200fa1e7c3cf007d0f2e1e5803e87930f2401f43c7878e00fa1eec637007d0f6e317803e87a718ac01f4387870e00fa1c1c383007d0e2e1c5803e87a318c401f43cd8c6a00fa1e0c3d1007d0ef61ef803e87770f3401f43b987ba00fa1dac3e3007d0ece1e9803e87630f8401f43ad87b600fa1d5c527007d0e961d2803e87470e8c01f43a18eb61ca21cfc06316e107c60ce81f0872b14d48b68143872a0c0429a8621028628f457f874d0ace1e1c9718ef5007e20f4bd48af2872b000c2bf8736828714d40ba801d15fe1cc44a38395007e1d7c1cf8af310ca2b842b085230c421dec9f388e511de23c427684e9028a45744218143069a557c073936315d50e7eb0d8afe872b05d43af883515e6007457f856b0a4a020c54a83af0e5a01fc0c986eb0b220fe411e417582ea241c29a8621118612720bac1751602487457f438fa46a1272172c2e51b950dd643187e503d613aa1b7c6c30e6d0da6252803e86c7198c3254361893e00fa1adce371b7639e21acc3591a8203946a7435981d203bc6f343459cee38bc0708db886630ba401b432b8b7a0002193c6d50d8e3e3a18dc54702e50c662bd875d0a190b8617095f4862f0d6c20e43138a92032421f42fb84ea0daa0cbc3eb007e0bec18981971b110c4e1d983b91b0d0bee1f582fb007d0c16baf834085f73ebc6c583b51f550b9e216968085cb41e41db906c85ab0b0c24242b5885e1c52157c7a50d250aa671c8d431c7a0fac41f429d8eca4962141c8e7007d096e24c803e82d7089c0b542578c5a18cc271821684a31d6c022801f057608b417d424d854619941454247a3c249ec989813a848b00143d48c4c847f0c743ff918b02d108e607881da84531e9434986d084470a8cb0842218752569a0b5c16b02c6094a0b5c253019a05ac3288653044215dc00396a70b91088612985b30b4e16bc06687e90dda194432985cb044254cc157801d0afa10cc00386931a55088606686530ca2094c05d86e70b660574226801d0afa04bc1b1874482d7094c06082530b9616cc02e82210b66094c06686510ca605ac25c9473000d05ae114859f04a6033411185af0b4e16cc45182d10ca2194c2e5816b003212f4003857d0af2517a0b5c15d02d6471c05d81e311c218540378239180a0cbca7385772cc908e60ae816b0162198c8a58375047215dc3498c80847305740b591c7000e599465a8d27073224dc2e88d1e8447033433980cd04a619443298d33000e16cc12980cd01761b9c2cf8223086a16bc2d388a305a2194432985cb097a12dc0f188d9125e0e640e79491048a08fc1238238847f073c144831d29220a6c11f8247a56e173494c869d08f509162a6853b195e325c6718cd90eaa174449b423f8dc21dbc39383190e0908e659d872b166a221454a4223844608a633980cc8447076406682530b9616cc69980bb044608a411c94910fcd08e60ec85a722b62262114c6510ca60d8c30a422380ba0886145828d039e0bb417542018d3a1b42042c0850d6d07ee18f832b0e4d00c6018800083e309cc44a41ed883a0db433b41e585725b446d341979f520edc7d740958d3e1a4cad780948213042412b80e503c9042607480ef047101e68a58079073d027e15184d480f303a4070825a80b7128401f40338f221a4a018c6c906de1b4c1b3400980661bec00480310ff900f621e8900801300cc2c880330dde027c004842f094200fc1c783ab0df61b0c01e805b046a07b202dc0010c8a01e41119474807b027c019842f094200fc1d586ef071e102c37d80010d86088412882468013027c01986fb00021bbc38386c32d9e00f41d781f100b60ad41a283f3040219140fd887f0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x14c06085e5127e066c20e8381078a034c090868905b60fcc102820d03e6094415a43f381a60fcc1038b7304b205e413e832687e70fe42dd43c587025b9406085e500a624fc344819b055a02e433d805b07ba096438883fb05b6206c32d81e9099e1c8a186c73d27c60c340ea829b0f9d0b6e0d3844508020462115c3df01a507de86385ff0b4501ee37880b901a6102c1498241048608acb0083c5031a01ec30c8b3d1436228454b407b8de20fdc16d800103ee01ecbb043c58c3a020416d43bf887a05ca1bec3bf09b60f121bdc55309ee00fc1fd85b510560fca1a7c22b04fa0ff2194c5b70d390bd6ab780d284970da406941678aee007206ac0d30e6e1b42019c71d2f7d008e12580dd0006092c011850909fe059c12a80d502c6063428584f900660ca438382f4865309949fa42f5831a0b2c1254033833e15f412e804f0d5e22ec46290e70dde00ca12ac0d5033e058c12580230266142406e823104aa0bd41b586e30df611a217ac0432a3a0f7c45d42558046092c06a80dd0462067c0c68163081e1a4c1b58225008604ba06ac18d04aa092c011812502c60354097804f06520b2e207869284ab008c09a88b70981092e12582a303fa058c0c684ab065e092c011813304aa060c03c424b82c6092c0fe80230a16142427f84f902a215f408a8253009e1abc165818304a609642ef948b226d0b2e12582590046060c0bd86fb0a31092e0118183031a058c0fe80230266092c0bd82a302f60cbc2558e451d0a038412a8dca84970634403824a84ab010c1fc808a8497067c0b1818d03fa02b4011850b0a1213fc27c824b00860894357424b85fa12ac37d825d009e19b435741fd8006008c285850909fe13e4125825503fa01440ba86ae83fb06340b1856d05964d740fe9304859705341258255031a058c011812f009e010c12e82fd03fb1bec39b414d8306008e18a80432bde018c0b1814d2e7e52841048253004604140fe8003031a0b2c20b83c2859710440a641f980160b7c366837c829b0b2c0fc814c859757bc18a806300865474a508003031a0f7439b41f9abde0c5402194a102c607cc0fc82b0829b058c18a95ef008652841bd8003029a12fc37d80632a3a0f5c37781372dca0bd40ec8001095e0b2c439834e897f0c54af780432942081400181630abe1b8c975828886ff11fc2488bba86f757bc18a80432942000c0c6880704310d4e23f849114d905360a6800286a30cbc255914a862b000c0b1818d2bde0c5411e87370e020d440ec82b906a50d4637d84ef00110c56001824b831a201a0edc1db01de092a186ce4d1bb203bc841430b9bf235ac0778f1085cb0b9419a42b58822433a10ad01f20321b1481141ef9c6e3c1c834944b20c507564b98e0c839b0a8c12a88aa826f054408e811f024a1d1207fc2ad03520972063c1a70cf600e202bc84b074d00e601c84cb070203fc08f811d096e069c09280d300ae1efc39b869d031a1d740ad8137091e1e443c990b3018e0fa49e981cd041608541bd841104a6452c21880a90c790736ba394cd182207ba063c48f018e07344be84112016546c30c87d6839b181c0e8813880af00e40698381091e06da01cc0ff023e15a425f81a7024a102c7699305239a19dc1d58057056a0734a4a86ad01a61cdc24790791e8e3914836861d0c26516c01c837e839b16a40e6830b03aa22e42f942b58ad203fc8e683ab1da612fc0d3840b0bfa17dc33d80d30e6e0fa415a81d92502123ca6a8f10856b0ad40698737091e4f8a15ac6f90fba034c1f4848f048608c4109835081ff03fc0d3c1a70182110a0d3c1a7061907be2cd8e16834f069c2fb83150b4e034c103820b064d069e1868315034e0ad42d380d30b3a15b406087e1088a16c420185bd03de17fc30085b309960e5c1d685c10b7209622e0c203036e4b7c80c45b3824a5e8c2d7c6af003907be1868315056a03042b687e1088a150c2de84030b62169c09283fb03de5254bd185b30b5d16f62b680c1088a100c2a187e10b620c540d382b50b4e167409287370d3a15c43ae85bd07f607bc2d745bd8b4e1aec34e45bb84b20fec2dcc27d02f116ce06985ff0ec21cdc208901f122e404a2b8c5290a4a0e5a186c31501820c3218ac5a70182110c344818b062a1f842d48125234616c42a4854308060144130826304ca097c341955325b616cca4a85af0ec21d7434e85708b6701441f483d927a60e04b9845af80a2167430480c7074619dc1cb45a78546169a251c443002e007c20191310945169e2d3862d01820c5618a84428b4f1ab41fd43279c360c9c8078f888b3f3a0473e86c51cfd166e6cf80e11ccd107e22b824103c10b4e20f82d285971044165458799b633843638ce2828720ac12d814304e259322a6c0370ffe0d047fb45478a5220ac1ca4539800a034a29ac369066914c6131818a8a5f22cc350452b897a15242a688fd0051149e13d80cc8a2714a42b3818d093200bc2c98aef059e09121acc0b90f6200bc24c8c2a868b0d641a2450190561aba27bc3a3007d0b9624782e489e71abc23944ef84ea0962275c3fd0e12034a271c4f90a120f9a266c03f066a086c1d59330891b120c246879e8973033421d8252895b0e94425803e894f0f74069409190960242252c5a10b3a1b2a1fdc3fb0e16034a18dc5390635128629e864c8473) (q (ReplayFast.packedGroup 6 0x1bc442080c8819f013421340c38002030c073818b015e0a8c1fc80d3019e0fa412f826104ca1bc40c682b9037e00b4374859100fe57843d740e7809a03041c940cf8186000406783930722004402885a105a9033e05783f90de20a8c00080c1031a062c12f826104c61644064c2b907d20d6c0168168818702bc00080c30192108c1c680cf07f20fa2067c0c10316063406981250a4a442c2b385770b22056c1fc826104ca1bc415c873502e2162411f86e881930004292910b00a2025c2d0811d0b220b0c06740c38a4a442c028800101720ab404b85a10572160a057c0010a660974026809707261784055c52502c6442a043c3f522d60d8c20d400b83f2002c36b86cf06cd019627b81a080a74264025c6d101a5000634480530bca032449f80392662025c02593bd048200041ee80650e2213ac1ef81670155019634485e500a600e404b800107ba012c05a8241277a4cc41d5893f0192021c0578065078e066c00e812f2bde0a9c357406587ba02d412093bd0756066c1fd801d00ca04bcaf78659054e1402057c57706d2001405583fa810f1a242f280530072025c00083dd009602d41208087031a0da400280c301bd021e34485e500a600e404b8001009602d499883ab127e03240cd8087078e00740b186af10fa5492043c3dd04824ef41fd846100cb0f741fd816702c6001ca928791092d00060438737010e0194069804b04824ef401c83fd06562d6403280d300964ef401c80af00021b4c36a90791d12511c0738dd2815f012c120818e810f0194069804b016a09049de8039266217940298097075624fc344819b015e511c04383cb056a164c232869c815f15dc032804b04824ef401c93310bca014c04b83ab127e03240cd80af07f60dec01f882b08dd02be06485e500a624fc01c9331012e012c9de824101a6019412d85910aee0ff4055c16308de4d5ca92406581a6012c05a8241277a17940298039012e24fc06483d516e613542f5869d02ba54b4193404b8bca014c01c80970d12012c121806501560f741ea873701a6510c09b8d2d19ce1b3c69a40ab80ca012c1218039289e066c02985e5127e4cc434480c90156015c0f0944305160a340e281c30b56191c89b40ab80ca012c1218039289e066c02985e5127e4cc402b80970d12059c0f685ab083a00a40e680af0a9e02aca2381b881570eac0bc81f301561b8c08641cd839a00720f6c1c5018609340f0c8ab003906e637d801d078a0daa09bc5e500a6025c998893f0d1203241ee958d226e056cab340658096014c2f2893f00724cc4064806500721794029809700960da4121823d045a08e40f040c3874a021c0e284cc80cb15dcabb913702b62482025c68907f2012a02bc019023a1072025c05700724cc42f28053012e0eac49f868903360964032801700320e940dc80d3026e07b40bc80c30b220ff413b804b00e907b62bb80d300724cc42f28053012e0eac064819b229e089c19485eb069d04de00b8019026d06e61ee803f06d204de1df801d078a06e2032c25900724cc42f28053127e066c18b405780724cc42f28053012e24fc344819b040a021c0f640398d12014c2f28251007216c40a88057010e01a4032801d072e435c43e91dc80af030402b8137048610b40bc4137807216c40a8801d00ae1a2406085b10aa2468c2c882da80af00e42d8815101820c6c0fe82510bca014c49f80c9033600742b8914f00ae0e5c43e910a80af0d8423e87e10cea0ca201cc15b04a24a641c084cb03fa005c2f28053127e03240cd816706da06340978137030e00e421183af0aaa0ea4b4181f70a1900e60fe80d304a24a641c0848f09961794029893f0d1203240cd803907fe100421481a700ae034c0f485b720fe0fc46af87d1210100e6060819b2346090c0bc884b00720fca1b6c1fd04a24a640b3815b099603042f28053127e03240cd801d06da164c06383f7074e468c1f98243229e05e21d3c1fd04a2179434480c903361004194914f074d0fde2c9819b1a8a0fcc200832887e703048d183f70aa90db600e816702b6094494c84cb03fa034c2f28053127e1a24064819b085a108c2c8855506da08141068d4507fa07de38e81f686db03041fc819b04b219741b5914f062b1c742db97be83fb094418a929903fa0e0218ac0b9087d07f62f28053072e19ec0608689055a096405c8251003207f422f83c5003907f633d80c10d120ab412884cb04b202e400b85e500a624fc064819b02b60c54106806900ca059c00e850d03fa00cc200842303d21c42019c50d0aaa1e6c01943158172014c0cd8179003a0dac0978315067e1ff2128c0530182179449f819b083a09441cb867706da547406084a3048608f21e2c18307e50db60cd80530182179449f841d04a20e5c33b842d0d120fe41b6430d867e1a4a128c0c100a6179449f819b083a1a241c09731078a09441b083d7003a1cdc1f982db87f20daa128c16700a603042f2893f033610741c097310b560f1412882430cea0b6cb72864f01920c3421b43f78e3a1fa2186c0530bca066c186817887e7061c18a430d870224fc39e830d0ae2063423e83f301be1a741e491b32c990c36069873706190fce06984f7007e16d4415869d0a210b6e06986890bca03240cd820d075a0f2c0b384370a1a1c740fb85b70401059e2be816684a3) (ReplayFast.packedGroup 6 0x2bc0e881c703f61982057c31d033a00ec03a800102d602b40b481c30ffd02b62db860280eb17742eb83fa8077001c2c8803a80bb09bc293403b815e001c1ea83c707ae0ecc000807500760dd40ec85770662162201dc075015a02bc003836901a6096c1b0857707aa0f1c1eb83b30002159c0c6803b02d609742fa83fd019a19c40ae827b04ee1e6410d854500ba19840fd80371b1900ee0578007015a0da406983d5034a02b41fc80af000e0da41ea803b01a60ae410a403b87f20a4c0578007031a02b412d846d00021a2c1378265031602c401d892b22de257a01dc0af078e0ecc00385770ace0d8412d8075000202b40c5846f06d205743cc854500ba198401d8771006e0afc26e403b8f3215141f885a90076041c2604075831e02bc00384bd09fe02b41b480d307aa0f1c1eb8001031a046c12e85f507fa03340f1827d04ee01d208dc4b709fa13fc05680af000e0da406983d5078e0f5c1d983f9037206d402680b502361694399826d04e2253c53281688373152c27e94ef04ce09ac0b4894e831f02b4057800706d2034c1ea83d700020a640c781b9034b09ac0d241b9815e00041eb83d506e906d605680af07ae0004215818b00a2067c1128284815b001c05783610bba0da4ace8001000e02b42c8825307f2065615c8194815b02bc00383610ace0da42bb83b3015904de8868172821b0b8420840ad87320574b32403b85821302016ce551ad603846fc40118ad605441e28172800f02bc1e383b3000207841138225007606d42998007005a177485282e72a6e04dc0068011063602b40c1850d021a1c5c39c410d890a1c7c16140ad81be0f7c33f402d836a02bc1eb83d503c2001c13a827d005a13ac0048736800f00040da81e1044a089c0cf80af07aa0f1c1eb83b3000e5794ac9821b04ee09cc056810d0bc20e2c01486970372299408393e5090906e60f0819f044a02bc1eb8001036a0f540039593044e086c056810d071600a425e85dd04ee13ac12e857b0a661e3c39b83df0ce104360cf81f0815b06d400380ad015e0f5c026810d08a502b60f08001036a02bc1eb83d5000e086c13b803b05ce00c61e184ea800f00040da853300760784112819f005a02bc1eb81b905ce1c5412e8031095602b40e6827704f61bbc35887330d2e05a4ad48d1d000d07360f08001036a14cc01884ab007602bc01681b905ce0f541eb84eb0472000405781b5007614cc0dc82e704ba1c542f0828f02c612142528860806300040da803b015e14cc0dc82e707aa0f7c0698031015e15e401d8001036a14cc0f081b90e2a0b9c12e8225033e0f5c13b845b0d7e1cccad4800683730f5c026838b04ba0dac37d8830836b00ec0f080af078e0a8c1318265036a0e2c1c281eb03ed06d60f0826302670984111403b83c208940cf802d015e0f541eb8001070e0e241c081fd007612ac0998261039904ce0578381007612ac00083b307ae0f5401681e1044a0e1c1c481fd033e0f1c0da856b037207b402b817311a2433409941ed815e0f5c1ea8001036a086c1c0803b0956034c1d9802d03c208941c3838903fa067c1e390a503da09e406e80db091605a40fd84650cc107b605783d500020ecc1eb802d03c208941c38389070207f485284eb033e00ec0da84b7078e0a3c00e87bb0d5d06d60578381007612ac00083d707aa00b40f08225070e0e240fe819f04ea09cc462801c807702bc1c08389070e078401683d5078e0f5c00082a30d86089c11281fd033e15ac01d825d00ae1bec01481ed0c220dacac980d904f205a40f7403b8076429411382a309d6067c004827303d206d201dc2a3214a13ac01d8223047309cc004403b8546089c0cf8275043600ec2d186090ec21d74acb85ce844708940cf8697003900ee2d4803a83fb067c132827704f609f422d821b0d2e07f437286ef0d621a9c12e816902ba058c68e86f31e2907f625586bf104507e6066839904a504ce8e9867700ea04cc00e41eb8aa214f49ee811b02e5078600081e1013e05ac06685dd0f0a000a0e6c01d054607ac462402d803a000405783d507ae00b444c83750e0e07ac0e6826503c20b2c25541eb84c603740f084aa839b02bc1ea83d7000200b444c83750e0e0c3405783d507ae0004016889906ea1c1c1e382910fd6067c11282cb09560e14014812f00e900b601680af078e06740e682a304d209ac12f8267003a1fac0f581510956202c23581e30a7a05ca0fbc46b0955073605783d507ae00040e68001015e0f5c1d983c707aa318c02a82e9061107b617d837083d700040f0c0c1085a062a0e6cc61031f337464b81eb18d100b60ec80af07aa0f5c000818f005a00740118339006d063e0ec80af07aa0f5c000818f00aa00741e28302831f099c0b84137896e4f74215410d81260daa057c0af026e0b34086818f0d52033c33c8223003a103c3fe41b98aa2054c497418f831e02bc09b82cd021a000412e85dd0df6025c023836b01ba00720c7c2a3021905c6011801c826f043400082a30a6504360578001075e2134060842d0a66062c130826304ca4ccc28495ef0039039e63f8c7501c2321a057c0af0bba10b42c88001012e0e4429280510d6a442a064c07f2cc227dc93c86e08187391c74480e11ba502be00080af018617840c680cf0316067c2c882a307f2097c130826304ca))) (q (ReplayFast.packedGroup 6 0x4dbc112949b0199021625b81d922ae15ec1e184c880df1bfc38f8717006e04a202cc1d907920f64000816b18ca250ca4b85f5019a089402c81e90a19016631e81d9006e02140df404b802600ec03a8053012e50cc0254053800a076400080530db60fa2029c001000a076401d807500a61b6c31d40538772012e0008015000a17f41e987371285004e00a800503b200ec03a800100260134023818f04ba06d44a186f501290056000803b000a076409280530aee01d402c85fd0bf617e400a84b90172159428f822501a60fa41ec838508fa202412e82990b0e42c4357804b01b1005602c8005007601d4000806f015e0f4c37a8015012d02be000800500b250cc2fe80af01a50366147828b044a18f41a040af83b20a6415c86b680df50cc2a0406587a6034a02cc00503b2000477382b903cd014e00281d9007601d402985ad002604542fa95b70c7e0414a4b849280a700140ec803b00ea00040b5805300de01942fe85a30c761ea402c406f87d202e404b4065807601d400281d9000205ac029857107720f24032806f10ee1ea406980af01b1041621c85630e29036606684b92dbd02be19d8137006e0c9a037c53f0f26164a032c03b00ea15c4000816b0b6e0a2414787cd14ca08942a7806b025e118c06f4053800205ac2db804d008e09740da874127d60fa41c2404b809a15c427940118e1e012a002c0af00a60a2401d806507f64294959800102d601d407e8225051e01bc002856b073e08f2002c0af00a60a2401d806507f6429403a92b3051e0894000816b0022036423b87cd020a1c5400688310e1e0f0c00280de820b00ec08d83fa81b300ec03283fb2a6e19ec00580d280df429401d80010432086c023806308be24fc2d5806900ae0414208953712c2059c214876107e501960328163000205ac01d807500a64acc03280af05124294067806f07b60f7405680d30d3a25d2037c065018200ec03a910d000255cc06783d92aae1c6c15c845680d324fc20e406580ca00ec1dc823c80cb000412e8011015e014c1448225051e00ec03a8065072201a433d85fb1abd019601d8075015e014c1478289044a0044032800104ba4acc0b5856b00de0c6c23b910b02e6154406c80df08c6142428385fb0342051c08840d9896e01ac8a793d30b6e1bfc3b1406f896e00ec0288677012e01ac037801d02ce19ec286832911d1019627a83d900ca01a61c883970e864d82032c52500390046057805305120a3c959803b00ea00040b5857d029a03640a8818d0b62060c032806928660f640678011072101a62d8803b00ea0feca4a80ad0cfe0f0c38740658b6200ec03a80650e2a0134023823c80cb12dc2b5910b02e642940f182eb020e0fea029c0af007601d4000816b00ca15f419f86e700a612dc2b58069038e06d40678187051607d40ae97bf0ce1071e25b8075008e50cc04b83fb07560f2c33f870f031a04940f486ae80d315ac25b815100021b9c2be803b0972030426885b1030a061c12e82fd0cee132c214806900650196057806500a7000401d807502d6014c0da804d01821c52029c00103f2067c01d8075008e50fc49f83970e2a0fec07e83ad0796030433d80530aee164c19483130a1a5cc40b9405387f6011c03a805306521a4c189857b0f2610da032c0af007601d4000816b0dce15ac03281c70182033ca1983ab07f64a14852828b2922037c002801c838f000401d825304f214620d2c3291a8901960da80c1007601d405781a5019e058c88683ab096e00040b582b9003a059c47481c7019a19fc37a806508ad071e060827903ea19c43c99596836b00ec000825d026e094a0d2c56b007601d4000816b0436069406682530972033c1d583dd250906962b58001096e00ec03a816b033e09e417e80c1019e07d41ed85a302bb058c0ae8167221a1c64baa4137a14a0d5a083c10727a60682057c03b00ea00040b5818f015e09cc06684b9012e0694a4883b90cfe1c3c000816b04e612e401d818f012e0f2c0fc83ab096e094c0ce86e7127e16ac33b81e3026e165422b81a1020e181418c88dd07850696000803b031e02bc13981f900ea12e404b83ab04a605ac0d286e702c644340da81b98bfa13da0dac4b7033a168c0da8717039e191cb8341b5833a19dc0f181d702620bb434641a584fe00ec000818f00ea09cc25c809703ea07e425b819d02d6070c0e381c50b461b9c49f85ab0cee0b6409b87190c8e15520c7c04d008e0406129827505f902be057819d007601d4000893f031e094c13a8101083a019c17e41018002094c13a825d007601d449f86e7033a06940e381c50cee00a42d5852b072e54dc0808429068a059c1e583ad07e614320d2c00104a609d401d8c990689063e0b1803b00ea030400080af02d644340c781c70349063e060803b00ea443438a80cf075602bc000816b031e06960d08110831f17f464c84f68237202402940af833a00ec03a800102d60c74057811b038e168c0ce803b00021b9c0a880230b62063c026910d0d061c6c14f418f84ba094c0b982750ad6331c17e411b815e15f418e819d007601d4000816b0dce0544011880b0b62046c0c785a303ae12ecb8192a70ce20ac20c7c31d0c0a07443d38661063e0cb4382411b82a216c42be819d0a7e152c23b8137009a033caba8719025e0eac30385a2815f) (q (ReplayFast.packedGroup 6 0x37f202cc5d7077250cc0d38536807b00540298291000a08bc11882250082003415180d307f200ec01e805920ae0d1437883b880b3067c18f81690cc202ccaf187712aa611da01ec015000a0a8c06983f9052600ec000876f0e4e1b840658d651cae394c7408e7f007a51e2029c041002a001415180d307f20a4c01d8001063a0984029805f0ede1c9c02c86e080bf00141308041002a0fe401d800100bd014e0028261008200541fc803b0002014c02fc06f1e1e394c7678ed70be2017c88088150f8607041688071806e3bba037c0410aee0054006800505460fe401d806f0bae0fa41e485710772452c0ee807080df000401d800507f2005402082610aee0a8c0698dc300de18740ef8529079601c665a8f2f0f8e00da037c0150076010400283f920ee3d1473e900b1ee617c402f9101102a1f0c0e082d1006d014e00283f904c20c7402080150546034c149803b0002014c03789f71632032c3ec80f71cae394c7408e5926b203e2037c00507f2098418e8041002a0a8c06982930076000402c806f1072209c9bb8a9906762a5c850866080df0c741a540599632032c3ec80f71cae394c7408e5926b20aaa020c015000a0a8c06983f9052600ec24781f500820a4418e818d0093034c247847f091201243d8877907023f6c3c5404988fe0124029ca912d8a2852024c04914061fbc5384049869620e441e90ed089247145764041831a001411782610462089c0cf82a301a6123c01d81f508fe12241fc80410ed21dbc3d8877907060e043f0881b00fa049c3c585b10f9a145c0858781027a0d743f140418076001415180d3091e07d423f83f900822a448b68a148083001411782610462089c0cf803b0546034c24781f508fe1224149804115b6280c1c187e1103601f42d887cd02162bbc19187568083123c1908345077224ec0729546802b0104002826900760a8c0698015091e07d412f8267033a00341fc8049039e014c02c832f0b5602dc341801c80b3034c31d848f0a52073c64c847f0912067401d803f0a12056402c80b700aa1ec202cc1cf033a00a464c8529007600fc28481590aee16ac02c876f0f621de41c0807d2e021e2a02cc03b0002015406085b103160d1408187e906460c843b88aee80ab131452f4053800a00ec15180d30bba175c24040499932034c247803b00e6012402985290bae00fa029c03b0092034c24785710c7600fa024c0d3092211fc197875306fe030418f83448083001401d82a301a600542478267001a0fe430281d1193206e429482af006900560028015299e001400a82490546034c1fc803b0902175c2fe85370076001415180d304ce0054124848104d200341fc863b033a074c30281d1037213e42b881590f4a153200ac00504d200341fc803b193201e2006c0050546034c1fc803b009a011c006826900f2123c244847f070a0e240fa814b002a2cba006c00d0057027c002400d8056011c00282a301a60fe4149803b008200341c2848f0d1d003601d800505260fe4151802b0082014402680d309420034247848907920e240a5846300290036026818d0ace01442508477085615dc2eb8047001a452c04083d90792164c231869d2b5e578ca0d866880830144023804d001e003406980550942063402483c9070a118c020402b80a2011c02680050546034c1fc829300760004029802b070a1834247815122960154064402b80a2013400283f9000200ec15180d300a6011c14980590055010602080df00f101660c6856701a60154024869d1025015623b95e3006e076c0df4049891e03248a5402b800a00ec15180d3008e0124247914b100e00aa024c00507f2000401d82a301a6014c0238055105601041a887370057011c026802b00760004024405580a2013400283f9000200ec15180d300a61284023802b08c601041a8873700930c2c7a3804920f1014e0288047009a370c2478489070a0e240a58015105612842314015892211fc24487b1184a063456d8ab714bd001601d8001000a004c00a8047031e226200ac013000a0764000816b002a014c0e88059006e015202cc013000a076400a800102d6014c0e9808a80a716b40ec803b00ea000465b88991222525407e80530c1202441d140538ec200da00ac013000a07640008015122200dc0008013000a005444c803b00ea05ac08c84bb00a6094c02c828f00c60e8202cc001002600144888899196e00ec1fd80750676046c025c715012e012a029c001002600144888899196e00ec1fd807508760e6485280970512012e1d583cb0f8d005601d801307f600140ec8075000205ac0ce85a3002a141c3ad966721ee24e417e4015800200ec0028013002a012c069807502d606742d184bb03b203542b8970700a602b4100405384e60bcc17184b90a1a015404b83ca8097034c0ec85770a06327411482e3006d005601d8075000205ac0ce85a300260fec00281d90e1e19ec38a80970756012c3de80148097141c3ad90f7007d005601d801307f619ec00a80750e2a025c1d5800102d606742d184bb000a14341e582b2802b00ec03a8715012e0eac000816b033a168c25d8013000a076428285090a1601c4b83803f05e61f9c098825308be243a009c00503b200ec03a800102d60054009805328661c5404b84b7009601640ce85a300de0214282896b0686) (ReplayFast.packedGroup 6 0xfe408a84d9092a063400780710ada111c22e803302b6054c2a98237017200d402485a907f201c42bb915308f501260168361092a063400f800f0de20fe403885771096136405c86c12ea2143409c8049257100d637883f901a600d42d4875b1abe1b042089582806b0fe43f485f90ec21044a43403386c215dc2d880890b1a010c18a8014801f018ca8e800f01bd007e0168033003e02e41b083e90069012617787c70112056c22b403586c200ec0f240338b2200b2018c0df00da11ca00fc02d0b22007c01680b9031a12541b083f904ba053c1b5867d015209e413a80df256e564c00c806b08223d7c6af401f805a00ec2368591003e01841218666803f00b405c8361003e00c41fc807b06c100c610383e8803f013c016858d06c202e42bb803b003e06042a480310bb2357c9e992db24b65cc2018c01f04b200b42c880b901a619541fe401f805a063424a80310032007c06f802d0b220daa018c02d0aee056c06880890cfa013c01d81c9024100b621f802d006600c402d801d02ce008c0c2844d006a0ec41e7804900be31fc643819900dd017e018805b006600b421f801d02ce056c0118185089a15b401a83b1079e0ed402480d307c2143402f82590cfa022411687992b05017e0188033005a10fc027801d02ce008c0c2844d006a0ec401d82052cde022c92d929880931a4c3ca80d10a1900d601d805b01a6102c01a836b01ce090c3218049018609bc02f404987760ef410385d90092143202fc6c50b7e3dec83887c11c9500d602d830c805b00cc01a843f0062062c00e8023089a017c034802c80bf016c01d840b076a1cdc7848df91db23c5c04c85c3109d00ce21f803100b615b400e816702b6008c0c2844d04c20cfc13d80330d260dac1da84ea806b00740d1843f00be00d40c5405f887e008c226818502a215f4018856d00be00ce2128231006601a619f809280bf10fc01181a304c20972019c36b07620f3c0388032806b068c0a783f900460cfc19c8093006900c62b6803b00620ebc1ff84470cfa017c378801d02a216c40118043030e547400d83a900d2024c1fc817a80e331fc643806f81c63392034c3ff0f3a05dc25d87d480bf15b401d8031075e0ffc223801d02a216c4011818700be024c3c987972d49017e00e81510b62008c0c3831d021615b401d8031075e0ffc223866301a611b416b836b048608c4016805f0c161b7cb3f88cd119e457442c884300de55b4854806880df008c18e807f00d30d2c37b405f8816030c02f86130c3a0a0471d83b71a8d00c600e803b0cf60184151825d009e09642b6935d0ece008c0b68187067e00c41e1836a806319ec12e86f1041a00c202fcf7102de360202cc67b004d015e000882c80a714ec2a48440804f009c22140498bf218ea013c00104b9008600d8047034a0e5a00bc56d018219d4199401590965472006c03b0002001414983f90546003400a801704da098c0158577007a014c29483830286063406094a1031619d402b84f7007e142428384fb074a037c0108027015a1fa439082ff0ffe01241874057800a0fe4151800d002e09b4131802b007a014c1e480010182062c33a83830aca11f41c085292b6e202419487cd14ca5cc423b40538002014c1cb85dd0182062a029c0d3091e00042b28577018a00ec1bb84b7071a23a429280cf031619d4029818d0de2452c03f890913ee1b841948057229e23440148069142a009c06384590b6a2872029c48f14d61f6c040861d10aa0df201ec02b000a005c131800d000200f404b83930bba1784055818a807b00ac2bb8005002e098c00682a307f200ec0008529007a159c0c694a100a600fc1ca84b700be037c05080590315017e2eb806b216218ea02cc1552cc9014e27d83a501be02840aa818b226a4a14b40403d800a005c01d882b08c600ac29484050a92036c06b800d07f2022c01f8547007a12840928676807b175c01580170aee001400682a307f20a4c0b191dd2b6e234415c8107083d005e01e801d00a600f400680050546034c1fc829300765e0400b848f08fe12440fa87532bde0d4c18e833f09ce311a00bc00507f20034029808b000a0fe401d82a3007a003400b801b0d2e0cfc18186932025014e01e8015000a0a8c1fc804100a60164148801d067e15f42eb803b030a18ec3498d2b2161016601e800d02660012029c0530082175c01e800d000a0a8c069803b0002123c244847f092207d4612893f018211140c584a1003a09840114053808200f400a80050546034c1fc803b00020924029848f08fe12440fa8b3900b2017c0778ddb03ba377202fcd5306ca352a02cc0e501d206fc1b28d4680a7005400282310522092402083f9007600048a58957116a017c02c808103ba0f641e48ca319423bbc3e38070808300f400a800505460fe401d80010082092411880532296370c4ab88b500be01666df809b013237a2029c0d3091e11fc24881f50bd22ce2020c03d002a001415180d307f200ec00080eb0082014c23f810e80a7001400a803b0546034c01e914b0b3e185c07087f7045e0a4404e86928083003401d8040807b003401d803d008311a423381f52d6613d41d484070726025c2d285e1120900f60c68041002a001415180d307f200ec0008053052208c4117803d090201648a5805f03ba256202fce5701c2)))) (q (q (ReplayFast.packedGroup 6 0x63401490db0b2e148403f8691004200c429288df10b659a41bb94b724b6042c3928141004e17b424e859880630634125802921b61f2c0188599082a165c03f8521267e1a2c97f80c508da159c34880210a4a534404185ed0e4e4ae418e92d9048e23e2018c18d0b2e01fc24e869129a217b2014c005031a15fc43787f9005212cc30f402990d6478442a8869232e092c1ce846d0ace06342cb807f0dba171c2b08ea50ef5009e9c58690804b5cdc2d14021800a1eac2e3855d06f20fbc3b684c2803f00141ce817d064a04b4a878a66803700140268393012e17848ee4017843e0864033951c802700146e3400b801618e2008c769059e1e32005c0050f3e5dac0ff400580b20304002801f0016000402b8011091e004c0d5819701da0aa2009c01100160304014801f0002189402784430cfa014c00b80628023002c06080110052007c0008625009e110c33e8c2f0aca014c1279237260a035c02b819b002e15dc02c8005050614a419a84e3019e006c018805d045a07cc0128305050d002e00f8029002e15dc02c80c10066067c01c800b001a011c4078265004e19f42b897a3019e0c4c2d880210796010c009852b182d010e0058021070200a401c8047003e0304019800d04ca009c33e8571033e005c02c97a3019e0c4c94c85b0804300a400f800b0072011c0608033001a0994013867d0ae25e8c00b805900425472005c039003e00a400b80c10886014c312867d0086002c031d51d0032018c292812080c700a42bb8059003e006cbd1400b8016007c0608029007218940218033088608c433e8053185e08940cf80170aee016400282830a520c0400d805d0fd219dc18386848017001400f8059006603042218231001500e601980590182001400f8039001a110c19a8231091e018c0cb810112320a6c10d86e08073030400f880f04ca0bf2019c0590182001400f818b04a619f401c848f00660cd406c80da806700a402c848f0a520fe4019801f002e15dc060805d008e0e04045801b253210aa02ec033003e00a400b857700b2030403c40398182094c1fc8033031619f400f8029002e15dc02c80390de214a402e807980a6037c312405d80521bc42948033003e005c2bb8059008e022c188801a807303041298005003e00e419a80d900f100e600f914b0182094c1fc805900c6020402c8005003e286c30c82de806700a42b28059000a007c23e848f0de2018c8a580810246286a014c01d002300a400680010022063407180e1085e0172014c0110182007c221842f031a00cc19f82550c4900460608011003e015c069803880230304069818d02ea0544071843f254e00a4021801102da09bc12940118182001400f801107f200dc51940298182001400f836b082a09bc01582e4804b0094a74802881c705c421f40e18f2e00ca06cc271001902f603e81be802714bc014400580b2007c00280030026030400b80d904265c5405e83b900a6110c31285d301bf010c00d808a817b084c05e40d98182000c0028059003e038c06c80db821201e206cc01f002e030400980db0ada09c4069802d001a174c982805301b230bc91b803081a7054406a85b080c7007cb02400580b200140698063003e15b42c984f508fa123c0c680c1004e174c05f85f70e86003c9f1406381a6001402c801f0182045407080e527c6018c06f84e481cb0a6c14c849101e603c436787b91a8e392c106880e81c3007c7db848f03aa0ee431280df81aa0072069c005003e030401cd5450952007c53d40138aee15ec019400581a6174c2b68059003e030400b8115019e00141298039049e4c140298c2f0882189491b854301c603840bc80d508e50016002801f0ada030406f8441002609f417e4005803e15b406080df08820ddc069866300b2182c03b83b9091e0df442a88c70db21a2c00240df80b2034c2e980c1022a007c00b80cf0a92150c20183ff0942037c07080e38b1e0dba070c043019e005400d83c10cee249a06fc0c1003e0bf406a836f0b1e11ca069c01f01a5016620a801f0182016206dc01f1372015a06cc01f0aa22074124844081af007c0008237088503560c3802281a7030401340d18a520f9a00fc0c1003d006e361801a80631b0c018405980b2034a010c6c30041033e36183288193144c06940c78932034a061c49f01a502fe3618d5e817b1b0c1f440b987a2034a05bc0ff01a502ce29a80d2815f104c06940ab86b2034a054c25701a5028636181ac813f0914069409d8d8603ea004c00901a5026e36184d481331b0c307402f805e034a04ac8ff01a5024e48a80d28123232c06940898d86195a042c6a301a501ee41780d280eb1fd406940738d86131a038c6c32ed101be35280d280db587c069406b8d865632034c68101a5018633980d280bf1ea4069405b8df6034a024c6b101a5011633c80d2806b1b0c34e40338d861a4a016c53104b9006e00d83291095007e0168591005a0d8400f86f107f2136408a8495031a003c05c857700e216340198259029e19f4022820d0412547400a821d0b6e17fc5394033805a0d8400f86f107f212540c6800f0b1a01c426c8115017215dc019825d017e08340d4801509d609ec2ff9310806700b41b0801f0de20fe424a818d001e163403884d9022a109433e80350066154c05e4035807600b400f83610de2) (q (ReplayFast.packedGroup 6 0x8d4abe93572b221a3433881c5044210cca48401782a215ac0b980b501761054007816b003e055c00c82170152005c88283ab0e7d00660028157003205442b581730afa105425b8021082206bcb8182bb2eaa01d43ba4021896e54741d594b70796043200fc1250efa261c15e833f02fd00260048007001e007c652801f2cf6001a00fc009003e00840048007001e3f6c6284021800a001c09288890012003cb6a851d2a4e14b4448831d05260a54314858b02961cf45a181c30ade5ab465c8af518ae054401186ab027e01243e280c518820a2423b806908e208d44ad82d2803f007c0078bc4803f001cb6a88910c52162c5e0400980121cf4208858080130044003949f000e586c09a801f0042001c0078025167e4874629875f067a1cf439882f9058a064416e82c9001201fc2534025803e001c0ec82b9017900860038523001e042c010920f004a008c18e833d243a548c6294025800a001c907800f0b0a126cb6a4021801e0074003810b241e148c0078023063a548cac58bbe803f01dc0108007021604ec8f0883d003e008c18e8346804301dc003873d0e624bd416283370466104415c8113090a0adc16e81d908120f9416985ef0b8a51c4849401f800a001c007801f241e161200fc005000e2d8c93b4007800a00843c1800f0786001c287801f0022009c37e8a67090e467c0db9199147e12c4b8182cd0755001e0158731000a0094015872524b600843c1800f0786007c5338487000e06da015c005003e009c533855b0ef642fc9a44027804248e400f402580421e0c00783c30e7a12c40c84021800a008400f8703090e156437e851b25e100860028021150e007ca958a688043007c01093491122465c002801f0ab60044007833f0092008c01e877b06aa00943988161147d00960028725009200f4008833f0046003c3e2853f09ae12c2010c005003e156ca948a66803f007c0128021001e29fc0088029004e2a02014c005067a106401187712aad007e0028011004a04d4010800f14fe298c37b891d14ea1cbca6c95db15022394477875f067a1aac0a28879018a58246a88377003e29b423a93630efe0e6c3458a64804b003c53f8a3b09be1bda010c00f14fe00841d58a75005200140078a7f09e2143c01083ab14ea009427c801102a20624015802f0e5e008c0b98a630aba13d448e873d269a06441628a8105721dc43b98791081a023c04a83b1012500be002800f14c6157400881510afa52fc698934d150100ae002800f14c600841d58a750aba143c53f853f00564d340368a808057003c014ca3b0e9a3bd2013c00f243a1bda010c00f07d613d453f8021000a003c37b891d0022054490e8a8109be28ec2068419027e01243b88773059a02540494025800a003c53f8a630dee0c7425a4021801e285c37882b9010206fa00fc579015e08ac41580b900ca01bc03d8024802b003c219802a80230074007c0050afe06340088015001e187c22a80210395003e00f80150ae6001400f800f0ff60054065802f2bee1e8a007c015003e032c008818d0a72031c02f847900fe372c0078e84803f001400a8011031a007c3d58ae3005e0fb4010c0c700be11e40db401f8ace00440c6801f0d22148c010859300be009c2cc4021802a063429485250041009e00f818d0d22009cb0d85c6804f00442b3801f00620634348801508ea00a48a585610a46359c019877711d622740134033831a007c01480110d2200c497a85ed002a11d48a584150a461edc33180330de2022c6a292090d160bd4a4880b9115900ce331801f006200a40c680110d22005420a87490a4611d4019860b053a129a019c6910a46552c1fd4031831a1cc43484029800a007c0c680110d2200543a4847507ea01dc03f807d0a521c9c253803f01660e6c875868b0079007e00a847507ea00440c6802f003e00a42948561006201dc03e8a99094e103401f80b307360ddc000808710ba05149b18451018a1a2c0204031805e007c0c68b030e62334a014c56700220634017801f1606005423a807f0052163c2278af7048e15d447587252bf900a600288e91b962bdc2258420803f005423a801100be06da00ac0050022063429c857f002a007c3b48adb005e0324577848300fe017c4748dcb15ce112c861401f800a004429c857f003e1e34614802f0192027c24181b6803f001400a85390afe0b3c05587b100fe53f200ac005031a14e42bf8a0306be297a008c18d0a7215fc00f802900220d7c5014011803e0044017824b0ace063429c857700fe00cc577805f15da00c43af8d2515ce0bdc0c985251ace0052018c0110a72007c019818d005e00c45774033a2da0042014c005003e00440c6853900a9007e002818d003e00a4008802f00662b92014c01f002200bc0c68029141a00ce02f849d02c900a6014824b00fe0044236856700661494123883d10d64bfc99f803b018a1a2ca5b811f023a0d341a38293063a243a019c01f002200bc125818d225a2bdc02f873d1f4a0642014c24b00fe004400f802f031a00a4018c05f02c900a65818abb02564bd43f6872506ee0de47698af6803f092c1ce80110196007cafc886f0ff24ad200fc005002200bc12587fb0052007c24e8a3680532da41254011800a092c0c6853900221eac3d88b690e05004629c80290afe063400840298496) (ReplayFast.packedGroup 5 0x4e39e80118012003c00880130e8e00567ed80068027002400780110f6a001c2b5801300ee01fc03e83ab0f72442c8e684a7023a00ec206803f074a078c00e80d50861004e004800f0022001c00a810b0026496c28781ff00161cc40118141063a023444b833d0365004e00a811f00260024007801100160014000803b070e132c08e811f096e15f40118185002e04a4163804b0821005e0028009001e0bc4286882b079608ec0dd4013800a025c0098005001e0024246803b2296058c05b86f0802b00142b58009001e00443cf856109ae442c1bb800b0a1e0eac0a8817301620a9400a875280230044003801700fe002428e855b251e224c8f093070aae49dc42b874b02160ddcaa74011800a0024003801700fe003c246851d0ab64a3c44d87df003e03d4058801102a20ce401181730ad6008200fc00f018a4aa400e4017800a00240078017003e08ec24380c30a9e00943e287a0803f0024012801f246a145200fc005082a005c0248011067e4acc01180070a3a00242ad928f11361f7c00786ab003e1f14062877108ee02c458580f500ee023c3e981b0804b0014003851d0ab64a3c44991e124a60b4400b889d111e43b4024802500220cfc011803d0062009c01780330bce00aa019c005000e147400495670f9e4662017c04500b62042013c005009200f420a802707f600bc01540318012001c30584a724ca1c32017c061277a11dc3e6402b809210540b588610f9a16dc05680370ee202141d193fc804f011405c80910bcd0096024841500124acc995833f0f6d005e003851d0ab64a3c4478025004e0014004800f0476121c00b87b30f42037475e87aa804f009c003851d0012156c9478893113a2244314858b0ea227bc39d4027800a009420a80070a3a00242ad928f11264784448885f0756496c885837702164f0c3d080150002021c3ac4025801e0074092801f0043156c00480070a3a4a3c44886290042162c39d4021800a054495380c50012003cb81823b000e147494788910c52223c0a28021004a00143c592cf029500962c580068043001c28e928f112622742749204803f003c1d5925b2216014408e801991b2007200bc22b0869002600b800f003a002400c81948013005c0ca8009002e007c012856b001e00740a88173004202d409280bb0d2e5e0c14a8009000e003c00e801705720f0c0df807f063e0eac0148660804b0ae40de4021802e1054412401f82c6003c00e84150046061c007817b00330cfc1e14017801e00740048151024a003c00b811f023a008c3be833f0822206200bc00502a215f409284150ad612dc0b980bb016a04bc00b81a92a4a))) (q (ReplayFast.packedGroup 4 0xbe016801b057226ec10180172b2200ac1b5827d09d500b600d82b907f2001200cc01b003211dc250831b0e7a10f478a4019824a1cf408e811f0032104200dc163005215dc2b381250e7a104449084b70a4a134c9e2871b0e2e1c6400d80a3007618f425682ea800f02fc0034005800e0014050402b800a027400340298136001a013c007000a0262012c0051111008e002861e80430224003401f800a19c200ec007000a01ca00bc007000a01aa00ac29b000d004e3358006802300140a5400fa27e001a006c36f000d002e01a80068013001c002800900160dcc207801c8017001c0028009091e11b40c68529001e20ac35f800d052e07d406883e3080a01c40088013001609e413692810199004e09285b680230f342ec97830059002e00587a6801f001c002847f09121ec456d814914bd002e2a782968013197c003848f08da159c29480350b25001e007801d000a00240058007090e48d43d14007800a004c003800b0a3a0044392800925aa224c44e80150f464e2c95e95410f66029c00b87a0802b002c2ac800725aa22448cb91770021002e0028009001e1e7c0088725000e07fc2b0800b011a46bc91188d48017002400780150e8e0014004800f00161e7c2b0800703fe148c91093e711de13b43a4915d23fa06cc00bc3ab0051) (q (ReplayFast.packedGroup 3 0xa84108820f0c4d002e01d801500120d340af883b0022004c4104007800600340038525000a477476982b90ace0006000816307f20072003c57f031a008c3e7800700221cec16785c6800f00941a481170a2e21ec0c687cb2c364954348400580161754002821125b6003a002c0270016175400b873d25b62714ac890e326ae15ac007800704160eac00280cd278a029400c8577082218f4286882b003d006639e800b0baa4b6c00383ab0ad6003c1058005278a005c06680a521c62714013816300420f242d7400b8032159c2bb801b057200bc005802d0336178c10184e126ae1cf4ac88411005614948739407071d) (ReplayFast.packedGroup 1 0x148009130a001400180070ad6003415c8ed323ba14940004007800e000c002800d0572164400a80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39743 : (runProg 6 (evenMask 217) (s39743,get4 s39743 0) p39743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h29 h62 h64 h76 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u62 (R u29 (R u26 Z1526 26) 29) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7749 u28 28),(R u1 Z3 1)⟩,⟨Z1025,(R Z4929 u76 76),Z1025,Z1025⟩,⟨(R u109 Z1924 109),Z5785,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z6961 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3719,(R Z7841 u64 64),(R u8 Z160 8)⟩,⟨(R u87 Z1192 87),(R Z5050 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,(R Z6100 u64 64),Z2060,Z2060⟩,⟨(R Z2782 u126 126),Z7160,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1444,Z5309,Z1444,Z1444⟩,⟨(R u107 Z2235 107),(R Z6578 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2883,(R Z7458 u30 30),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z752 80),Z4476,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1768,(R (R Z5485 u22 22) u124 124),Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R Z6817 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z7642 u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7766 u28 28),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z4956 u22 22) u76 76),Z1042,Z1042⟩,⟨Z1968,(R Z5811 u124 124),Z1968,Z1968⟩,⟨Z2649,(R (R Z7000 u28 28) u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1229 87),(R Z5214 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2087,Z6326,Z2087,Z2087⟩,⟨(R Z2813 u23 23),(R Z7239 u30 30),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4108 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u29 Z1575 29),Z5378,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u43 Z2251 43),Z6637,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2937 113),(R Z7500 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4575,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R Z6843 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,Z7662,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7785 u30 30),(R u65 Z62 65)⟩,⟨Z1133,(R Z5012 u76 76),Z1133,Z1133⟩,⟨Z1991,(R Z5840 u124 124),Z1991,Z1991⟩,⟨(R Z2679 u124 124),Z7024,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u78 Z293 78),Z3823,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1304 u90 90),Z5270,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R Z6416 u30 30),Z2175,Z2175⟩,⟨Z2834,(R Z7286 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z589 u28 28),Z4234,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1621 u93 93),Z5404,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2317 109),Z6723,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7538 u30 30) u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4611 u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1861,(R Z5695 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z6868 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7684 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,Z7809,(R u1 Z104 1)⟩,⟨(R u87 Z1176 87),(R Z5030 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨Z2731,(R Z7117 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),Z3866,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1390,Z5288,Z1390,Z1390⟩,⟨(R u43 Z2216 43),Z6478,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2867,Z7429,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z703 78),Z4296,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u80 Z1667 80),(R Z5464 u22 22),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6783 u28 28),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u107 Z3045 107),(R (R Z7596 u28 28) u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z995,Z4693,Z995,Z995⟩,⟨Z1881,Z5764,Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z6889,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3417,(R Z7722 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R (R Z7753 u28 28) u64 64),(R u1 Z14 1)⟩,⟨Z1029,(R Z4933 u76 76),Z1029,Z1029⟩,⟨Z1939,Z5792,Z1939,Z1939⟩,⟨Z2626,(R Z6973 u30 30),Z2626,Z2626⟩⟩,⟨⟨Z183,Z3739,(R Z7847 u64 64),Z183⟩,⟨(R u87 Z1196 87),(R Z5193 u22 22),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u8 Z2065 8),Z6182,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2786 u126 126),(R Z7166 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z455,(R Z4058 u76 76),Z455,Z455⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5322 u22 22),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2239 107),(R Z6588 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,(R Z7473 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z776,Z4496,Z776,Z776⟩,⟨Z1772,(R Z5493 u22 22),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6823,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7646 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R Z7771 u30 30),(R u65 Z34 65)⟩,⟨(R Z1093 u93 93),(R (R Z4960 u22 22) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1975,(R Z5820 u124 124),Z1975,Z1975⟩,⟨Z2654,(R Z7005 u30 30),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1236 87),(R Z5218 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2098 u72 72),(R Z6346 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2818,(R Z7251 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4112 u76 76) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,Z5385,Z1582,Z1582⟩,⟨(R u107 Z2273 107),Z6666,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2949,Z7507,Z2949,Z2949⟩⟩,⟨⟨Z922,(R Z4579 u124 124),Z922,Z922⟩,⟨(R u107 Z1828 107),Z5668,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),(R Z6848 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3298,Z7667,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7789 u30 30),(R u65 Z66 65)⟩,⟨Z1137,(R Z5016 u76 76),Z1137,Z1137⟩,⟨Z1995,(R Z5847 u124 124),Z1995,Z1995⟩,⟨(R u49 Z2688 49),(R Z7033 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3829,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u26 Z1317 26),(R Z5274 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2195,Z6430,Z2195,Z2195⟩,⟨Z2844,Z7399,Z2844,Z2844⟩⟩,⟨⟨(R u45 Z631 45),Z4239,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5409 u124 124),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2322 109),Z6736,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3005 43),Z7557,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z970,(R Z4637 u124 124),Z970,Z970⟩,⟨Z1866,(R Z5702 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7690 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R Z7816 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1180 87),(R Z5035 u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2047,Z5982,Z2047,Z2047⟩,⟨(R u62 Z2745 62),(R Z7132 u28 28),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u8 Z360 8),Z3875,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1394,Z5293,Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R Z6494 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2871,(R Z7443 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4330 u22 22),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u80 Z1671 80),(R Z5468 u22 22),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u109 Z2360 109),Z6790,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7602 u30 30),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z1002,(R Z4698 u124 124),Z1002,Z1002⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3436,(R (R Z7734 u28 28) u30 30),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7757 u28 28),(R u65 Z21 65)⟩,⟨Z1033,(R Z4940 u76 76),Z1033,Z1033⟩,⟨Z1955,Z5798,Z1955,Z1955⟩,⟨Z2636,(R Z6991 u64 64),Z2636,Z2636⟩⟩,⟨⟨(R Z191 u76 76),Z3759,(R Z7852 u64 64),(R Z191 u76 76)⟩,⟨(R u87 Z1200 87),Z5201,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2069 8),(R Z6232 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2795,(R Z7193 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u26 Z469 26),(R Z4084 u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u29 Z1478 29),Z5358,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u43 Z2243 43),(R (R Z6598 u30 30) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2892,(R Z7478 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4558,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1778,(R Z5498 u22 22),Z1778,Z1778⟩,⟨(R u80 Z2481 80),(R Z6829 u28 28),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3239,(R Z7650 u28 28),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7777 u30 30),(R u1 Z38 1)⟩,⟨Z1125,(R (R Z4965 u22 22) u76 76),Z1125,Z1125⟩,⟨Z1983,Z5827,Z1983,Z1983⟩,⟨Z2666,Z7011,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1245,Z5249,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6356,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2822 87),(R Z7257 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4206,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1591,Z5391,Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R Z6697 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7526 u28 28),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z932,Z4587,Z932,Z932⟩,⟨Z1840,Z5675,Z1840,Z1840⟩,⟨(R u113 Z2516 113),(R Z6852 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7674,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3652,(R (R Z7793 u30 30) u64 64),(R u65 Z70 65)⟩,⟨Z1141,(R Z5021 u76 76),Z1141,Z1141⟩,⟨Z2017,(R Z5854 u124 124),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R Z7072 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3854,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1360,Z5279,Z1360,Z1360⟩,⟨Z2202,(R Z6446 u64 64),Z2202,Z2202⟩,⟨Z2852,Z7406,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4243 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u80 Z1654 80),(R Z5416 u124 124),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 Z2326 109),Z6742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3015 43),(R Z7566 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u87 Z980 87),Z4656,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1873,Z5755,Z1873,Z1873⟩,⟨(R u49 Z2532 49),Z6876,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3375,(R (R Z7696 u28 28) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R Z7831 u64 64),(R u65 Z128 65)⟩,⟨(R u87 Z1184 87),(R (R Z5039 u76 76) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2051,Z6010,Z2051,Z2051⟩,⟨Z2763,(R Z7140 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z369 8),Z3879,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1399,Z5298,Z1399,Z1399⟩,⟨(R u107 Z2226 107),Z6518,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2875,(R Z7448 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u78 Z716 78),(R Z4349 u22 22),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5473 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6797 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3143 109),(R Z7617 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1017,(R Z4712 u124 124),Z1017,Z1017⟩,⟨Z1889,Z5774,Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R Z6907 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3462,(R (R Z7738 u28 28) u30 30),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z7762 u28 28) u64 64),(R u65 Z25 65)⟩,⟨Z1037,(R Z4948 u76 76),Z1037,Z1037⟩,⟨Z1962,(R Z5804 u124 124),Z1962,Z1962⟩,⟨Z2645,(R Z6996 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u8 Z1220 8),Z5207,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2080,Z6304,Z2080,Z2080⟩,⟨(R Z2809 u23 23),(R Z7226 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4096 u76 76),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u78 Z1559 78),Z5374,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2247 43),Z6614,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2924 113),(R Z7485 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4570,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,(R (R Z5503 u22 22) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2500 49),(R (R Z6839 u28 28) u30 30),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3248,(R Z7655 u30 30),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R (R Z7781 u30 30) u64 64),(R u1 Z42 1)⟩,⟨Z1129,(R Z4995 u76 76),Z1129,Z1129⟩,⟨Z1987,(R Z5832 u124 124),Z1987,Z1987⟩,⟨(R Z2675 u124 124),Z7016,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z3817,Z283,Z283⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z5255 u124 124),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6402,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R (R Z7264 u30 30) u64 64),Z2830,Z2830⟩⟩,⟨⟨(R Z559 u76 76),Z4220,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1615 87),Z5398,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2313 109),Z6713,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7534 u30 30),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4600,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1856,Z5686,Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6857,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7678,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3658,Z7804,(R u1 Z89 1)⟩,⟨Z1145,(R Z5025 u76 76),Z1145,Z1145⟩,⟨Z2022,(R Z5863 u124 124),Z2022,Z2022⟩,⟨(R u113 Z2719 113),Z7101,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3861,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1383 u28 28),Z5284,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2210 43),Z6466,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R Z7422 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4276,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u80 Z1661 80),(R Z5448 u22 22),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 Z2331 45),Z6758,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3037 107),(R Z7578 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z989,Z4680,Z989,Z989⟩,⟨Z1877,Z5760,Z1877,Z1877⟩,⟨(R u113 Z2552 113),(R Z6883 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,(R (R Z7704 u30 30) u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3713,(R Z7836 u64 64),(R u8 Z148 8)⟩,⟨(R u87 Z1188 87),(R (R Z5044 u76 76) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2056 8),Z6050,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2773,(R Z7151 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3883,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨(R u107 Z2230 107),(R Z6552 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2879,(R Z7453 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4358 u22 22) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,(R (R Z5478 u22 22) u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6805 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z7629 u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z1021,(R (R Z4922 u22 22) u76 76),Z1021,Z1021⟩,⟨(R u45 Z1899 45),Z5779,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),(R Z6945 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3467,(R Z7743 u28 28),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨Z1026,(R Z4930 u76 76),Z1026,Z1026⟩,⟨(R u109 Z1925 109),(R Z5787 u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),Z6965,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z161,Z3722,(R Z7842 u64 64),Z161⟩,⟨(R u87 Z1193 87),(R (R Z5051 u76 76) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2062 8),Z6118,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2783,Z7161,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),(R Z3962 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5311 u124 124),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2236 107),(R Z6580 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2884,(R Z7459 u30 30),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z755 80),Z4478,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1769,(R Z5489 u22 22),Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6819 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3211,(R (R Z7643 u28 28) u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R (R Z7767 u28 28) u64 64),(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4957 u22 22) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1970,(R Z5815 u124 124),Z1970,Z1970⟩,⟨Z2650,(R Z7001 u30 30),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1231 87),(R Z5215 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2089,Z6328,Z2089,Z2089⟩,⟨Z2815,(R Z7247 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z512,(R (R Z4109 u76 76) u124 124),Z512,Z512⟩,⟨(R u29 Z1576 29),(R Z5379 u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u43 Z2252 43),Z6646,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2942,(R Z7502 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨(R u107 Z1818 107),Z5665,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),(R Z6844 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3261,Z7663,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7786 u30 30) u64 64),(R u65 Z63 65)⟩,⟨Z1134,(R Z5013 u76 76),Z1134,Z1134⟩,⟨Z1992,Z5843,Z1992,Z1992⟩,⟨(R Z2680 u124 124),Z7025,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3825,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5271,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2176,Z6418,Z2176,Z2176⟩,⟨Z2840,(R Z7289 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4236,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1625,(R Z5405 u124 124),Z1625,Z1625⟩,⟨(R u109 Z2319 109),Z6725,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7551 u64 64),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4612 u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1862,Z5698,Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,(R Z7686 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R Z7811 u64 64),(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),(R Z5031 u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2043,Z5972,Z2043,Z2043⟩,⟨Z2734,(R Z7127 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z356 8),Z3868,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1391,(R Z5289 u124 124),Z1391,Z1391⟩,⟨(R u43 Z2217 43),Z6482,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2868,(R Z7433 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4300,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u80 Z1668 80),(R Z5465 u22 22),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2356 109),(R Z6784 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3047 u124 124),(R Z7599 u30 30),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z996,Z4694,Z996,Z996⟩,⟨Z1882,(R Z5765 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R Z6891 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3432,(R Z7729 u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7754 u28 28),(R u1 Z18 1)⟩,⟨Z1030,(R (R Z4934 u76 76) u124 124),Z1030,Z1030⟩,⟨Z1943,(R Z5793 u124 124),Z1943,Z1943⟩,⟨Z2628,Z6976,Z2628,Z2628⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3741,(R Z7848 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u87 Z1197 87),Z5196,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2066,(R Z6198 u30 30),Z2066,Z2066⟩,⟨Z2787,(R Z7169 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4060 u76 76),Z459,Z459⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5324 u22 22) u124 124),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u107 Z2240 107),(R Z6590 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,Z7474,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4504 u124 124),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1773,(R Z5494 u22 22),Z1773,Z1773⟩,⟨(R u80 Z2476 80),Z6824,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7647 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7772 u30 30),Z35⟩,⟨Z1122,(R (R Z4961 u22 22) u76 76),Z1122,Z1122⟩,⟨Z1979,Z5822,Z1979,Z1979⟩,⟨Z2660,(R Z7006 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R (R Z5219 u22 22) u124 124),Z1238,Z1238⟩,⟨(R Z2099 u72 72),(R Z6348 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2819,(R Z7253 u28 28),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),Z4190,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1584 29),Z5386,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6670 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7511 u64 64),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z925,(R Z4580 u124 124),Z925,Z925⟩,⟨(R u107 Z1830 107),(R Z5669 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2513 113),(R Z6849 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3299,Z7668,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R (R Z7790 u30 30) u64 64),(R u65 Z67 65)⟩,⟨Z1138,(R Z5017 u76 76),Z1138,Z1138⟩,⟨Z1996,Z5849,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7035 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1327 26),Z5276,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨Z2846,(R Z7401 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z633 45),Z4240,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5411,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2323 109),(R Z6738 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 Z3007 43),Z7558,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z971,(R Z4639 u124 124),Z971,Z971⟩,⟨Z1867,(R Z5706 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2529 49),(R Z6873 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,(R Z7691 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,(R Z7817 u64 64),(R u65 Z125 65)⟩,⟨(R u87 Z1181 87),(R Z5036 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨(R u62 Z2748 62),(R Z7135 u28 28),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u8 Z363 8),Z3876,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1395,Z5294,Z1395,Z1395⟩,⟨(R u43 Z2223 43),(R Z6498 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,(R (R Z7444 u28 28) u30 30),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4332 u22 22),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1673,(R Z5469 u22 22),Z1673,Z1673⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6792 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3076 u28 28),(R Z7603 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z1005,(R Z4700 u124 124),Z1005,Z1005⟩,⟨Z1886,Z5770,Z1886,Z1886⟩,⟨(R u49 Z2577 49),Z6896,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3437,(R (R Z7735 u28 28) u30 30),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R (R Z7758 u28 28) u64 64),(R u65 Z22 65)⟩,⟨Z1034,(R Z4942 u76 76),Z1034,Z1034⟩,⟨Z1956,(R Z5799 u124 124),Z1956,Z1956⟩,⟨Z2640,(R (R Z6992 u28 28) u30 30),Z2640,Z2640⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3760,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2076,Z6296,Z2076,Z2076⟩,⟨Z2801,(R Z7201 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u26 Z473 26),(R Z4086 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u29 Z1480 29),(R Z5360 u124 124),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u43 Z2244 43),(R (R Z6599 u30 30) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2893,Z7479,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4560,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1779,(R Z5499 u22 22),Z1779,Z1779⟩,⟨Z2482,(R Z6830 u30 30),Z2482,Z2482⟩,⟨Z3241,(R (R Z7651 u28 28) u64 64),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7778 u30 30),(R u1 Z39 1)⟩,⟨Z1126,(R Z4992 u76 76),Z1126,Z1126⟩,⟨Z1984,Z5828,Z1984,Z1984⟩,⟨Z2667,Z7012,Z2667,Z2667⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3811,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1253 u72 72),Z5250,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6366 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2823 87),(R Z7260 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4208,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1603 87),Z5392,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2308 45),(R Z6700 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u26 Z2962 26),(R (R Z7530 u28 28) u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z933 u90 90),Z4588,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1849,(R Z5677 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z6853 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7675,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R (R Z7795 u30 30) u64 64),(R u65 Z71 65)⟩,⟨Z1142,(R Z5022 u76 76),Z1142,Z1142⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨(R u113 Z2713 113),Z7076,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3858,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1371,Z5280,Z1371,Z1371⟩,⟨Z2203,(R Z6456 u28 28),Z2203,Z2203⟩,⟨Z2853,Z7408,Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4244 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1656,(R Z5444 u22 22),Z1656,Z1656⟩,⟨(R u109 Z2327 109),(R Z6747 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3016 43),(R Z7568 u28 28),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4662 u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1874,Z5756,Z1874,Z1874⟩,⟨(R u113 Z2549 113),(R Z6877 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3378,(R Z7697 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7832 u64 64),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),(R Z5041 u76 76),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2052,Z6012,Z2052,Z2052⟩,⟨Z2764,(R Z7141 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z372 8),Z3880,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1403,Z5299,Z1403,Z1403⟩,⟨(R u107 Z2227 107),(R Z6530 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2876,(R Z7449 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z722 78),(R Z4350 u22 22),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5475 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6800,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3145 109),Z7618,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1018,(R Z4726 u124 124),Z1018,Z1018⟩,⟨Z1890,Z5775,Z1890,Z1890⟩,⟨(R u49 Z2590 49),Z6911,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3463,(R (R Z7739 u28 28) u30 30),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R Z7763 u28 28),(R u65 Z26 65)⟩,⟨Z1038,(R (R Z4949 u76 76) u124 124),Z1038,Z1038⟩,⟨Z1964,Z5807,Z1964,Z1964⟩,⟨Z2646,(R Z6997 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1221 8),(R Z5210 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2081,(R Z6310 u28 28),Z2081,Z2081⟩,⟨(R Z2810 u23 23),(R Z7228 u28 28),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4100 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z5375,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u43 Z2248 43),Z6618,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2928 113),(R Z7488 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R Z5505 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z6840 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3250,(R Z7656 u30 30),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7782 u30 30),(R u1 Z43 1)⟩,⟨Z1130,(R Z4997 u76 76),Z1130,Z1130⟩,⟨Z1988,Z5834,Z1988,Z1988⟩,⟨(R Z2676 u124 124),(R Z7021 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z290 78),Z3818,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1296,Z5257,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),(R Z7271 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4222,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1616 87),Z5399,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2314 109),Z6719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7535 u30 30),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z958 u23 23),Z4604,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1858,Z5688,Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R Z6862 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,Z7679,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,Z7805,(R u1 Z91 1)⟩,⟨Z1146,(R (R Z5026 u76 76) u124 124),Z1146,Z1146⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R u113 Z2720 113),(R Z7108 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3862,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1387,Z5285,Z1387,Z1387⟩,⟨(R u43 Z2212 43),Z6470,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R Z7424 u28 28),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4280,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1662,(R Z5449 u22 22),Z1662,Z1662⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6763 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u107 Z3041 107),(R Z7587 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z990,(R Z4681 u124 124),Z990,Z990⟩,⟨Z1878,Z5761,Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z6886,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7710,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3715,Z7837,(R u8 Z154 8)⟩,⟨(R u87 Z1189 87),(R Z5046 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2057,Z6058,Z2057,Z2057⟩,⟨Z2776,Z7152,Z2776,Z2776⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3884,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1410,(R Z5304 u124 124),Z1410,Z1410⟩,⟨(R u107 Z2232 107),(R Z6562 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2880,(R Z7455 u30 30),Z2880,Z2880⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4360 u22 22) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R Z5480 u22 22),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6808 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R Z7631 u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z1022,(R Z4925 u76 76),Z1022,Z1022⟩,⟨(R u45 Z1904 45),(R Z5780 u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2604 113),(R Z6950 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3488,(R Z7744 u28 28),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R Z7751 u28 28),(R u1 Z8 1)⟩,⟨Z1027,(R Z4931 u76 76),Z1027,Z1027⟩,⟨(R u109 Z1930 109),Z5789,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2616 113),(R Z6970 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z165,Z3733,Z7843,Z165⟩,⟨(R u87 Z1194 87),(R Z5053 u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2063,(R Z6134 u30 30),Z2063,Z2063⟩,⟨(R Z2784 u126 126),(R Z7162 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4054 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5317 u22 22),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),(R Z6582 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2885,(R (R Z7460 u30 30) u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z756 80),Z4493,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1770,(R Z5490 u22 22),Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6820 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3229,(R Z7644 u28 28),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R (R Z7768 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),(R (R Z4958 u22 22) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1972,Z5818,Z1972,Z1972⟩,⟨Z2651,(R Z7003 u30 30),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1232 87),(R Z5216 u22 22),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2092,Z6330,Z2092,Z2092⟩,⟨Z2816,(R (R Z7248 u28 28) u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4110 u76 76) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1578,Z5381,Z1578,Z1578⟩,⟨(R u107 Z2269 107),Z6657,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2946,(R Z7503 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z906 u22 22),(R Z4577 u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1819 107),Z5666,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),(R Z6846 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3262,Z7664,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R Z7787 u30 30),(R u65 Z64 65)⟩,⟨Z1135,(R Z5014 u76 76),Z1135,Z1135⟩,⟨Z1993,(R Z5844 u124 124),Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z7026 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R u26 Z1315 26),Z5272,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨Z2841,(R Z7292 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4237,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5407,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2320 109),Z6729,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2999,Z7552,Z2999,Z2999⟩⟩,⟨⟨(R u87 Z968 87),Z4632,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1863,(R Z5699 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7687 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7812,(R u65 Z116 65)⟩,⟨(R u87 Z1178 87),(R Z5032 u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨(R u62 Z2736 62),(R Z7129 u28 28),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1392,Z5291,Z1392,Z1392⟩,⟨(R u43 Z2218 43),(R Z6490 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2869,(R Z7434 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4304 u124 124),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1669,(R Z5466 u22 22),Z1669,Z1669⟩,⟨(R u109 Z2357 109),Z6787,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3073 u64 64),(R Z7600 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z999,Z4695,Z999,Z999⟩,⟨Z1883,Z5767,Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R Z6892 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3433,(R Z7732 u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R Z7755 u28 28),(R u65 Z19 65)⟩,⟨Z1031,(R Z4936 u76 76),Z1031,Z1031⟩,⟨Z1949,Z5795,Z1949,Z1949⟩,⟨Z2633,(R Z6981 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R Z7850 u64 64),(R (R Z189 u72 72) u76 76)⟩,⟨(R u87 Z1198 87),Z5198,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2067 8),Z6206,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2790,(R Z7172 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4062 u22 22) u76 76),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5353,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2241 107),(R Z6594 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,Z7475,Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4554,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1774,(R Z5495 u22 22),Z1774,Z1774⟩,⟨(R u80 Z2479 80),Z6827,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3236 u64 64),(R Z7648 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R (R Z7775 u30 30) u64 64),(R u1 Z36 1)⟩,⟨Z1123,(R (R Z4962 u22 22) u76 76),Z1123,Z1123⟩,⟨Z1981,Z5823,Z1981,Z1981⟩,⟨Z2661,(R (R Z7008 u30 30) u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,(R Z5221 u22 22),Z1240,Z1240⟩,⟨(R Z2100 u72 72),Z6350,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2820 87),(R Z7255 u28 28),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4194 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1585 29),(R Z5387 u124 124),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2299 45),(R Z6672 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u26 Z2956 26),(R (R Z7522 u28 28) u30 30),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z930 u90 90),Z4585,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R Z6850 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3310,(R Z7672 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7791 u30 30),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z5018 u76 76) u124 124),Z1139,Z1139⟩,⟨Z2006,(R Z5851 u124 124),Z2006,Z2006⟩,⟨(R u49 Z2700 49),(R Z7036 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5277,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨Z2847,(R Z7402 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4241 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5412 u124 124),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R Z6739 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3009 43),(R Z7560 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z972,(R Z4640 u124 124),Z972,Z972⟩,⟨Z1869,Z5753,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6874,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3357,(R Z7693 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R Z7822 u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1182 87),(R Z5037 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2049,(R Z5994 u30 30),Z2049,Z2049⟩,⟨(R u62 Z2751 62),(R (R Z7136 u28 28) u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u8 Z365 8),Z3877,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1397,(R Z5295 u124 124),Z1397,Z1397⟩,⟨(R u43 Z2224 43),Z6506,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2873,(R Z7445 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4337 u22 22),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1678,(R (R Z5470 u22 22) u124 124),Z1678,Z1678⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6794,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7604 u30 30) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z1008,Z4706,Z1008,Z1008⟩,⟨Z1887,(R Z5771 u124 124),Z1887,Z1887⟩,⟨(R u49 Z2578 49),Z6898,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3439,(R (R Z7736 u28 28) u30 30),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7759 u28 28),(R u65 Z23 65)⟩,⟨Z1035,(R Z4945 u76 76),Z1035,Z1035⟩,⟨Z1959,Z5802,Z1959,Z1959⟩,⟨Z2642,(R Z6993 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3761,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u8 Z1218 8),Z5204,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2077,Z6298,Z2077,Z2077⟩,⟨Z2804,(R Z7214 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z474,(R Z4088 u76 76),Z474,Z474⟩,⟨(R (R (R u29 Z1489 29) u30 30) u61 61),Z5362,(R (R (R u29 Z1489 29) u30 30) u61 61),(R (R (R u29 Z1489 29) u30 30) u61 61)⟩,⟨(R u43 Z2245 43),(R (R Z6600 u30 30) u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),Z7480,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4566,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1780,(R (R Z5500 u22 22) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2490 49),Z6833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,(R Z7652 u30 30),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7779 u30 30),(R u1 Z40 1)⟩,⟨Z1127,(R Z4993 u76 76),Z1127,Z1127⟩,⟨Z1985,(R Z5829 u124 124),Z1985,Z1985⟩,⟨Z2670,Z7013,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z281 78),Z3813,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1254,Z5253,Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6378,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2827,(R Z7261 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z557 107),Z4214,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1605,Z5393,Z1605,Z1605⟩,⟨(R u45 Z2310 45),(R Z6708 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7532 u30 30),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R Z934 u90 90),Z4589,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1850,Z5679,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z6854 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3314 u126 126),Z7676,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨Z87,Z3654,(R (R Z7796 u30 30) u64 64),Z87⟩,⟨Z1143,(R Z5023 u76 76),Z1143,Z1143⟩,⟨Z2020,(R Z5857 u124 124),Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R Z7081 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z341,Z3859,Z341,Z341⟩,⟨Z1377,Z5281,Z1377,Z1377⟩,⟨Z2204,(R Z6458 u30 30),Z2204,Z2204⟩,⟨Z2856,(R Z7410 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4250,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u80 Z1657 80),(R Z5445 u22 22),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2328 109),(R Z6754 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3018 43),(R Z7569 u30 30),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z982,(R Z4664 u124 124),Z982,Z982⟩,⟨Z1875,Z5757,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R Z6880 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3380,(R Z7701 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z7833,Z139⟩,⟨(R u87 Z1186 87),(R Z5042 u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2053 8),(R Z6026 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2770,(R (R Z7144 u30 30) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3881,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1407,(R Z5300 u124 124),Z1407,Z1407⟩,⟨(R u107 Z2228 107),(R Z6532 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2877,(R Z7451 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z724,(R Z4351 u22 22),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5476 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6801,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7622 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z1019,(R Z4728 u124 124),Z1019,Z1019⟩,⟨(R u45 Z1892 45),(R Z5776 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),(R Z6916 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3464,(R (R (R Z7740 u28 28) u30 30) u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R Z7764 u28 28),(R u65 Z27 65)⟩,⟨Z1040,(R Z4951 u76 76),Z1040,Z1040⟩,⟨Z1965,(R Z5808 u124 124),Z1965,Z1965⟩,⟨Z2647,(R Z6998 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3765,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5212 u22 22),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2083,(R Z6312 u28 28),Z2083,Z2083⟩,⟨(R Z2811 u23 23),(R Z7237 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4102 u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1572,Z5376,Z1572,Z1572⟩,⟨(R u43 Z2249 43),(R Z6628 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2930 113),Z7490,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4573,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1789 43),(R (R Z5507 u22 22) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z6841 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,(R Z7657 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R Z7783 u30 30),(R u1 Z44 1)⟩,⟨Z1131,(R Z4998 u76 76),Z1131,Z1131⟩,⟨Z1989,(R Z5836 u124 124),Z1989,Z1989⟩,⟨Z2677,Z7022,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z291 78),Z3820,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5268,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6410 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),Z7279,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4224,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1617,(R Z5400 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2315 109),(R Z6721 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7536 u30 30),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z959 u23 23),Z4608,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,(R Z5690 u124 124),Z1859,Z1859⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3318,(R Z7681 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R Z7807 u64 64),(R u1 Z92 1)⟩,⟨Z1147,(R Z5028 u76 76),Z1147,Z1147⟩,⟨Z2032,(R Z5867 u124 124),Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R Z7109 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3863,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1388,Z5286,Z1388,Z1388⟩,⟨(R u43 Z2213 43),Z6474,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R Z7425 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4284,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u80 Z1663 80),(R Z5450 u22 22),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),(R (R Z7588 u28 28) u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z992,(R Z4683 u124 124),Z992,Z992⟩,⟨Z1879,Z5762,Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6887,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,(R Z7711 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3716,Z7838,(R u8 Z158 8)⟩,⟨(R u87 Z1190 87),(R Z5047 u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2058 8),Z6094,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2779,Z7158,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨Z1411,Z5306,Z1411,Z1411⟩,⟨(R u107 Z2233 107),(R (R Z6566 u28 28) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2881,(R Z7456 u30 30),Z2881,Z2881⟩⟩,⟨⟨(R Z749 u16 16),(R Z4366 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R Z5483 u22 22),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R Z7632 u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z1023,(R Z4927 u76 76),Z1023,Z1023⟩,⟨(R u45 Z1905 45),Z5782,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2605 113),Z6953,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3489,(R Z7745 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3498,(R Z7752 u28 28),(R u1 Z12 1)⟩,⟨Z1028,(R Z4932 u76 76),Z1028,Z1028⟩,⟨(R u109 Z1931 109),Z5791,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R Z6972 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3735,(R Z7845 u64 64),Z177⟩,⟨(R u87 Z1195 87),(R (R Z5055 u76 76) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2064 8),(R Z6166 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2785 u126 126),Z7165,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4056 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),(R Z5319 u22 22),(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2238 107),(R Z6586 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2886,(R Z7467 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u80 Z758 80),Z4494,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1771,(R (R Z5491 u22 22) u124 124),Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6822,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7645 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z7770 u30 30),(R u65 Z32 65)⟩,⟨(R u87 Z1072 87),(R (R Z4959 u22 22) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1973,Z5819,Z1973,Z1973⟩,⟨Z2653,(R Z7004 u30 30),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1234 87),(R Z5217 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2097 u72 72),Z6332,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2817 87),(R Z7250 u28 28),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4111 u76 76) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1579,Z5382,Z1579,Z1579⟩,⟨(R u107 Z2270 107),Z6662,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 Z2947 62),Z7506,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z921,(R Z4578 u124 124),Z921,Z921⟩,⟨(R u107 Z1827 107),Z5667,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,(R Z7666 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7788 u30 30),(R u65 Z65 65)⟩,⟨Z1136,(R Z5015 u76 76),Z1136,Z1136⟩,⟨Z1994,Z5846,Z1994,Z1994⟩,⟨(R u49 Z2687 49),(R Z7030 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3828,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u26 Z1316 26),Z5273,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨Z2843,Z7398,Z2843,Z2843⟩⟩,⟨⟨Z618,Z4238,Z618,Z618⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5408,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2321 109),(R Z6730 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3002 43),(R Z7556 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u87 Z969 87),Z4636,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1864,Z5701,Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z6871,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R (R Z7688 u28 28) u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R Z7814 u64 64),(R u65 Z117 65)⟩,⟨(R u87 Z1179 87),(R (R Z5033 u76 76) u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2046,Z5978,Z2046,Z2046⟩,⟨(R u62 Z2742 62),(R Z7131 u28 28),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u8 Z359 8),Z3874,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1393,Z5292,Z1393,Z1393⟩,⟨(R u43 Z2221 43),(R Z6492 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2870,(R Z7435 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4324 u22 22),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u80 Z1670 80),(R Z5467 u22 22),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6788,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7601 u30 30),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z1001,Z4696,Z1001,Z1001⟩,⟨Z1884,Z5768,Z1884,Z1884⟩,⟨Z2574,Z6893,Z2574,Z2574⟩,⟨Z3434,(R (R Z7733 u28 28) u30 30),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7756 u28 28),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z4937 u22 22) u76 76),Z1032,Z1032⟩,⟨Z1950,Z5797,Z1950,Z1950⟩,⟨Z2634,(R Z6982 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R Z190 u72 72),Z3758,(R Z7851 u64 64),(R Z190 u72 72)⟩,⟨(R u87 Z1199 87),Z5199,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u8 Z2068 8),Z6218,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2793,(R Z7192 u28 28),Z2793,Z2793⟩⟩,⟨⟨Z463,(R Z4082 u76 76),Z463,Z463⟩,⟨(R u29 Z1477 29),Z5354,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,(R (R Z6597 u30 30) u64 64),Z2242,Z2242⟩,⟨Z2891,Z7476,Z2891,Z2891⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4556,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1775,(R (R Z5496 u22 22) u124 124),Z1775,Z1775⟩,⟨(R u80 Z2480 80),(R Z6828 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3238,(R Z7649 u28 28),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7776 u30 30),(R u1 Z37 1)⟩,⟨Z1124,(R (R (R Z4963 u22 22) u76 76) u124 124),Z1124,Z1124⟩,⟨Z1982,(R Z5825 u124 124),Z1982,Z1982⟩,⟨Z2664,Z7010,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨Z1242,Z5248,Z1242,Z1242⟩,⟨(R Z2101 u72 72),Z6354,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2821,(R (R Z7256 u28 28) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z551 107),(R Z4196 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1588 29),Z5390,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2301 45),Z6694,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z2958 62),(R Z7525 u28 28),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z931 u90 90),Z4586,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1837,Z5672,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z6851 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7673,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7792 u30 30),(R u65 Z69 65)⟩,⟨Z1140,(R Z5020 u76 76),Z1140,Z1140⟩,⟨Z2008,Z5853,Z2008,Z2008⟩,⟨(R u113 Z2708 113),(R Z7052 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z318,Z3832,Z318,Z318⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5278,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨Z2201,Z6442,Z2201,Z2201⟩,⟨Z2850,Z7405,Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4242 u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1652,Z5414,Z1652,Z1652⟩,⟨(R u109 Z2325 109),Z6740,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3011 43),(R Z7563 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z979 87),Z4652,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1870,Z5754,Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z6875,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3372,(R Z7695 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7829 u64 64),(R u65 Z127 65)⟩,⟨(R u87 Z1183 87),(R Z5038 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2050,(R Z5996 u30 30),Z2050,Z2050⟩,⟨(R Z2757 u22 22),(R Z7139 u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u8 Z366 8),Z3878,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1398,Z5297,Z1398,Z1398⟩,⟨(R u43 Z2225 43),Z6510,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2874,(R Z7447 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z714 78),(R Z4338 u22 22),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5472 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6796 u28 28),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7611 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z1016,Z4708,Z1016,Z1016⟩,⟨Z1888,Z5773,Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R Z6900 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,(R (R Z7737 u28 28) u30 30),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7761 u28 28),(R u65 Z24 65)⟩,⟨Z1036,(R Z4947 u76 76),Z1036,Z1036⟩,⟨Z1960,Z5803,Z1960,Z1960⟩,⟨Z2643,(R Z6995 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,(R Z5205 u124 124),Z1219,Z1219⟩,⟨Z2078,Z6302,Z2078,Z2078⟩,⟨Z2808,(R Z7217 u28 28),Z2808,Z2808⟩⟩,⟨⟨(R u26 Z475 26),(R Z4092 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R u29 Z1490 29) u30 30) u61 61),Z5373,(R (R (R u29 Z1490 29) u30 30) u61 61),(R (R (R u29 Z1490 29) u30 30) u61 61)⟩,⟨(R u43 Z2246 43),Z6610,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u113 Z2921 113),(R Z7482 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1781,(R Z5502 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z6838 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3246,(R Z7654 u30 30),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R Z7780 u30 30),(R u1 Z41 1)⟩,⟨Z1128,(R Z4994 u76 76),Z1128,Z1128⟩,⟨Z1986,Z5831,Z1986,Z1986⟩,⟨Z2673,(R Z7015 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z282 78),Z3816,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z5254,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6384,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2828 87),(R Z7263 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4216,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1607 87),(R Z5394 u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6710 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7533 u30 30),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z936,Z4592,Z936,Z936⟩,⟨Z1853,Z5682,Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3315 u124 124),(R Z7677 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7803,Z88⟩,⟨Z1144,(R Z5024 u76 76),Z1144,Z1144⟩,⟨Z2021,(R Z5861 u124 124),Z2021,Z2021⟩,⟨(R u113 Z2718 113),Z7089,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3860,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1381 u28 28),(R Z5282 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(R Z6460 u30 30),Z2206,Z2206⟩,⟨Z2859,Z7417,Z2859,Z2859⟩⟩,⟨⟨(R u109 Z657 109),Z4252,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u80 Z1659 80),(R Z5447 u22 22),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2330 45),(R Z6755 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3019 43),(R Z7577 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z986,Z4676,Z986,Z986⟩,⟨Z1876,(R Z5758 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2551 113),(R Z6882 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,(R Z7703 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z7834,Z141⟩,⟨(R u87 Z1187 87),(R Z5043 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2054,Z6034,Z2054,Z2054⟩,⟨Z2772,Z7146,Z2772,Z2772⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3882,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1408,Z5302,Z1408,Z1408⟩,⟨(R u107 Z2229 107),(R Z6538 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2878,(R (R Z7452 u28 28) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),(R Z4352 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R Z5477 u22 22),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7626 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z1020,(R Z4921 u76 76),Z1020,Z1020⟩,⟨(R u45 Z1898 45),Z5778,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2602 113),Z6940,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,(R Z7742 u28 28),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3551,(R (R Z7765 u28 28) u64 64),(R u65 Z28 65)⟩,⟨Z1041,(R (R Z4954 u22 22) u76 76),Z1041,Z1041⟩,⟨Z1967,Z5810,Z1967,Z1967⟩,⟨Z2648,(R Z6999 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z211 1),Z3767,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1228 87),(R Z5213 u22 22),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2086,(R Z6314 u30 30),Z2086,Z2086⟩,⟨(R Z2812 u23 23),(R Z7238 u28 28),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4104 u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1573 29),Z5377,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u43 Z2250 43),Z6630,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2934 113),(R Z7492 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4574,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1792 43),Z5663,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),(R Z6842 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3258,(R (R Z7659 u30 30) u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,(R Z7784 u30 30),(R u1 Z45 1)⟩,⟨Z1132,(R (R Z4999 u76 76) u124 124),Z1132,Z1132⟩,⟨Z1990,Z5838,Z1990,Z1990⟩,⟨(R Z2678 u124 124),Z7023,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,⟨(R (R Z1302 u90 90) u93 93),Z5269,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2155,(R Z6414 u30 30),Z2155,Z2155⟩,⟨(R u87 Z2833 87),(R Z7282 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4232,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u87 Z1618 87),Z5403,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2316 109),(R Z6722 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7537 u30 30),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z960,(R Z4609 u124 124),Z960,Z960⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R u49 Z2523 49),Z6867,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z7682,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7808,(R u1 Z100 1)⟩,⟨(R u87 Z1175 87),(R Z5029 u76 76),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2035,(R Z5870 u124 124),Z2035,Z2035⟩,⟨(R u113 Z2726 113),Z7112,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3864,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1389,Z5287,Z1389,Z1389⟩,⟨(R u43 Z2214 43),Z6476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),Z7428,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4286,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u80 Z1665 80),(R (R Z5451 u22 22) u124 124),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6781,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u107 Z3044 107),(R Z7595 u28 28),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z993,(R Z4684 u124 124),Z993,Z993⟩,⟨Z1880,Z5763,Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z6888,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3399,Z7719,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3718,(R Z7839 u64 64),(R u8 Z159 8)⟩,⟨(R u87 Z1191 87),(R (R Z5048 u76 76) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2059 8),(R Z6098 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2781 u126 126),Z7159,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5307 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R Z6574 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2882,(R Z7457 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z750,(R Z4368 u22 22),Z750,Z750⟩,⟨Z1756,(R Z5484 u22 22),Z1756,Z1756⟩,⟨Z2435,Z6812,Z2435,Z2435⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),(R Z7633 u28 28),(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨Z1024,(R Z4928 u76 76),Z1024,Z1024⟩,⟨(R u109 Z1918 109),(R Z5783 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R Z6958 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3491,(R (R Z7747 u28 28) u64 64),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39743 ok39743)
