import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22933 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 92368640737296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 7822347328837284118582) (lf 29140480991253) (lf 29140480991253)) (lf 974871) (lf 17114833147)) (node (node (lf 42333143932939) (lf 116559507521576) (lf 42333143932939) (lf 42333143932939)) (node (lf 69823350956087) (lf 6789140490831622602772) (lf 69823350956087) (lf 69823350956087)) (lf 1990885) (lf 3227943)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485861384) (lf 114361557975096) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150666052578913616040) (lf 3457393)) (node (node (lf 819747502366670982) (lf 954875276826345500) (lf 819747502366670982) (lf 819747502366670982)) (lf 1712209) (lf 132507124990184) (lf 17046683683))) (node (node (node (lf 872488965) (lf 819734300642738192) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 9298276015816687157320) (lf 101717107957927) (lf 101717107957927)) (lf 14564368585) (lf 16980549853)) (node (node (lf 918828891447050372) (lf 138550008840236) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 140200686117023) (lf 7231952420594004721684) (lf 140200686117023) (lf 140200686117023)) (lf 7852630117) (lf 3350935)) (node (node (lf 86871821664394) (lf 138555109113976) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 1998964) (lf 1663051) (lf 1663051)) (lf 110016824868412175078228012) (lf 3359103)) (node (node (lf 101716168335525) (lf 1116979577059967006) (lf 101716168335525) (lf 101716168335525)) (lf 62127843418129) (lf 66528305913909) (lf 878307491057238046))) (node (node (node (lf 2617319431) (lf 12214255644) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136297) (lf 91268860657676) (lf 66524279136297) (lf 66524279136297)) (lf 2056395) (lf 1148555360443678910)) (node (node (lf 927828394321764486) (lf 116560447045686) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 565315) (lf 7010564478907416199204) (lf 565315) (lf 565315)) (lf 16040927463) (lf 3457357)) (node (node (lf 855771350710796430) (lf 900812289282998300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344237589254090412032012) (lf 114361960628286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9298226494919463764140) (lf 1144021517400522768)) (node (node (lf 128654404575394) (lf 9150666011339979096094) (lf 128654404575394) (lf 128654404575394)) (lf 132505178579145) (lf 8523817079) (lf 1144021520621748288))) (node (node (node (lf 900812294115631238) (lf 109961766567966) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1414197357364789290) (lf 9002677718788222386190) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 15101305037) (lf 3293461)) (node (node (lf 10134659219) (lf 113263120072776) (lf 10134659219) (lf 10134659219)) (node (lf 8412634141899923931268) (lf 101166478721066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915945) (lf 3391835)) (node (node (lf 1400995) (lf 927841584031383580) (lf 1400995) (lf 1400995)) (lf 12322920481182758551622) (lf 1144046262788374734) (lf 13087801408)) (node (node (lf 2886000655) (lf 1117002666804314164) (lf 2886000655) (lf 2886000655)) (lf 64327135043605) (lf 13872496543863466033208) (lf 1008919579315667022)))) (node (node (node (node (lf 1335429) (lf 105562780467216) (lf 1335429) (lf 1335429)) (node (lf 64325255864357) (lf 8265096213702441074752) (lf 64325255864357) (lf 64325255864357)) (lf 1777815) (lf 17114816747)) (node (node (lf 42334217805837) (lf 138549740404776) (lf 42334217805837) (lf 42334217805837)) (node (lf 516151) (lf 7010528441314304147476) (lf 516151) (lf 516151)) (lf 1990887) (lf 3391797)) (node (node (lf 10671546515) (lf 123159530176596) (lf 10671546515) (lf 10671546515)) (node (lf 128106595147913) (lf 1507384) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 3408249)) (node (node (lf 1035927981061849222) (lf 1144027563506122780) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 44535523155985) (lf 132506990739664) (lf 107212987154460))) (node (node (node (lf 4630814725) (lf 1134986279256293392) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 78074452492296) (lf 135802102669479) (lf 135802102669479)) (lf 16711885001) (lf 1720444884832141422)) (node (node (lf 43432789811215) (lf 13422362676) (lf 43432789811215) (lf 43432789811215)) (node (lf 1144019871287656606) (lf 9002866873271107174420) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15906709733) (lf 3473729)) (node (node (lf 10478164980977407000588) (lf 819741997224149020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15772262603) (lf 9002839868166017318962) (lf 15772262603) (lf 15772262603)) (lf 139104396091621) (lf 3473791)) (node (node (lf 128105521160357) (lf 7527091324072197799966) (lf 128105521160357) (lf 128105521160357)) (lf 62128917192721) (lf 139104664576213) (lf 116561319460916))) (node (node (node (lf 11208351879) (lf 13825064988) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023593) (lf 104463000387596) (lf 66524816023593) (lf 66524816023593)) (lf 1810525) (lf 3318163)) (node (node (lf 1225023080250834952) (lf 138550679928886) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1663171) (lf 101166076067876) (lf 1663171) (lf 1663171)) (lf 16040911047) (lf 3440975)) (node (node (lf 15101075601) (lf 1134999473395925020) (lf 15101075601) (lf 15101075601)) (node (lf 130305886871693) (lf 8781695128555888640080) (lf 130305886871693) (lf 130305886871693)) (lf 8523751535) (lf 13087522846)) (node (node (lf 1417261) (lf 8855301938875533361192) (lf 1417261) (lf 1417261)) (lf 132505178579089) (lf 17114800375) (lf 1008916280780783688))) (node (node (node (lf 2885804043) (lf 123155906297886) (lf 2885804043) (lf 2885804043)) (node (lf 1573036) (lf 101164599672846) (lf 1573036) (lf 1573036)) (lf 16980353229) (lf 3440925)) (node (node (lf 801725406134829203) (lf 136352864600136) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 5302198343) (lf 7010564482205951082538) (lf 5302198343) (lf 5302198343)) (lf 132506789388457) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 1144014369366392860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12322920480632667160590) (lf 62129856946281) (lf 14228414548)) (node (node (lf 1466419) (lf 1117009263874179124) (lf 1466419) (lf 1466419)) (lf 12544308438262509764628) (lf 136905641238713) (lf 1117009268907638868)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (node (lf 11363716797751741530132) (lf 9150593972437638709312) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1777753) (lf 1711436586065756268)) (node (node (lf 95117487743115) (lf 105564659515436) (lf 95117487743115) (lf 95117487743115)) (node (lf 1040447) (lf 101165002326036) (lf 1040447) (lf 1040447)) (lf 1925315) (lf 3408183)) (node (node (lf 12282159239) (lf 139652204838996) (lf 12282159239) (lf 12282159239)) (node (lf 128106595131529) (lf 130854635290686) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819) (lf 3187075)) (node (node (lf 57727112241189) (lf 1117015860944044060) (lf 57727112241189) (lf 57727112241189)) (lf 62128917192783) (lf 16577880243) (lf 109964249595932))) (node (node (node (lf 13221568645) (lf 7084369458605781860368) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 104462731952136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761883) (lf 14093884496544902529086)) (node (node (lf 87420906365067) (lf 15033172020) (lf 87420906365067) (lf 87420906365067)) (node (lf 175926223028280) (lf 91270471270436) (lf 175926223028280) (lf 175926223028280)) (lf 16443613413) (lf 3342661)) (node (node (lf 1288063580369010710) (lf 927828389891653660) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1679437) (lf 7231979461982978293816) (lf 1679437) (lf 1679437)) (lf 132507057627309) (lf 107212047613968)) (node (node (lf 1044936279962468516) (lf 7379562407478526738462) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 114912858316945) (lf 139104664461525) (lf 138551552344116))) (node (node (node (lf 7305658333200028598407) (lf 16643981340) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 136902151184553) (lf 97865930522636) (lf 136902151184553) (lf 136902151184553)) (lf 6510321693) (lf 3244301)) (node (node (lf 114908697059465) (lf 113262583201856) (lf 114908697059465) (lf 114908697059465)) (node (lf 117111747322053) (lf 97867675353126) (lf 117111747322053) (lf 117111747322053)) (lf 9076870068535266164902) (lf 3391829)) (node (node (lf 123158188507280) (lf 113254932578332) (lf 123158188507280) (lf 123158188507280)) (node (lf 130305886822541) (lf 129757942218856) (lf 130305886822541) (lf 130305886822541)) (lf 140203907735783) (lf 13087637548)) (node (node (lf 59926403915789) (lf 1116992771199516724) (lf 59926403915789) (lf 59926403915789)) (lf 132506252353681) (lf 16577880247) (lf 1144024269602144328))) (node (node (node (lf 11476770955) (lf 139648580960286) (lf 11476770955) (lf 11476770955)) (node (lf 16913006764) (lf 7674674275065304383502) (lf 16913006764) (lf 16913006764)) (lf 193520556802136) (lf 3359007)) (node (node (lf 46732801187861) (lf 116561923440716) (lf 46732801187861) (lf 46732801187861)) (node (lf 13490512007) (lf 104465013653546) (lf 13490512007) (lf 13490512007)) (lf 136905372803273) (lf 3490145)) (node (node (lf 1026915284316102818) (lf 1008911876090232860) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 131405532717255) (lf 1657386792662171728) (lf 15033172035)) (node (node (lf 133602945163411) (lf 1144050653250650164) (lf 133602945163411) (lf 133602945163411)) (lf 1098999269854716052) (lf 9187586568371679461560) (lf 1117015865977405536)))) (node (node (node (node (lf 1597579) (lf 138548129792016) (lf 1597579) (lf 1597579)) (node (lf 93696104730989123407855654) (lf 9372026958916594040896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510288969) (lf 1711436585663037532)) (node (node (lf 112711552868493) (lf 116559775957036) (lf 112711552868493) (lf 112711552868493)) (node (lf 69823216672799) (lf 6789203541226405904404) (lf 69823216672799) (lf 69823216672799)) (lf 1597603) (lf 3391803)) (node (node (lf 237595) (lf 139653010145376) (lf 237595) (lf 237595)) (node (lf 8560226109437932765320) (lf 1704016) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930637) (lf 3441021)) (node (node (lf 31338833158153) (lf 1144046255204073500) (lf 31338833158153) (lf 31338833158153)) (lf 62127843418185) (lf 66528306159669) (lf 123158389325852))) (node (node (node (lf 11074183301) (lf 10603446300) (lf 11074183301) (lf 11074183301)) (node (lf 31339772813353) (lf 114358336749576) (lf 31339772813353) (lf 31339772813353)) (lf 1558312547454107674) (lf 140204511772910)) (node (node (lf 711647915559436422) (lf 17046683700) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 21475369016) (lf 127554355527716) (lf 21475369016) (lf 21475369016)) (lf 16443547813) (lf 3490121)) (node (node (lf 10671579279) (lf 1116979577059786780) (lf 10671579279) (lf 10671579279)) (node (lf 59928551710733) (lf 129754720993336) (lf 59928551710733) (lf 59928551710733)) (lf 9298240007368016167116) (lf 918841536031588368)) (node (node (lf 1400875) (lf 9150512888952648220702) (lf 1400875) (lf 1400875)) (lf 132506252353743) (lf 1117027414004498644) (lf 918841539252813888))) (node (node (node (lf 110512261177481) (lf 94568603549726) (lf 110512261177481) (lf 110512261177481)) (node (lf 1116998273120780456) (lf 127552744914956) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 8389369933) (lf 3375377)) (node (node (lf 14026940553) (lf 136352327729216) (lf 14026940553) (lf 14026940553)) (node (lf 125908377247941) (lf 1359910) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642281) (lf 3539285)) (node (node (lf 352291) (lf 138546787024924) (lf 352291) (lf 352291)) (lf 8707800064226900869260) (lf 140203773452495) (lf 13087719478)) (node (node (lf 15906218149) (lf 954868679756480564) (lf 15906218149) (lf 15906218149)) (lf 8855446076609906933904) (lf 2039929) (lf 1080976073842098252))) (node (node (node (lf 11476885643) (lf 105564391079976) (lf 11476885643) (lf 11476885643)) (node (lf 4362592287) (lf 8781587005880947834894) (lf 4362592287) (lf 4362592287)) (lf 123709823844560) (lf 3490079)) (node (node (lf 14228299922) (lf 138552156323916) (lf 14228299922) (lf 14228299922)) (node (lf 8486430125394151096454) (lf 104465550524466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052579048063176) (lf 3309933)) (node (node (lf 3691323431) (lf 1144019866924613660) (lf 3691323431) (lf 3691323431)) (lf 936862535504150670) (lf 132507192107217) (lf 16644333688)) (node (node (lf 133052920774802) (lf 8265006136212335362102) (lf 133052920774802) (lf 133052920774802)) (lf 974937) (lf 8523849851) (lf 1135039060579942512))))) (node (node (node (node (node (lf 1106053) (lf 94567664025616) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 9150539923744552026166) (lf 64324987412517) (lf 64324987412517)) (lf 1540295949652901910) (lf 16980599027)) (node (node (lf 24740957921293) (lf 123156577386536) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362592287) (lf 9002749779680795328532) (lf 4362592287) (lf 4362592287)) (lf 1876163) (lf 3309875)) (node (node (lf 2080563207) (lf 136353267253326) (lf 2080563207) (lf 2080563207)) (node (lf 114912455614661) (lf 127555697705016) (lf 114912455614661) (lf 114912455614661)) (lf 7315742763) (lf 3482023)) (node (node (lf 1035927981128999074) (lf 1135019264605519900) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 44535523156041) (lf 1085498367919587536) (lf 17046986878))) (node (node (node (lf 2483101701) (lf 864770297587531792) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091751) (lf 8265096221399022469198) (lf 105015777091751) (lf 105015777091751)) (lf 16711885013) (lf 16980484317)) (node (node (lf 918828891648401540) (lf 139649520484396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 140200551833759) (lf 8560117993903508357140) (lf 140200551833759) (lf 140200551833759)) (lf 7315693637) (lf 3375425)) (node (node (lf 1279038238836817932) (lf 139654620758136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302231115) (lf 7010591508201761865778) (lf 5302231115) (lf 5302231115)) (lf 139104396091627) (lf 3383707)) (node (node (lf 92919941079177) (lf 1134993975837884446) (lf 92919941079177) (lf 92919941079177)) (lf 62128917192777) (lf 68727329169461) (lf 900827138461597726))) (node (node (node (lf 9597689991) (lf 12885426204) (lf 9597689991) (lf 9597689991)) (node (lf 35737953542185) (lf 93467883945996) (lf 35737953542185) (lf 35737953542185)) (lf 1663131) (lf 3162371)) (node (node (lf 927828394254614662) (lf 123157516910646) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 614467) (lf 9002812838871671652388) (lf 614467) (lf 614467)) (lf 16577798375) (lf 3490125)) (node (node (lf 12953313425) (lf 918826688060915740) (lf 12953313425) (lf 12953313425)) (node (lf 100344827939109294114947084) (lf 134153170223166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298240007367613317292) (lf 1335324)) (node (node (lf 1053936882281627786) (lf 9298275992726942973982) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 114912724066449) (lf 8121147447) (lf 918844288233209928))) (node (node (node (lf 900812294115631236) (lf 112160789856286) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1414197357364789274) (lf 81373390077966) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 16980386013) (lf 3326229)) (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (node (lf 8412670170696942895236) (lf 104465013653546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3490139)) (node (node (lf 1466531) (lf 1008906378532012060) (lf 1466531) (lf 1466531)) (lf 12322785372643846045710) (lf 1144046262788341966) (lf 13423370312)) (node (node (lf 7449436199) (lf 1135017065582231604) (lf 7449436199) (lf 7449436199)) (lf 12544308438262711230532) (lf 113643491687329514818043960) (lf 1008922875703066708)))) (node (node (node (node (lf 1597573) (lf 109960827043856) (lf 1597573) (lf 1597573)) (node (lf 64325255864341) (lf 9150539929242110165056) (lf 64325255864341) (lf 64325255864341)) (lf 2023623) (lf 1144052860663513322)) (node (node (lf 80999653353768227677749252) (lf 139649252048936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228309023) (lf 9002776801278559600660) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3424565)) (node (node (lf 12282159251) (lf 131955623329876) (lf 12282159251) (lf 12282159251)) (node (lf 128107132035269) (lf 114361960628286) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 3424633)) (node (node (lf 1384489) (lf 1117009263874179100) (lf 1384489) (lf 1384489)) (lf 53331750412361) (lf 7852679219) (lf 100066497314844))) (node (node (node (lf 9463472261) (lf 1143993478645252112) (lf 9463472261) (lf 9463472261)) (node (lf 7010591510958326464662) (lf 90169080578056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1117015867454554312) (lf 1720444884832141374)) (node (node (lf 5301739535) (lf 13690830900) (lf 5301739535) (lf 5301739535)) (node (lf 139650863194270) (lf 104463537258516) (lf 139650863194270) (lf 139650863194270)) (lf 16443580645) (lf 3506497)) (node (node (lf 1279072873654419468) (lf 864777994168942620) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13758980235) (lf 101167015591986) (lf 13758980235) (lf 13758980235)) (lf 132507057823917) (lf 3506559)) (node (node (lf 128104447385737) (lf 7600878300367170224158) (lf 128104447385737) (lf 128104447385737)) (lf 114912858317001) (lf 139104933028069) (lf 123156241842228))) (node (node (node (lf 13355835527) (lf 14227767324) (lf 13355835527) (lf 13355835527)) (node (lf 106115288719529) (lf 1146892) (lf 106115288719529) (lf 106115288719529)) (lf 6510321749) (lf 3326211)) (node (node (lf 9731956877) (lf 139650191573046) (lf 9731956877) (lf 9731956877)) (node (lf 1613893) (lf 104464611000356) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 3457359)) (node (node (lf 12886196368) (lf 100059182432284) (lf 12886196368) (lf 12886196368)) (node (lf 130306155323589) (lf 127557308317776) (lf 130306155323589) (lf 130306155323589)) (lf 7584211023) (lf 11275624488)) (node (node (lf 24741897609229) (lf 9298167911833444024360) (lf 24741897609229) (lf 24741897609229)) (lf 132506252353737) (lf 16712130791) (lf 1080973874818842696))) (node (node (node (lf 5033517067) (lf 131951999451166) (lf 5033517067) (lf 5033517067)) (node (lf 2064576) (lf 104463134605326) (lf 2064576) (lf 2064576)) (lf 1843297) (lf 3473693)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (node (lf 5302181895) (lf 97867943788586) (lf 5302181895) (lf 5302181895)) (lf 136904835899593) (lf 3408225)) (node (node (lf 95119098552453) (lf 900825483422728220) (lf 95119098552453) (lf 95119098552453)) (lf 131405666967755) (lf 62129722695761) (lf 14228676692)) (node (node (lf 3691421747) (lf 1117015860944044084) (lf 3691421747) (lf 3691421747)) (lf 134704470204565) (lf 1121531563521933528) (lf 1135023667417153620)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (node (lf 1499191) (lf 9298167925027583557696) (lf 1499191) (lf 1499191)) (lf 6510288981) (lf 1711436586065756252)) (node (node (lf 112709673787531) (lf 109962706092076) (lf 112709673787531) (lf 112709673787531)) (node (lf 8523341855) (lf 104463537258516) (lf 8523341855) (lf 8523341855)) (lf 1925283) (lf 3424567)) (node (node (lf 819742003734659206) (lf 131956428636256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 128107668971721) (lf 134153170223166) (lf 128107668971721) (lf 128107668971721)) (lf 16040943787) (lf 3375485)) (node (node (lf 31338833174537) (lf 1135030259721961500) (lf 31338833174537) (lf 31338833174537)) (lf 53331750412305) (lf 16846315699) (lf 112163272884252))) (node (node (node (lf 10000375941) (lf 7379562399781945344016) (lf 10000375941) (lf 10000375941)) (node (lf 9076653868811560468630) (lf 127552476479496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1007691) (lf 140204578889967)) (node (node (lf 87420906365063) (lf 16107044916) (lf 87420906365063) (lf 87420906365063)) (node (lf 175926223028280) (lf 93469494558756) (lf 175926223028280) (lf 175926223028280)) (lf 15906676933) (lf 3408201)) (node (node (lf 1288063580369010702) (lf 954849988058529820) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 44535388921925) (lf 104465953177656) (lf 44535388921925) (lf 44535388921925)) (lf 139104127590573) (lf 878288798419763216)) (node (node (lf 1044928033423917192) (lf 7822284265248361283614) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123709085573321) (lf 9298276040563618513108) (lf 900827140072210486))) (node (node (node (lf 40134926016521) (lf 16912449564) (lf 40134926016521) (lf 40134926016521)) (node (lf 105565532897448) (lf 101164465455116) (lf 105565532897448) (lf 105565532897448)) (lf 6241820749) (lf 3260685)) (node (node (lf 14026940559) (lf 116561118134336) (lf 14026940559) (lf 14026940559)) (node (lf 125907840344261) (lf 101166210285606) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3424597)) (node (node (lf 15033958544) (lf 123151745187868) (lf 15033958544) (lf 15033958544)) (node (lf 130306960629901) (lf 130857453863016) (lf 130306960629901) (lf 130306960629901)) (lf 132507192058063) (lf 1335348)) (node (node (lf 11611234469) (lf 1135007169977434164) (lf 11611234469) (lf 11611234469)) (lf 8855446076609906966728) (lf 17114783975) (lf 927853686511222860))) (node (node (node (lf 13624254603) (lf 94569274638376) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 8560117990604973473806) (lf 1564735) (lf 1564735)) (lf 193520556802128) (lf 3408159)) (node (node (lf 10182981059645083369476) (lf 123158993305676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15503843527) (lf 8781587021274110623786) (lf 15503843527) (lf 15503843527)) (lf 136905372803241) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 1080969471201902620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 131405532717199) (lf 1657386792662138960) (lf 15033983072)) (node (node (lf 100067571941522) (lf 1144052852273938484) (lf 100067571941522) (lf 100067571941522)) (lf 1098997070629994644) (lf 1121531562716496056) (lf 1135030264486920288)))) (node (node (node (node (lf 1335443) (lf 139647641436176) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855638) (lf 9298276011418640646208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8120967257) (lf 16980599029)) (node (node (lf 774698310208405636) (lf 123156845821996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8523341855) (lf 7010564470111323176980) (lf 8523341855) (lf 8523341855)) (lf 8929278100447367282850) (lf 3440955)) (node (node (lf 253979) (lf 136355548954736) (lf 253979) (lf 253979)) (node (lf 8560262138234951729288) (lf 1900648) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930605) (lf 3473789)) (node (node (lf 57728185999397) (lf 1135043453861691420) (lf 57728185999397) (lf 57728185999397)) (lf 44535388905489) (lf 68727597867109) (lf 131954482479132))) (node (node (node (lf 13221666949) (lf 11274616860) (lf 13221666949) (lf 13221666949)) (node (lf 66524279136309) (lf 81373255860236) (lf 66524279136309) (lf 66524279136309)) (lf 1810635) (lf 140204511772862)) (node (node (lf 7600770206283894702214) (lf 105565330604086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953575609) (lf 134151425392676) (lf 12953575609) (lf 12953575609)) (lf 15369543845) (lf 3342667)) (node (node (lf 12819095707) (lf 1134993975837704220) (lf 12819095707) (lf 12819095707)) (node (lf 44535388872717) (lf 134152767569976) (lf 44535388872717) (lf 44535388872717)) (lf 9298240007368016167084) (lf 1008913528579162128)) (node (node (lf 368683) (lf 8265096195010743402526) (lf 368683) (lf 368683)) (lf 123709085573265) (lf 1135041812513980628) (lf 1008913531800387648))) (node (node (node (lf 756683911430455428) (lf 10603626526) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 136352328261800) (lf 129751768203276) (lf 136352328261800) (lf 136352328261800)) (lf 6241755165) (lf 3457297)) (node (node (lf 936828446616682632) (lf 138551351017536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 125907840311429) (lf 7010564480006927826982) (lf 125907840311429) (lf 125907840311429)) (lf 136905372803303) (lf 3359063)) (node (node (lf 417827) (lf 864791188308672540) (lf 417827) (lf 417827)) (lf 8707854109071898132620) (lf 9372026984762366017742) (lf 12885426211)) (node (node (lf 15906218125) (lf 1080969471201902644) (lf 15906218125) (lf 15906218125)) (lf 8855446076609772716176) (lf 66528306077753) (lf 1117004870861127756))) (node (node (node (lf 13624500363) (lf 109962437656616) (lf 13624500363) (lf 13624500363)) (node (lf 8523358271) (lf 9002947934765865107470) (lf 8523358271) (lf 8523358271)) (lf 106994141370981130044981282) (lf 3522847)) (node (node (lf 116558232961156) (lf 139651667968076) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535120437257) (lf 134152364916786) (lf 44535120437257) (lf 44535120437257)) (lf 9150666052579048063144) (lf 3342701)) (node (node (lf 88859811120682653817520134) (lf 927851479636181020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1071971074416656526) (lf 132507192074449) (lf 16644595832)) (node (node (lf 31339638579237) (lf 9150449851752004452406) (lf 31339638579237) (lf 31339638579237)) (lf 729111) (lf 1024123) (lf 1135043458626453624))))) (node (node (node (node (node (lf 1138821) (lf 9664102416) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 9150593966940080570422) (lf 64324987412501) (lf 64324987412501)) (lf 1777863) (lf 16980599019)) (node (node (lf 42333143965709) (lf 131952670539816) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523358271) (lf 90169885884436) (lf 8523358271) (lf 8523358271)) (lf 1876131) (lf 3326259)) (node (node (lf 3691241495) (lf 138552290541646) (lf 3691241495) (lf 3691241495)) (node (lf 128106595147973) (lf 129754720993336) (lf 128106595147973) (lf 128106595147973)) (lf 7181262891) (lf 3506545)) (node (node (lf 1035920284480454790) (lf 954876376337989660) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 53331750412365) (lf 132507124990160) (lf 17046683715))) (node (node (node (lf 1409392645) (lf 927820693310242832) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091735) (lf 9371954912317672259668) (lf 105015777091735) (lf 105015777091735)) (lf 15101272265) (lf 1139548161054703836)) (node (node (lf 1171471) (lf 12214255668) (lf 1171471) (lf 1171471)) (node (lf 105565935550622) (lf 9002839851673342902292) (lf 105565935550622) (lf 105565935550622)) (lf 7315693605) (lf 3408193)) (node (node (lf 1279072873654468628) (lf 139654889193596) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99740291179273090748661770) (lf 8560118010396182773810) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 139104127639725) (lf 3408255)) (node (node (lf 128104447402149) (lf 7084369466302363254814) (lf 128104447402149) (lf 128104447402149)) (lf 53331750363153) (lf 139104933028083) (lf 1116999921515298860))) (node (node (node (lf 10134560903) (lf 13422362652) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023605) (lf 93467883945996) (lf 66524816023605) (lf 66524816023605)) (lf 2056347) (lf 3252619)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (node (lf 1614019) (lf 97867541135396) (lf 1614019) (lf 1614019)) (lf 15638257863) (lf 3359055)) (node (node (lf 15100797073) (lf 954855485616750620) (lf 15100797073) (lf 15100797073)) (node (lf 114912724082829) (lf 114362363281476) (lf 114912724082829) (lf 114912724082829)) (lf 1957999) (lf 1597468)) (node (node (lf 1053936882281627786) (lf 1008898681950601256) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 132506252353741) (lf 8523800631) (lf 927851487487967304))) (node (node (node (lf 1006739467) (lf 113260301500446) (lf 1006739467) (lf 1006739467)) (node (lf 1414197357364723738) (lf 7674593210272011567118) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 14832804045) (lf 3375389)) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172895966150788) (lf 1392682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803301) (lf 3539291)) (node (node (lf 1351717) (lf 1116992771199516700) (lf 1351717) (lf 1351717)) (lf 12322920481182758551566) (lf 1144045712696983758) (lf 13691805772)) (node (node (lf 7449600043) (lf 1135020364117164084) (lf 7449600043) (lf 7449600043)) (lf 12544200349672429617172) (lf 13872496543862660726840) (lf 1008922877850550356)))) (node (node (node (node (lf 1138823) (lf 112159850332176) (lf 1138823) (lf 1138823)) (node (lf 64324987297813) (lf 9298113881832055013440) (lf 64324987297813) (lf 64324987297813)) (lf 2023575) (lf 2072701)) (node (node (lf 81000834017446539126980612) (lf 11543150636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8523341879) (lf 93468420816916) (lf 8523341879) (lf 8523341879)) (lf 1892515) (lf 3522869)) (node (node (lf 10671546503) (lf 136353669906516) (lf 10671546503) (lf 10671546503)) (node (lf 114912455598217) (lf 127556100358206) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 3449251)) (node (node (lf 31338833174565) (lf 1135023662652096540) (lf 31338833174565) (lf 31338833174565)) (lf 62127843434569) (lf 16846332147) (lf 107214597963804))) (node (node (node (lf 10000343173) (lf 9150296708473952649232) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 91268592222216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 1720444884832075838)) (node (node (lf 2080497671) (lf 13825065012) (lf 2080497671) (lf 2080497671)) (node (lf 1581121) (lf 127553281785876) (lf 1581121) (lf 1581121)) (lf 15638241477) (lf 3522881)) (node (node (lf 1302559) (lf 900806791724777500) (lf 1302559) (lf 1302559)) (node (lf 15772278987) (lf 104465550524466) (lf 15772278987) (lf 15772278987)) (lf 139104396091597) (lf 3539327)) (node (node (lf 128105521160329) (lf 9297978755151535980574) (lf 128105521160329) (lf 128105521160329)) (lf 123709085573325) (lf 139104933028053) (lf 123158389325876))) (node (node (node (lf 11208417415) (lf 15033171996) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184567) (lf 6789203536828359393292) (lf 136902151184567) (lf 136902151184567)) (lf 6510321741) (lf 3350935)) (node (node (lf 114908697059469) (lf 109964048269376) (lf 114908697059469) (lf 114908697059469)) (node (lf 46734412161093) (lf 129753378816036) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927) (lf 3490127)) (node (node (lf 15033680016) (lf 109955995041820) (lf 15033680016) (lf 15033680016)) (node (lf 130306155323533) (lf 129756331606096) (lf 130306155323533) (lf 130306155323533)) (lf 8523735119) (lf 13087604776)) (node (node (lf 59926403964965) (lf 954863182198259764) (lf 59926403964965) (lf 59926403964965)) (lf 123709085524113) (lf 16712130743) (lf 1117002671837872200))) (node (node (node (lf 9597722763) (lf 136350046027806) (lf 9597722763) (lf 9597722763)) (node (lf 16913006764) (lf 1163278) (lf 16913006764) (lf 16913006764)) (lf 1585320401323098192) (lf 3490077)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (node (lf 13893181639) (lf 101166478721066) (lf 13893181639) (lf 13893181639)) (lf 136904835899561) (lf 3440993)) (node (node (lf 125905692598437) (lf 927847081589604380) (lf 125905692598437) (lf 125905692598437)) (lf 131405666967751) (lf 13577312605488510992464) (lf 15033172003)) (node (node (lf 3691405331) (lf 1135039055815114804) (lf 3691405331) (lf 3691405331)) (lf 1098999269854716100) (lf 1121531563521933496) (lf 1144030866671910996)))) (node (node (node (node (lf 1204363) (lf 131951059927056) (lf 1204363) (lf 1204363)) (node (lf 34638441930803) (lf 9371954901322555981888) (lf 34638441930803) (lf 34638441930803)) (lf 5973385289) (lf 1711436586065690716)) (node (node (lf 95117487743109) (lf 112161729380396) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228309023) (lf 134150351650836) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3506487)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443769540) (lf 1556542) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187) (lf 3391869)) (node (node (lf 57728185999399) (lf 1144037459110920220) (lf 57728185999399) (lf 57728185999399)) (lf 62127843434513) (lf 1126035163149394098) (lf 116559171977244))) (node (node (node (lf 11074117765) (lf 8855301925681393827856) (lf 11074117765) (lf 11074117765)) (node (lf 1515577) (lf 1114120) (lf 1515577) (lf 1515577)) (lf 614427) (lf 140204578889919)) (node (node (lf 113809185431687) (lf 16643981364) (lf 113809185431687) (lf 113809185431687)) (node (lf 21475369022) (lf 97867541135396) (lf 21475369022) (lf 21475369022)) (lf 15906676901) (lf 3424585)) (node (node (lf 1288063580368977934) (lf 1008893184392282140) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 44535388921869) (lf 107764488110136) (lf 44535388921869) (lf 44535388921869)) (lf 130307497500845) (lf 878301992559493136)) (node (node (lf 1044936279962468488) (lf 8855301933377975222302) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 132505178595529) (lf 1135043461982863588) (lf 954870335600754742))) (node (node (node (lf 92918464454791) (lf 17046683676) (lf 92918464454791) (lf 92918464454791)) (node (lf 1116998273120780456) (lf 104463000387596) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 8389369941) (lf 3293453)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (node (lf 112713432342661) (lf 104464745218086) (lf 112713432342661) (lf 112713432342661)) (lf 66528037642343) (lf 3473749)) (node (node (lf 303139) (lf 131948911951900) (lf 303139) (lf 303139)) (node (lf 8707854109071898132676) (lf 134155988795496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735759) (lf 1597492)) (node (node (lf 11611234445) (lf 918839882200645684) (lf 11611234445) (lf 11611234445)) (lf 8855378520966094717072) (lf 17114783927) (lf 954875284275494988))) (node (node (node (lf 11476787339) (lf 11274715176) (lf 11476787339) (lf 11476787339)) (node (lf 4362592311) (lf 7674701296663068655630) (lf 4362592311) (lf 4362592311)) (lf 193520556769360) (lf 3440927)) (node (node (lf 10000416900) (lf 131955086458956) (lf 10000416900) (lf 10000416900)) (node (lf 13893165191) (lf 129753781469226) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3539297)) (node (node (lf 1026913085091496068) (lf 1116998268757737500) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 131405532684431) (lf 1657386792527921232) (lf 16107462768)) (node (node (lf 133053122240674) (lf 7379562420672666271798) (lf 133053122240674) (lf 133053122240674)) (lf 1098999269653250196) (lf 1121530463204868280) (lf 1144037463741677664)))) (node (node (node (node (lf 1597587) (lf 711647907975233552) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407757334) (lf 9371864833728054919240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8120901705) (lf 16980599021)) (node (node (lf 918813498284261508) (lf 131952938975276) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106115691372703) (lf 9002812830075578630164) (lf 106115691372703) (lf 106115691372703)) (lf 1876069) (lf 3506491)) (node (node (lf 10671579283) (lf 138554572243056) (lf 10671579283) (lf 10671579283)) (node (lf 8560262142083443769480) (lf 1933420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68726792233005) (lf 3506557)) (node (node (lf 57727112224777) (lf 1144052852273938460) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192781) (lf 68727597867093) (lf 138551552344092))) (node (node (node (lf 13221798021) (lf 11543085084) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558569) (lf 90169349013516) (lf 35737953558569) (lf 35737953558569)) (lf 2056413) (lf 140204511707326)) (node (node (lf 927820697673220230) (lf 109963377180726) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1581247) (lf 1343524) (lf 1581247) (lf 1581247)) (lf 9003074085041038983332) (lf 3375437)) (node (node (lf 12819095703) (lf 1144001175226662940) (lf 12819095703) (lf 12819095703)) (node (lf 59928820162573) (lf 107764890763326) (lf 59928820162573) (lf 59928820162573)) (lf 8855504637150434525356) (lf 1116999919636250640)) (node (node (lf 876587) (lf 9150539910550412492830) (lf 876587) (lf 876587)) (lf 132505178595473) (lf 1135043461982748884) (lf 1080971125838446656))) (node (node (node (lf 900799099506311300) (lf 100066161770526) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228276267) (lf 134149814779916) (lf 4228276267) (lf 4228276267)) (lf 8389369885) (lf 3522833)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (node (lf 8412670172896167502018) (lf 8781587019075087368230) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132506789404841) (lf 3424599)) (node (node (lf 1351843) (lf 900819985864507420) (lf 1351843) (lf 1351843)) (lf 8707854107422429315212) (lf 1144046262788374758) (lf 12886237248)) (node (node (lf 1062944631225090188) (lf 1116998268757737524) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1744981) (lf 13872496543863466164312) (lf 1144026468625399884))) (node (node (node (lf 7453250302387237781643) (lf 112161460944936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592311) (lf 90169885884436) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3178789)) (node (node (lf 116558232961156) (lf 116562057658446) (lf 116558232961156) (lf 116558232961156)) (node (lf 99135754527527676485877828) (lf 1458226) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 100616656707719) (lf 954873077803057180) (lf 100616656707719) (lf 100616656707719)) (lf 1071971074416623758) (lf 132507057856721) (lf 16912769148)) (node (node (lf 31339638579221) (lf 9150485880549023481910) (lf 31339638579221) (lf 31339638579221)) (lf 974919) (lf 1040507) (lf 9663905808))))) (node (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 31339638464533) (lf 9150512907644345892928) (lf 31339638464533) (lf 31339638464533)) (lf 2023641) (lf 17114816755)) (node (node (lf 42333143932933) (lf 136350717116456) (lf 42333143932933) (lf 42333143932933)) (node (lf 69823350956063) (lf 91269397528596) (lf 69823350956063) (lf 69823350956063)) (lf 1925351) (lf 3375413)) (node (node (lf 3691175943) (lf 139651802185806) (lf 3691175943) (lf 3691175943)) (node (lf 128107132035271) (lf 134152767569976) (lf 128107132035271) (lf 128107132035271)) (lf 16040960235) (lf 3375481)) (node (node (lf 8486322021408760414342) (lf 1080977167783411740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62127843434573) (lf 132507124957392) (lf 17047249022))) (node (node (node (lf 4630618117) (lf 1080943082922541072) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 9298276022413756923988) (lf 101717107859607) (lf 101717107859607)) (lf 16711950553) (lf 2089087)) (node (node (lf 2080514063) (lf 12885426228) (lf 2080514063) (lf 2080514063)) (node (lf 139650863194294) (lf 101165002326036) (lf 139650863194294) (lf 139650863194294)) (lf 6778560549) (lf 3440961)) (node (node (lf 1279072873654468620) (lf 86864908501020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893214411) (lf 8781478939281100046386) (lf 13893214411) (lf 13893214411)) (lf 130307900154029) (lf 3441023)) (node (node (lf 101716168319113) (lf 7379517371482252951582) (lf 101716168319113) (lf 101716168319113)) (lf 62127843385361) (lf 136905641320661) (lf 116559171977268))) (node (node (node (lf 11208302727) (lf 13690830876) (lf 11208302727) (lf 11208302727)) (node (lf 66524279119913) (lf 101164465455116) (lf 66524279119913) (lf 66524279119913)) (lf 137453719077018) (lf 3293443)) (node (node (lf 1225023080250851340) (lf 136351656640566) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1630403) (lf 9002839860469435924516) (lf 1630403) (lf 1630403)) (lf 15638257831) (lf 3408207)) (node (node (lf 15101075615) (lf 1080956277062172700) (lf 15101075615) (lf 15101075615)) (node (lf 130305886871749) (lf 127556503011396) (lf 130305886871749) (lf 130305886871749)) (lf 69826572574799) (lf 10940039198)) (node (node (lf 128654337392778) (lf 8264961092519480180776) (lf 128654337392778) (lf 128654337392778)) (lf 123709085556881) (lf 16712130803) (lf 954873085252239432))) (node (node (node (lf 2885787659) (lf 116558836432926) (lf 2885787659) (lf 2885787659)) (node (lf 16980123821) (lf 7674611224670521081870) (lf 16980123821) (lf 16980123821)) (lf 16980353237) (lf 3391773)) (node (node (lf 12013756563) (lf 131954818023496) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 6789203553321033809962) (lf 1630279) (lf 1630279)) (lf 132506789388489) (lf 3318163)) (node (node (lf 29140078370853) (lf 1135007169977434140) (lf 29140078370853) (lf 29140078370853)) (lf 12322920481182758518798) (lf 1974385) (lf 13826023502)) (node (node (lf 7449436175) (lf 1008922871206674484) (lf 7449436175) (lf 7449436175)) (lf 12544308438262711230484) (lf 13872496542763149099064) (lf 1080980471888609364)))) (node (node (node (node (lf 1204359) (lf 113259361976336) (lf 1204359) (lf 1204359)) (node (lf 11363716797751741530148) (lf 9371900858127027437632) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 135254427353238) (lf 14020088513050675347548)) (node (node (lf 81000834017453136196747268) (lf 100067101294636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 516127) (lf 97866467393556) (lf 516127) (lf 516127)) (lf 1990891) (lf 3359031)) (node (node (lf 12282224791) (lf 138552693194836) (lf 12282224791) (lf 12282224791)) (node (lf 128107668906181) (lf 129755123646526) (lf 128107668906181) (lf 128107668906181)) (lf 16846282987) (lf 3506553)) (node (node (lf 22542605918217) (lf 1080987063388209180) (lf 22542605918217) (lf 22542605918217)) (lf 44535523123217) (lf 16443662515) (lf 107215269134364))) (node (node (node (lf 11074084997) (lf 864770297587728400) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925142) (lf 101164197019656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1007709) (lf 1720444884563640382)) (node (node (lf 5301854223) (lf 14227767348) (lf 5301854223) (lf 5301854223)) (node (lf 175926223028280) (lf 134150351650836) (lf 175926223028280) (lf 175926223028280)) (lf 15638241445) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 918821190502694940) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8634004080183119200394) (lf 134152364916786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104396091565) (lf 13087408144)) (node (node (lf 828755251310133384) (lf 9371765731446508404766) (lf 828755251310133384) (lf 828755251310133384)) (lf 132505178595533) (lf 136905641205973) (lf 136352529055796))) (node (node (node (lf 13356032135) (lf 16107044892) (lf 13356032135) (lf 13356032135)) (node (lf 136901614297257) (lf 7010564465713276665868) (lf 136901614297257) (lf 136901614297257)) (lf 8389402717) (lf 3514795)) (node (node (lf 9731956873) (lf 112163071557696) (lf 9731956873) (lf 9731956873)) (node (lf 97926681115941660810297348) (lf 134151425392676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15503777959) (lf 3539279)) (node (node (lf 15033958558) (lf 112155286732828) (lf 15033958558) (lf 15033958558)) (node (lf 130306960629957) (lf 130855843250256) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735787) (lf 11544059948)) (node (node (lf 59926403964941) (lf 1008906378532012084) (lf 59926403964941) (lf 59926403964941)) (lf 132505178546321) (lf 17114783987) (lf 1135017070347386952))) (node (node (node (lf 10403029131) (lf 138549069316126) (lf 10403029131) (lf 10403029131)) (node (lf 2064556) (lf 6789203537927871021070) (lf 2064556) (lf 2064556)) (lf 1585320401323098192) (lf 3522845)) (node (node (lf 46731190509573) (lf 113263388508236) (lf 46731190509573) (lf 46731190509573)) (node (lf 15503794375) (lf 9002866885365735079978) (lf 15503794375) (lf 15503794375)) (lf 128108474212521) (lf 3473761)) (node (node (lf 774711505958748292) (lf 954868679756480540) (lf 774711505958748292) (lf 774711505958748292)) (lf 131405666967695) (lf 13577312605488510992464) (lf 15033720928)) (node (node (lf 92487031301390908245950482) (lf 1135043453861691444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 990910679573102740) (lf 1121531563521802424) (lf 1080987068958376032)))) (node (node (node (node (lf 1335435) (lf 136349106503696) (lf 1335435) (lf 1335435)) (node (lf 93694038668630720082395158) (lf 9150666030031676768320) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8120901717) (lf 14020088513050675347548)) (node (node (lf 112709673787525) (lf 113261241024556) (lf 112709673787525) (lf 112709673787525)) (node (lf 8523341879) (lf 1212436) (lf 8523341879) (lf 8523341879)) (lf 1990819) (lf 3359035)) (node (node (lf 2080612379) (lf 138553498501216) (lf 2080612379) (lf 2080612379)) (node (lf 7969930299079227113608) (lf 1605700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3416479)) (node (node (lf 57727112241161) (lf 1117024657037197340) (lf 57727112241161) (lf 57727112241161)) (lf 53331750395977) (lf 2007157) (lf 116561319460892))) (node (node (node (lf 13221601413) (lf 9150449830861283524624) (lf 13221601413) (lf 13221601413)) (node (lf 35737953558581) (lf 9002866866674037407752) (lf 35737953558581) (lf 35737953558581)) (lf 1007643) (lf 140204578824383)) (node (node (lf 113810124972175) (lf 16912449588) (lf 113810124972175) (lf 113810124972175)) (node (lf 175926223028280) (lf 101166076067876) (lf 175926223028280) (lf 175926223028280)) (lf 16443547845) (lf 3457353)) (node (node (lf 10551816850382935736334) (lf 1080950779503951900) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 42336231399437) (lf 127555697705016) (lf 42336231399437) (lf 42336231399437)) (lf 139104127393965) (lf 878307490117713936)) (node (node (lf 1044936279962452104) (lf 9150485867354883948574) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 114912858284177) (lf 1135043461982863572) (lf 1144021519950659638))) (node (node (node (lf 92918464454789) (lf 92369580261406) (lf 92918464454789) (lf 92918464454789)) (node (lf 136352328261814) (lf 114358605185036) (lf 136352328261814) (lf 136352328261814)) (lf 6241820701) (lf 3326221)) (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (node (lf 125908377215173) (lf 127554489745446) (lf 125908377215173) (lf 125908377215173)) (lf 66528037642313) (lf 3490133)) (node (node (lf 319523) (lf 136347495333916) (lf 319523) (lf 319523)) (lf 8117504253868195217548) (lf 140203773485263) (lf 12215148598)) (node (node (lf 11611185293) (lf 927847081589604404) (lf 11611185293) (lf 11611185293)) (lf 8855446076609906966672) (lf 16577781943) (lf 1008918479804039244))) (node (node (node (lf 13624270987) (lf 100066832859176) (lf 13624270987) (lf 13624270987)) (node (lf 532543) (lf 8781505941087655018510) (lf 532543) (lf 532543)) (lf 15101272273) (lf 3473695)) (node (node (lf 116558232961156) (lf 136353133035596) (lf 116558232961156) (lf 116558232961156)) (node (lf 15503777927) (lf 101167015591986) (lf 15503777927) (lf 15503777927)) (lf 136904835670185) (lf 3309923)) (node (node (lf 1026915284114751620) (lf 1135012667535654940) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1071971074416656582) (lf 132507192107241) (lf 16107724912)) (node (node (lf 1089971177395601554) (lf 7600923349557583544374) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 729159) (lf 2056315) (lf 1117024662070427760)))) (node (node (node (node (lf 7158066364012550996100) (lf 79168327090192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091763) (lf 8265096218100487585864) (lf 105015777091763) (lf 105015777091763)) (lf 15101272277) (lf 16980549869)) (node (node (lf 918828891648401546) (lf 136350985551916) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 140200686117047) (lf 97866467393556) (lf 140200686117047) (lf 140200686117047)) (lf 7852597349) (lf 3522875)) (node (node (lf 10671579275) (lf 139654083887216) (lf 10671579275) (lf 10671579275)) (node (lf 8560262142083443753096) (lf 1949806) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 110016382146554406048989228) (lf 3539325)) (node (node (lf 57728185999369) (lf 954849988058710046) (lf 57728185999369) (lf 57728185999369)) (lf 53331750395921) (lf 68727597867061) (lf 139651063988252))) (node (node (node (lf 1006706695) (lf 426012) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023607) (lf 90169349013516) (lf 66524816023607) (lf 66524816023607)) (lf 1810587) (lf 140204243271870)) (node (node (lf 927828394321764490) (lf 112162400469046) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1581241) (lf 6789203550022498926628) (lf 1581241) (lf 1581241)) (lf 7047274535) (lf 3391821)) (node (node (lf 12819095695) (lf 864783491727163420) (lf 12819095695) (lf 12819095695)) (node (lf 59928551661581) (lf 8781587032269226901566) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368015970476) (lf 1135014318145765392)) (node (node (lf 94569476931722) (lf 9298113863140357341214) (lf 94569476931722) (lf 94569476931722)) (lf 123709085556937) (lf 2023543) (lf 1116999922857476160))) (node (node (node (lf 900812293645844612) (lf 105563719991326) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1414164371210584090) (lf 6789068429939049660430) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 15101305045) (lf 3277077)) (node (node (lf 3422724115) (lf 112163608428616) (lf 3422724115) (lf 3422724115)) (node (lf 7822338331541218279556) (lf 97867943788586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835915977) (lf 3359067)) (node (node (lf 1368227) (lf 918834384642424860) (lf 1368227) (lf 1368227)) (lf 8707854109071898083468) (lf 1080995317913796814) (lf 12885450816)) (node (node (lf 4228210727) (lf 1135012667535654964) (lf 4228210727) (lf 4228210727)) (lf 51132995510293) (lf 13872496543863466164280) (lf 954876381639639118))) (node (node (node (lf 1155085) (lf 113260972589096) (lf 1155085) (lf 1155085)) (node (lf 35738356211743) (lf 6567779561946705330196) (lf 35738356211743) (lf 35738356211743)) (lf 1925349) (lf 3326245)) (node (node (lf 14228299908) (lf 123159127523406) (lf 14228299908) (lf 14228299908)) (node (lf 99135754527527676485877768) (lf 104465953177656) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150666052579047833768) (lf 3375473)) (node (node (lf 127005875314855) (lf 1144024264971190300) (lf 127005875314855) (lf 127005875314855)) (lf 1071970524325265550) (lf 1085498367919587536) (lf 16913031292)) (node (node (lf 64325255864371) (lf 9298059833138968330294) (lf 64325255864371) (lf 64325255864371)) (lf 581655) (lf 1007723) (lf 86871082516496))))))
set_option maxRecDepth 524288 in
private def p22933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad265ecb69194e32ee5fe86a4997317f465bc29316e9325664a85e0996b1c8c3908cb09967167c5f34cb1852218aa657c327088d317613b8c5c98f3113c2fc8c78995b19940934cab81e2115c2d08bec845b1c5c384422b845610341164ca98cda1bcc38e4ca78bf632962cf861296eb2dd40984ca38baa320a650c59d07cd327e2e0827b181932762e0827b0bfa18ac64dcbd3056932660758062992f16746164c95971a1c22649c5c117f12f9e20d844f17cd086e10d8c9184c61a44647c7170d31323616683e28d1f1c8c34746db8e461b6c2014c8b8b9e174c24d4c898796321e21284788d5b1abc3564c858e521b2e38186ca9907180431d4c1185323042640c29500e52d962e1823b16c931fe20d8c7d88a211c263dc5c30bfa0a3463cc62b18ef306c2384c75847e106c22884710de21bcc3558c7384ea0aca638c1eb16e131be20e84d70bc931b614d8c0688db10641d1846c875702dc1d5437d877a0df2635c461078a11e2634c4e50a46126a62dc5c518b5148e29186050c49308e2578170976f045c2fc8293024a2edc6114c67976e1c82608c5f9182201ca632c419074a11ba631c46707e130d635186ab0e461bcc33886f1186a04c2630c5490ae5317e13d8c5c8cf71abc33d4c5d8de21bcc35582b498b70a5c31546938e1a1a4a62cc5cb0b8e126a608cb7318212f565ea813098af1c5c38a861498ab17e46284c538bfa31461408c0b18292f4e5e98720989f15541bb4c27984e19c2626c6090c0e126a625c03301ea00540504c498c0e1652623c0b706f1311623283f098870b441f64c418d5619e40994c3f8de61bc261ec0e503e5018e08c812480c30184001806297cb13945f24c3b8ce21c8c61cc6a3056930de0538134986b0fec2384c338b9216942d58601185530c62f984ab0b7530be37587170e2a30b62fd8612985718e4614c54f0aa2126a613c7230dd1309623886e90e46308e338872117dd2fc622e8bf098432d7c1598c1f8de21bcc3554c1d885213c42f94c1b8dd230663918720982f13c42c44c158b8a0a043154c138dd22d7a608c5c5053218aa5f8c28717e1303e2788586981b18ac605c7210e46302635182b2980f15243164c05889e2f3c5fc871507f21c5c37584709807046c2fd810503d60a2c13186990e2e19cc0984b2d85122cb2600c5c505022fe25ffc2ed06392ff638b871497f709e408d81308da31c6436983e68d671b4438b86b28da71c343694b8f88260f9c5c78b5e97f317e45e78bf78c562fd638a8bf38e2e1c925f8c5f9179e1c5438b86730e4a2fbe5c2813097db0f9c5f5c6d30e1a19a40924be9898218e25f3c61308e22e1e5c3871497cb172426d849b0c12153c31c4be38b5e2e4c24d4be18b4a16ac24d46798de619e25efc5cd0bdd2f765c4812497b71c5c3334bd9881a17ba387c6f10de61c3a5ebc27f16c22f56159867117a71c8c3514bd18b9218ea5e7c5f90c252f3608b8b61179704945e4c671176f1c8c3324b97884617ba0b4c02902d1133e23282d107dd133626784cd081d0d4e2ea863a84ab057c2678bb68453057c12a8229081e133c1a9425582be060c12a85cb172d124e247849301ce07e20eac0330141071625b83eb0b79028e0b0807103aa071204fc09f000a028a5d8c16317612f1e25b85b4973f10142038b9e978b13042ae4bc3827e0a925e0c45f07e117c62e6842909ee17c21a9c04f03090d261a48353088d2efe0728bbd806603d25ddc421081d2ee601d83eb01f92ede0278186972f133c20745f580762e5a2f6c5ed080e17d25dac5070a752eb6247855c8c87190c0004b5b8c46187403742e5858a0d44172434f82ba2d6a1a3c34f068e111a37dc2c505c91be6027840e8d03130427e448780920612006c1810306003424381c68c9b05745d646458c9a1bea285c15d007a12ec0ba43758c8a1a02025c2c700960dd426482f88a13142428584468cc30444118454382ba150a32ac2c5007a12ec1704649858a00f425d82e286bf03cc324866086b30d7c21d8358811f148404786f90dce19525d9c51500f607125d8c0e5175f163c0fc4bad8972163c0fc800702ed150e0f981f5000e12040bb453f8a7e11fc2a14bab8cb22ea63918670974f130427c4ba589661892060c4030cea1c3436e40bf817e00340604ba3849208fc43b4ba1856e1c2c38686a6973f11dc31c844106ed1ade38186b68a03004c00184b705c513fe280847d09fd2e7620f840e97370eb4187c32706f10c161878305081d15ae581856b16092e665c9855a863f2db40a0811f003d0c6618f840506312e5e16283eb096e0b925cac0a717212e4e288850f088d0cb619684470a1e0dfa5c8c0ab10c92e3e3758b8d8e2e1b425c5c6d30e1a19a25c4c667170f1c5c37546cd86460d0231ac40f0c6a111a327c64f0d992e16200862a87570bb419383ab06f12e0e176837c97030efc5bfc46108f12df6193835496f7164c0fc4b79945a28bc0ca8a328ac7144c0e345618ac6121c2b04b77823617f40998b758c562dce33c86f30e552dc608c826296df01e40e24b6d821204740a04b6b895613e25b4c24505652d8608b8b6096cf08dc13a8b6583d6086a5b1c1eb04212d8613f807296bf104c225847096bb23644638237116901ce082813080df01bc039844696b700e40bb4b5982aa05a25abc0330139) (q (ReplayFast.packedGroup 6 0x2d8a5eec41317ba11ba6e9c2e309660d6a6e8c04903112df61d78b7c9b9f17242f94dcd984e11ba6e5c51706b937263008dc78b9218e2276c4ed093512ee25d86fa9b8b151431f4dc38d961bba6e0c3ff06c536fe145811b00e536f62a3836706ca0ffc6ddc435025d36e660c86c50bf2151c31483fd06cd36de02381b09b6b0b2c2cb83ec9b6713cc2f64db18d961ca43174daf81521aba6d6cc9507cd36ae01b82e09b53043c2ea82a3045d369e16580eb07dd369603f835c9b47175415186409b4313dc27682e096eb046c5ba4043808601726cfc5f91b1b17046c64d97813e14646cb4d9d80ba366e00780f49b33165c2f74d97810a296a6cac63b0c7209cc2a2813506ca364e36586769b2317e43144d8f880217826c6c5470c51362e1aa803705c5362621a83409b0f00cc04d4d858652126a6c1c4330c511c5638a87249b0317e46bfc5c10c51355600a80f486030c04359c6b307c51b2633a86c91aa935f62fe8d7b8b8218aa6bcc54d0c5d348e2cb8d2286e72e4c1b9832e9aef0ba41b14d75896214ea6b9c329088d35c621384789adf18742234d5180b210a427b8d509adb1b0436a4d6b8d1e2d926b4c367190a18b26b3c6eb08dd359636e872a8e0b193c3824d6388a2018a6b0c109003d357e2e08d5d8bf218aa6adccd50c25356628c857099fb12dc17045bd864e0dda2dbc5bd090216da5bac5fd05162dd2074c10901d133b65c9855e8c8f180431e447b8c8e11ea671c6790e5632de2a4862e8cc312b4170417d82fa1982634cc690bb92f8e22f841f08f12ede35f8bb717c60b2c2cb83f498f700f425d817698d30ff417e4be389ae179a5dbc6b50d7e135c17e83fd0bc92e3e2aa8b778c0218e25b1c32306c11c8e01d82e0852f152414b862e8e2f151c1b04711805a00c41f7470d85b20fb2385c0eb07e51c0e2cb85170c1d1bf626d8c688def169c5f1437d86fa33f2379c45719d91b9622e8bb68dc7112c5c746e1883631ea36fc23716c51abe1498b76876b0ed46714169894e05a20f7c45d179d00360b0800c82b7056c0f742cf85820b3a34fc6af0d3d1a36357868c8dbb1bcc36e466d8de619b235cc6f30d711b0638186c08cb71c0c32d44038e1a100a35fc70d0e151a2e386868a8c971c5c32546bb8e2e1afa344c7170d111a8639186ba8d2f1c8c34b43258d420c92358c6a10d61197e37e865e8c871c44321447b8dee11ea21cc6e508711b7637184388d771b7c21c464b8dc210e2201c6dd08050c9635d83248003192c000417b8b8217f408d8cb682af055c0bd4c43884211946214c6388ce318a61ec163187917c612785f0890f057c2434baf82c62eba5bdc16316f5158e0b0856282ef05740bb417582ba05d216ec2c505b90b8e16282e296df05845b7417182ba05c20b9c15d02e505be0ae816e830f057c0c3418982be06220dfc161037d06160af81848307057c0c1418182be0602197c2c9065d0b7e16282de85c30b1417042f9858e0be20e3c161038d07060b081c0838705840e141f982c607e20fbc16303ed07ce0b181f283eb058c0fa4bd18c022f426abc29f194531262e78c48976705845d94b81884a2e025a6c39d0a322d326aac12f1aa710d41b14d5185da0edc18e4d4f864e0d6a6a6c4291a9713c42f54c638b62318a5f4c5d317d135262d885a91851351e3008cf89a8b0bb42074cad864201fc1ad46d18b461b42338c6710e4632b26a1c6eb0e2b1c5c38a8d4188ba30b2333c45d08e21bac38b86671a7f11740314d338b4634ca69ec117182134ee38e86c38de61b0a368c45d0da134e636b871c9a6f165c2f646d18c2603c43684d358e4619c46404d3388ba33b2698c59d1a5f17ec5f34d2d875a0d52695c7170e2a184a2b7c5eb0c4a134c28b856e9a5311441578d27983e11c2611c15d1845349613b82b49a4703ac1f84d1188263442690c6050c06126a68fc3b106a91ad638686b49a3b018c67782ae9a371bd4031866f8d5e19ba68cc4631911327e2fe8c9e9a2f179438387218e461c843154d15847a31ca689c41b1a23114462f84709a1f1c8c3908c5a9a1b1ba439187211a1717f41488c0698b717f462d4d098b8a34045f9ccb10d332fcc34c4d0788a217f4682c119052630966128d0387f60fe45ba4d018bfa0a346384cb58bfa17042f28cb50e0d33fe057813299fb155431c863d0baa0a92623c2ed076e311a67dc6eb0e2e199c0934cf985460d4a1bec555016e18e4205837c996317f46584cf7812e007a67ac085024d33ce23c8cf187a2052a677cbdb0d49310662082ae85ff0ba417f46598d8a19625bcc42316f12fb622b8bec99db03c45f64ceb8b9217ba674c0f10249339e10281248dcf1a0c323c0010dce191a672c29900e5338e1768c4e8daf1bcc36b465d8d5e1972362c7230d893386029889299bf01bc66ec02b0135336e2e08cda99b333642b94cdb8a9215cc3178cd998321bfa66bc5eb18922f9266ac437085e0492607c545181d334e20b80f10b42115c1f34cd1810a0e240634ccf8d5a0ae2666cc7f183e2da2378cc7f0de21bcc665c6ab05711c06381870097b310245ec4cc988d214b43124523888e1894291852d065d331e2e584db0bd5331620785eb09e20be2661c4690c49318e16b83ec96f316b4631419f95ae067c5bc421d82f20872660c5e1045b08b438a4cbf9882) (ReplayFast.packedGroup 6 0x57c0ae81b29cff00e401e83ee9cfb122c248855e9cf71214004849701ea16d41f84e7985a20c62687cd0f0dd139de227846e86c310cc1b04e71896216d22c9c3ed1ce20fc22c8c1f50b26164431d4e7588ca0fd2739c3f107da0394738c03b01e939be1e784f5063939b60558a6a899f10842674e6b806600dc1f74057991618fa02ac05700aa007a734c48103e93876236839d07520e4445488ab1c3a2012733c189036538761d588ac85eb01d42b140739c3a01ca05ac2f5016a0de218cc059063139962e28c788dc7168c37140e9823a03a2731c11b0bf6395234ac28b020a2d9408d86950cf204da730c1eb1cbf0a2454d4e5d8b462aba346ccd301e207ac3464e5b83d6232272cc11d088d391619183649ac32d947228dbe99eb116c67a410d821a358238bc39906460ba438b4e578776240a72ac1eb051632445b24e53882e10744714e51854218ea727c2a1080e18ea726c5170c29392e28c8e498bf61852060c2e90181325664a83e296cb04145b24e47865e111a722c6790d29390e0578e419c4e04da71fc5a3155138ee2cf8d2e96cb0a2c5b24e31889e2fda717c6dd0e392bc60dd8af0863313d41e7831897ef167c5fb4e2d8072386e25c817699b7135c66d43138836105c484430786260c1c2074e17898a130c2074e11882610544724df59c7611ba6f0c2cd07c9339669c8bce99c31784387c70f08dd33062d0859f121d27464e8859d13a52fde6608ca696fb046422e81268d0b0ea4239467188a2378214cc2991131183e71183148bc71a14322851e86670a4413143018232049a14cc60f107a224422b83330292051c44e880310b2045c14c88a11a32224c20a85e311462df44478301113e19c4379888c96fb3464449841508c6041467285c50ce619d45c6840305d2225c1dc8d711c62227a44ac52d16f9178e0a388590292200c6ab8e1b111e227c2f186718b42223214cc1171006115c14c888f0ce2228c180889f0b3a17043a7c5f905262fdc6a04301884e38d412685cd18d6165c60e85f3112a224c26984f3059a0e6c20a887319c20c02338c5d5053e18ec31f843d0a8a155464488971126029c14782e9071e37d214cc11708ae0a6444f859d0bc6304445145e38b86105c08286710ce619d45c686bf08060f8c17382cb0e9e224c21283cb062a134c27a85e3048221ca3a7c2e705d20b3444b8895077215542de4671820a384214cc105022e115c2138c6b112a021433888a30bf20a6467285c50ce619d433c864b0e560c841918631112e15141dc837705ce0bb42018415112519c608b86711c2d1ac62a28580866720f422b860f11221ac4716874f0ea2226c44e8e2f111e355c45182bf111a04642fe80f10de604942cb85a10cca19a45ed889f0d421b4c37585ed07ca11bc26d84e50666348466488949c7b09342e68c1c9c771c843744e398bfa1a82717c4571c5e228c44681191a0203c40928e378cda1a72717ce1b113e22346dcc119195503fe234852d06a903e607f800701f136b622b8d1b16bd0f9e1f3868d8db21a341084d9f8dd2365e60c8cb09a5b10a4278831499730f2406d460f8c1e2262618cd410e372ff4339460f912238bc0a38149107a36b4307871b1862200c42c8c618b82029c3574c3190b2227c4468e350b2e045c37983fb07f232e238dcdad1aae228a307c891107a38bc6d68457028e05244508859022e1c6c45185f91862227c20b85c10b3a365c2308b811126135c2ee87070e1230643508b8d17fa367c19083e30c1e225c16585171a5930c64508803084e09342e685f31b2e134c230847907020eb444b80a91b721bfc630471b900622842ea829f0c7e1514618889f0b3a35046cb871b17021c0444983a709ae15ca618c5d5053e18ec3038427186138d62138bdf849a2f7a714c3230d4219926d6c147111e21646d688a319ca19e439582990b8a32da6d6ce29111e386c44f85c3082e115c44680f10b4208ec6d64e29828e052442c81171142365c5c08893082a38a26cbc8031142159c29f8d97112938be71788989c6700d404d4e3199a62232717c83d1c5e2d7c44d4e2f8dd62f6c22b8119024a03c44464e2d8d6220f445081191c5138ae2fc86d09a6b34d43744e299a662232713cd9306cd38961d7837a9c4700c437d4e218592111a61bc29b186d387e225846e9c3b309c5af4e1b857a2f42618c24d0baa30c46754e198b4630b2206c40d0281385e3a8874f0b9236fc447829f1c2b0934709c63b0c7e33ac2f986090c0e1304255849a9c230a5461b4e0f8236383614781329c17046c14985fd1849382601a817689df17042f044e389c613bc24d4e058962141c24d45598baa15647024dbb815236ec1b24e0789ee17ca097c0a9025d381614f8c4d0c751ac644c8413113519fe358867e9c072c5c1f08a968aaf15642ab849a9c0312cc1704dff8c7218ec2a282731beb37d41b34ce5822e33926fec117026137ee17c840e96eb04145ba4df9815235da6fbc5fb0d4137d6367867b026537063328ba90d8a37040974df389562dac6f8c4890b6937be25b82dc9bdb098c34f871e9bd730fc238458d8b1a16d26f4c06d0135379e11d85e09ab72f6c5fe8d5a9bcb119462283ef0b2e0b2c6344de388660d0a6f0c1170249377e38e8ddd987e11ca6edc5550c71376619186a09baf02a40994dd585d2))) (q (ReplayFast.packedGroup 6 0x9145b48bd51b1e1a9a68bc5c11b5d31a61dc8be28e4f170408d82930bfa345c6bd87250e4e323c35f85dd03fe098a328c0af1bfd0dd61ba86508e13091464f46d5884a0ecc23c46b787c61b545c686b70e1231a22efc4d90bbd17865d085e08d9b0e243664ed7850e357a6c7c6bf1b1d392e13c8e4a8e371c6c6df4df987360c8c6fc4db58d4e0ae25e0c41f1781183e0758e128bcf107c7358bba85db0ecc17684250c1e3b5a17ec6bf0d6a179c6da82fc97572eac0634b9f8aaa0ee45cf84789e43175431c4f1f8b2e3b0278ec4f50b053c6e2e1823f0bc112a625484f89e330c8c3ca4f178b3a184a78ac29b1abd2e0e3628368876f0edc5c14f1389ae0e642b94f11870e02bc76c4137870e02bc09b8d931db13c3e02c831c9e1b1b2c36a4f0b890a125c2da4f0988fe14ac0e381dc9e0f14ac25c81dc9be311f46f84ded9bda30b2782c483092a16d2305c49509220b243054f038906122c27c4eb989160b1c24882c91d713c060538694939f09044e744bb9102014c408430b861a0c2c0db82df807a12ea018c2df05ba195401884ad036d15e62bc86389a2f17042fe82931a2d3bfe01c81749dfb03940fc4cfd8caa3b020c0c181030601342664bbb883e2f0467e8e1280f701ec0e342f185e22eea271c1b709c6131e0db81af098e2daa330c30b0cc1328620b8ca09ce3101c204822e8a7314e47384efb92220b344764353853e0d4a77cc22b0462042c0fc4ee583623b940db4ef78baa18fa77ac4b109660fd229cc481091e14e2779c417083a287a778c3851d053bbe25a81769ddb12e40ba4eeb85da2eea6dbcdb7036d3ba666088b69beb0a446fa4db79b6e01726f3c5c31bcd3b9e25c85b49dcb011c0c44ee383760992770c437026508b611685de9dbf1c043544edd848a22a276dc5c10a922f4e1428bd29db3152c7224e4b88b2392c65dccbb05693b5e21283b317fd378e30a8a0d885e378a4efc4dd09d231324ecc9df0b3e16744ec49df93be16845064ed5858e103a769c091012a007a768ca5d04062942767cb3b154e0f8459a49af84f226ba766cc8f04c51e56229864a8f1b1e543cb801e8f171e343c5801e8d671acc17e45df8bbe0fe42f34df7823637da64ac41d08a60b342d08c949bc309ec13a89689603114c6f049af84ea09ec4d7456b8ad62c02348c1eb0d213b2e22c8e4a9cab046c72a4eb184a23ac214bc5c5052d0c96189890c85870b0c1924bf1822e2fc2130c4b704c130562fc8c149acf11846b34169884e33aa0aac15502d1384e20f8e129ae3118c6b84c638842318a764c5fd04f635ea763c23f17ad3b1620b8ec286c3151c1b0862c9d6b098c34e8c8f0cf21c9475a457588da0e8c37787010ae90dce2e985cf189a30a431e4371973a13241b8855e80ef111c03b83729d8734cc21b86d08f633b0c3d4859d0f613b0e2d0859f0fd53b0620f845f07d93af61648491058e122c1dd8ebc89f70b14163848b090610941e68315062e016427d4ebf8b3a2d52305c60b088d3af62ae83769d7729fc55281fb15053ae62ae837e9d6f1dec26b87628fc31f843f74eb582362fbe1498bee9d6710040984eb189e606d2757c3c901fd3ab62cb84150de5375e1498dd68fa70ebc07f47c5870234b407f87d3070a0e5c3e247d38fa60e2c3e140ff858a0b2407f419d877a0b241638c4e831f06745198ab9031e2b5a696c2c5058e34b2755c44b19f6387a754c42307dd2f36078845717991f763ee87d1059a1fb26acc3a11ab1384e22f83ee84c30fac171425f84c210dc12f44ed89c213b230cc4270b92384a308c611085e1862753c473184e04ca74bc6e918323a5a172c03709660b925e9c2b717a618ba038c071037d3a9626381829d4712bc0d5802f02e53a8626581869d3f132c0c14049809206025bac5c516e93a763748ba919fd309613c85fd089e309274dc2ab045d341622e85fb1a09149e293849a9c3f104c70f4c798b8a104c63c4e3f8996121a10cc0f11c7d085e10c8401042d3a66214805e96b3008c5ac4e978a9a18b274ac20703fa2ad2749c42308ce16b41f645538aa60bcc1bb4e9185b20d52188c311095a00c41714e8f895212c42f54e8d88320e2c2374e77883239da745c41908e92b7e4668c43119d2afe3cd84d70f2128b645a8239110d28ae123823b10ed28160b0815f02c62afc56f419d940a06740c88a2c940b28145154e89805a017a050c019001602823f0c7f109ae1f223ecc7e10fb21f2c1ce87c28fb30e8c1cb87d88fc31fbc3e4838d0fc1197632e86f4819302140644d67875a11e2594c1eb1655085615f8d570b22099c300863d042a2b0c6b342159aae2ca42c88b15042a2bf26c3c06f1b0d2ca61338d570b220afc5948ba595fa2c240ff81fd03f62c8454b8e2d157916c623385b1174a0fb26b3caf715fe09745704b6f82321bca5b2cbdb1acd2ca66ab88a495a3080c557470f96de111a2f2c70f0bc92b0e28981c0940b065c55849eb93d607ac502469182362d941458690957f2be40ef8ad094ff2afc5948ac3041629fa594c209040e2a7255fcb291532083455f4dd1882e32aa0b8c4b502e11a463488c8f04bd04ae2658dd08247048c218812a9d0f106c2384e1d9c3a11ba742c8b908a2343e68784708a53119c29485b10c4910b61b2842d08dd3a0e226846e9d0311341ce846e8367) (q (ReplayFast.packedGroup 6 0x30cc3124e318b8638c26f6c5fb1bd940362fd81eb1bd931de20d8c771d91402e2a48eb29a07340c5f786e8a01317543284c39850e3acc61c471188be1c445dd4dab870a3a0c7f086e88977172431f43519dea0fd41f88351084236aa12ac4bb11c5089e25682e2809b1024113804c8453089c11441878a620d62026c255030e0134207458b81be03ca0adc58b02b504d605781050269321e1e68c86a00f0a8410a4c578a3211742fc871718ae1b1a61dc11b18754016802820704022caa802caa703f62a7a1edc429084e0f6a801c00f002a02f26d8c3871b61400607181209fff1b1476c4981889611342288980940b07ac50245e588361792753c1171d4d197632e80c69ffb1c7461f8e1e9ff700bc7fcc4af02e93fde647825e9adf188c6b745db9636176c5904ff587e22d962c781f4881b11640428b6516f901d603a81c680ef01dc2064f978dd21bd434b86ad04c60acc0f48f968e4317e4143811718760ad420087209fe7106c23a4fef88ba2f6c5fe8d3f1fde30b27f8c6650e2634fc6a08fef81d63dba7f6cd4316bd385614f85d5084638527f5c085149b07ac5264fe98aaa3722540ca81040a2b1a7f3c4cd1bf53f961568f2b16b93f8e226839f08e53f862268dd899a30c8c1c480ab06ca196632c8cd09fbf119c30086249df73bec47d4b3b955e2cec1038ace9fbb038c07a4fdb850a32da7ecc2771a5119062ea86409b070d9c1b283fd1b052f4e2a68bd286d304d409983ff080210d421b8369190a18c27ebc1f303ea003c24481889fab0fe45fc4e31883638c27e9cdbf184e3d2a7e8c237055d13ae6198f6689bf13ac26f8c4c9a07046c2fe8d0308e93f3e1e084f10aff14b42bf4f898d8a2ea47c44fcd889e11ca386c5af08461c327e5c2bf04ad3b661c38ed89de7106c7794b01882a2c0203dc51500f533166638cc49bcb10746f245239c42148a5dbc41d176d39ee00d8e7a9f931514318434b8b0e0d2c2c04fc787fa18c2617c44f185e3cfa770c4231dc13f162c785ba9f871ba461bc29b186d3b862d68bde97df046c60c8ba90bfa2fba6ddc38106b530de5d48c37014e3b826a9c0a90726354c23982730dd219045d486c50a8a36ea173c2e706d1354e1c984731aa61ba27e0c4df05de0c52216c0af08593c3e21484f10bd617b478782529f7f13cc2f947218e421a8a759cba9183218b431784371d653ef62fc823718a13eee23688cc986f30645d4829b170a30da7dccc2708e53ede27681b69f6b0b24162835c9f6717e430a4fb18b2e2f3a7d7c90f17a224321b0c62f07fa0d827d6c5c919d617ac27982529f5730fc79f4fa9884631127d3cddd0e553e960098019058e02e41bc4fa389ca17b26a9c6c5175202a409a813307fe354a7d0c8a7047622ea7cfcba91b853e7612288aa9f37091445c4f99889e329a7cbc235045d01f6195807c9ee3175462282d908123dc46264e0d8aaa38327cac53106b53e4e1d484748b73120c24a85b89f23113c5e74f8f87620dee193837a9bcf379c4534f8d8bf6146c30a4f8b815e203a712c4f5062938361938e249b7b02a46de4dbb9c1a0e4c6dd4f89815236ec706c3ff06cd370e08d8e0c885b18e431d854504e610b40998431086a11bc6e183649f0f175414f863e885b19dc5d486cb0dd210b2627c327075e313a706c0a71c190ed619383b49a6b34d423746b78b421ada6d8c5471b622d8a6a4c6010a5235247c2cc4918513e0e004801b01e90df6300837c9f0339cc6244f7f8c0214a41b944ef8b2e13ba1b9c3730c753df66068cd505653dee64f891e96d7326c76444a997d212a45b5862484c300ec1304f79874610742338bb69d171aac61f8e8a9eef0e8c23a4f75848a20fa7b9c469013214dc3414f7182c6057c1194cd58d4a2f6c66a4f6f8b2e2f027b6c283056d3dae5d48bfa9ed309cc6514f678c023322695c5fb08aa34aa7b2c29b026508760828295043912ce25984b107d93d8e21e8f249e1f102c20384f51e1d0c3e1d8830e9ec30f0c16883569ebf135c4224f5d856a3d6e67781269eb304144644dd39ba60d5a5d5cbab02653ad608d8eb49eaf0f241ac4f319e620aca1afc0df06bd3d5616c83f48d070c9c1d8835a86bf0d7c3414ed79dae1cb435682870569375e08d8dd69e7b152c79e4f538106049a4bec97d07062612786c2cd1e1a37527a8ce6b013930ee61d813088772e7c2aa83b9087610f41bb840b0c713d3e28c845d010a0e840938de38cd619bc360871f1bc537561c18dd49e9b0a0c0578cbe9e97106c79f4ca188aa32827a4c45518593d1e61a82b4997717ec65d86129e8b307c79f4f4385b23b027a0c43108e116362db8441087a163416c84b106a93cfe227847099c3106c6704f3d8ae61c141b34f3b9e760e541d388e09e77202c1c6880e9e73239c480838f10293cc67988bd49b6b0bf46da4f37867218525e3c3ef178e0fc279acca9024d183e165860e9e670f3c2c44dc181520c8c6e081269e631a9c6c7c3fb1b1d0bf626b841d0d7e0bf41fe8c6e8c9f193c3554daf882e16846d746b787321ada797c10102613cb620b85a1022e1bca795c23f048a2292794c27916d1177e12385de9e1b3c3479446b788a60b3426b86b69e53105c22983e28d6f107435b4edf9dbe0ac2793c6011e4b0a9431d4f23848a046c13c8daf07f62f526d7c2790236) (ReplayFast.packedGroup 6 0x317c79f4e978efe1d9c1628e930f0e1dac2fe827b0f8a3a5c70f47c58ece0e443bb876707160e043e28d2d0f9d417e2e4907320bd41ee1e58d2ca0f3118c2138cf28cff09ec325867ea0ef109c63547b78fea1edc087906ea0eb0a8c5e85073827a2f42838c2c50016007407a8e12a0df173482f506d884e415a835c4230b9a3b52834c42320b103fe1e280fea0cf118c830506585023992831c14720c318048194d9f8b82367a75dc0f507e92b1e53f8ebb03fa0804563505f884e3b527fdc1ab1ff541762dd8bd8a0b703ac5e550598b9a415e0878ed4a0ab10546995053848e222a828c46707d9413e21385ea9f8b12e47e2504d834e3bb27fec44f1ffa38626afceed0bd51c566af859d0e2941262288c1b8bfa35ec60d8e869cd33cfc1fc8d5c8e0717b43818580995f39a40ba48a188d232ba42cc4f30b1117863658dd485330a640a382688533178445088592092223c82682ad05320afc034504d911a358444f4bab87422eaa824c5e1111e2164448883d17ae2232793c4631e4e33ca7edcc6f0e0e30647ed502d818236fa793c4071e4d178645085e1113a228a5e9c4d7163612a630084a8972b321c0a5489d9aae09a244bc18d1605224e2fe8eb4900717041228f7c8d5f10545b745e1a092413444e888d0b8232c43928b8d100620f445085e119a6224444c8c69028e40b45ca86ae8bc33464449841d0b820a141228bd30bc2225c2d08c691131413644e814502922164678883d11323cb4446489d913a3274448489d8292170441e8803113a152464e8891028e216414d81170c5e2dcc6525049a0922282825c5492075412644f8269055a3b8414c5047874e40da822c561163d410e21390418b9a13cc12785f2a07f0a1481dc5fd1fcd40de1428cda9fc700140bb4f13853e175412690370c75360e81d8fe298273e7c3744b639b06304a382c2e90706152c789870516c53efe2138fbe86c330643628547072a0d8281ec2ad029538be08b8bd49aff151c6b28d7e98db38bc76543698a8e31b405483689fcf326c3164d6d9aca32c21f2c3e51ada1b3277bc2ad05310c562138c89079613c460e845f0bda102c18a4e7f85463bda711ce7f1c350c760af815d03610c5618a831d096e388a37cc6f91fcd1ace20a82cd07060ba43594bab822e029c5d54bbb80123e0c5dd4bc9803a002c07a8bba8263045c3388bc9026140ee5c48cf48d3317142fe8d010d3218c244ac4691129136e2e584db0be538162c48e050b0d2d9e3478b6680d3119c74985ad16f217b45cb82c5095a00ec7c185cb0b8e3f7424d8d2100d136760fc822e96af00b46ce406d80da2d5a69ac69716e11a362d0823b0d190e1e22881171a6904de09b838707fe37fa5d5c085175540e6009801d02263b5281bc5c90852137c2f94135852a04d281ac04b02812b6e0bc8ada8447088c74f4c919922085a33cc6791b7d2b6e0f5828915b540ce00c801d02423882818c1171a6540be68081190d3a19b4114502d828e2162815c45b15e533c66788be2983f0abc60f8e1ea0530f2c5f14b9f81560ba41b146438b4e30a2284c0ab06c512fe5cf8555087a371a0acc54d19a101a62848624807f0564034803f0c85055e0e48c7a8083010425f819702ad05be0e4802f02dd0116022805aa04f33bc69250258b2e39ca7cbc2450b3e3e5a811c59708460fc27cbcd41199f333c38f432f865e0ac26c1c2871d6531b633d872d0cee1b2c05485471b052e166528b7318d919fe39286730bfa2e145fd44a782323e5a167c4290b9a093c7034155894e0b3c33f8154a0430ba41c783669ad315346b4501f8bfa18b266bc5c919ad3a2e74582b69e8b3d1415a434788ce2de42d68e930c4a00ec1a38e009b3f367c7434f498d8a375269dcd3b0c293cf62f585ef09da094a366c45b010a1b3268dcd1b08dd309608b8c24995332a40f74eff975237f26e0c66517b630643758d8f8c5635e61fc84709ad7045c14381270cca2ea460c8dfd08023572652c0a71ec92fde2fe8cb105221c94647901c9767385c27e465d8cba11ca586c5fb0b3a1b7438e8f4895e7045c04283891b812b760428dc317922df2327c5971f2110fe5c984ec865f193c1b242d58a220cba04bc0971fba133a04bc443087e0f0c16a809706ad286e1488d78863b10a418e49bf89723bfa4dec16302be08aa32ccaf303c22b721b1c3230cb20d8a387c46505a20d52286cbb30a1a1c3a1ebc3d718860f623d8c9bd0f611a6e0558f3c843717ec2cf824503d6170c10d8431194a2fdc38983fb1ad5086e2e182630436363c34d49a3937a26823d8ca1b134513fe3d884fe937b26fc4e185a3137926fe2cf85a1137d2ace5868b110ad22c3a50dc59d133d27760e78ab293b3276450d8a0b0b46277227fc7e90f5e168c3fd44c3850e045c2fc8c0d08022f52171c4c31c2e0c14171842309fd3dae2ea840e97af08dc5eb4d59822e34cc1148ce987f63dac332422988ae33a20c0c229030115e623185788dff151c1ca85f91ab21bfc3628c1916c60ff43144e83849a1734117421d84720872721c2e91c852e1e5c38e82a03b0464771501b8bf63b8a80cc5fb16e1301e2fc8c069a4f349c15a4deb87f237aa80bc4070a8a2dda2bcc5791ae1405611f8c72a02717141408f7ca023342c396900f8d5a3492027c04f030915e630085c90af2)))) (q (q (ReplayFast.packedGroup 6 0xb1400582c9003a006400986011c421e3408a8c7f08a21bac5ed812707b2369206bc76101fe16e43b380d70f921c543e540d78b721d8407f84ff0f221ebc3e7844b03ee1e6c23482c50592135c1ec835d01ae0d521ecc5170ae907de23482c500160b2400c83d903ed1f3e2dc87988f5f1d8407f85b90f5d1f362a38b528f5f1dcc3c887a598ba31fa3c8c0450ece1fc43fb87e90e2b0e4462e8e1e89ff16e402280ff0ece1c543c884ff0fe21fec3f483911ffa1eba27fc495090616e402280ff0e2a16cc78184ff0fc21fcc75f87e489ff125424185b90ece011407f87150f2216cc78187a50f9e135c27f8b548f4b1d9c022876101fe16e438a879107223bcc2278c5d08dd1e463e587f70fde1fe43f3838b1c3e167469586ea8e2b1ddc0228767058a0b2438a87f10f9a1fec1c88e770bf6113c3758bfd1d9618547c687db0a2e1e942328fb506aa02641ec4715858a1d1438a84650efe1dcc22e8c7f1a5e1bac2cb8bdb19320fd238ac119008a3c0c3b383d30fb22d2c3f084d70f9e1f0c2fd8c048b73011407f87771e06002c00e907101ee16e41f0c2c51d6e1dac5aa8aad07c22d1a33fc5fb064631b2284c7870a8e3adc5a944a7959a296c0e58af481ff1d840228767094e1d8c3a280ff0a1109b63bd877f08ba0b143c3877f04f6170438a8bf91e3e1daa07fc791023209b40a2846301fe40cc2fb87650646116c3c3867f0e911e46136814520cd09b61e88791058a09b43b2479197c60464191845b0ef61dfc586876a8a131e441c182e90a121cba3c8c04d0ec9129e3b080450ece299c3c887c90f9a046463f86e91752129c3d187b384f233fa253c7c90f9a114463b87d118fe1bd435690150f6617546a3810f05461f3c2fd8277094d299e3b387610ee60e2c533473d858a1cf439f8d2f1a62165c73a881094cf106462e847484db09b40c3c3c90132061a52bc09d010a295a18bc05b062d29961e085310e1d28a62e085fd083637d2305c07f16f910b67098e2d1d8107de1ab83550a6e026a05ec2c5058e10941e58e24809b0b1400582c9003211846358b81078a107c6e983550a62026a022c42d0ec21d9c53b80c500160064009804500ba1d8c026874d00a602f40558a28809b013453b80c50016004c022805d0ece2f741c98ac70c16124400c848b038e2994055818903ed299612885c9092a007414f8d9c83ef006400980bd0922122c75883d90abe299c53281e314f1013653b8045158e2f742e484091b9a01342f987670726124424581f709e6157a51cc6c5204107de3b180c50016004c02e848b090613f43a6857b147101360098ac70b92125400e848b049a094402681f702260a843a6875915b61d52022cac70b9210a476a80451b9b00740098f870c7e0a840894045958e17242148ed514ee03140228e7c9a5b10a41288e06808b10a4162800b058e30742788251008a0c6a61dc60108d240ca51cc05314712f7630587728f6f02a42fe87b6958f1d9c3058a770f0e2f7456347b7872a1eda5eec77307261d543a28d091ffa341c3ac876b20d21d22563c60b0ee61dfc3b38a7707260b1474987550ed6112c3a2811901e22f7253bca77158e1e1a540c00b003a03d45404ac78eaa30ec00e849503f2002c07a8a81158e1d643b5874503d603c454f4ac78b921254241824d053e355c82e822e95031724162842307de10f431d8e51053e40e253fcac714fe07fc1018a80987710b43b04a77885a29dc3b04c118dd23bc253bc6270ece0a442a6872f0286122c248856500321d9c0098749018602bc15e8a7697f73e9c62d47c59b9a37f2305c42d0c161d843dcc1470e91182e21687670c161ee43b08463058a3a4c0968149206617dc30087958646046c3b5872f0f0e1e543398dd68f731d8483881490ed61cbc3bf87450e171154579460b825a10b438587650ec241dc2308427003a0064090860b0b9240e473e8f868e1710b46b8870b0f720f1c39747b98f72052439c470b8ece1c2c3b247b78cf61cb433b86cb0a8e0a4c7e383668e172e0407f80a91ae20e04231812d0eee1d8c17490330c021e1c2a38e271bad10b6162870b0e92046c21687b70f8a1dfc3ac8e9320de1dac080875517f619cc5ed82290e891f16216870b0f8a1d225bac5c91e491f161098427207217245ba87868f6f10b4213870b0e92046c3db87592072172460887868f6f09e48378101187510b621687728e1710b43b387b70e161f12681c5a318011f163b98777028a41dc83d90710e8a1cbc3b287630ed6046467a82cd0cd61b0436647b784f609d43db85c90ee641b43ac470b885a1d9c3b9870b028a1cba385c74520e21dac22b8119056a3d7435186a500fe02141b08bfd0eca1e1c230905f1f6a1dfc28b8e48885b1c2c3b38749085a113c3e28e8d1a5a11ca3e2c11b04f23a72216c70b0e9209e43b382c50efe1f147498d030ed61e1c20985c90c0210b2385c767058a1c2c732877f1d2618043a2876b19f2104c7ec8e970eb139967328759021e416483584290ed61d8c1c58ffd0ea9399613a8e650e8a34a474bc2370ea934b63b18381072234b43bb4e658e8a104c3b584190ec617ec005801d023230143b280f5099d30161c28fe10dd23f32385c2c51d2e113c3c3827b0e8a30142cb90730eb2316c73287250822104c5ed876b0e16018a839d0590822) (q (ReplayFast.packedGroup 6 0x49469186128f3b3bf4119469f8d3e1bd23cdc6970d4519e633c869c8f2f18043cac2ad04d51e4e1d683271b16353a3c8c5fd04f60acc6068deb0d55088e0d082228f17074c56141b1836206444394777857a2f0a3b3c1a91ff11d963b18d3903dd157623e847f0ab902e6009801901711d8e20a8c8c8eb33f0c5af4751822e32fa290c6450a411d262ab8dc88e673eac395440d873e1032359c45d1f651a6622986b282ab0a3434c402980520552388c41f0e2113ae39984ea8e8308ec718473f8b92413a39ec21f03e9196616486588e773ae402247399d7a011239ac02f20991c36232870c833b067402247338fa60112271cfb709c51cbe0228cc4879f0f3c7874715858a3dc2385cf1b1bcd1b461d18bb68cff0e546de45598ab23e1a185cf3b1e7100c618580308cb33e94022462f88aa38622f3c4191eed16e602c8e6e8aeb11947b0455b88be179a284c629190a408227fcc311b7d13ee1e08c16894b11443e244938d5630fc342419f805637a2073c0e7175d066e2498b92832f08041028ace832b380c59041938326067c5698193832628bc0cb8b02832706540c98a328323066c0c88ab7032a2ae20cdcab115a6066c56b41918322225a225cad11509112645f88471a1223ea212c4a516b10fce2288ea687c30a1460343df88261b420edc1db0fe50f667828eba87af0b14005801d01ea3c141f943d38a9a0a1431743698a9a360218cc39506d10bfe08b813284db115468141f789a60bfa06bc4191baa1b1460840bd89e634da026c2c50016007407a84651d510116022877b0e8a1d9c05e80d708360464228804d072211bc3748ba9183203dc0fb826d0f0d07de06b84510ece106c026839108de1bac5fe81f70efe3e646a0859d0f5107de3b380d7009a114420d839108de1bac5fe81f70efe3b2c3b241f787221dfc2328451083611bc3758bfd0bf63e340fb86150ea21cbc28b80991f6903de2fe8d8c809b01343bb40d78ee601343bb80d701ed0c5e7098ec104b303ac2cb80fe81ef41c43b540d7809a01143b3800b092a007424183dd01ee096406b860d0b661d1408c867f0eca2e0478183e081af1d143bf8119009a02f402287670922122c18b855b01ae0c645c0876486333c0c28440d7862e002c1ee801d01ee096419180d70f0d0c5e231906284b30b1422984570f262e047818abf155a0f7c5a341db8b3a1f9206bc5fd1afd01360268773017a1d9c3a280d703b63abc08c841b0eca3bc43748ba904da1e1c2fe825884db401c6ab874919021d6212cc1191b55076e3bf84510232106c1628d311a5e3d2c3b585970dd62f6c0ed81250eca03ac73a41db823217ec6d540d78e8a046420d80bd008a1d9c06b81db0e7e17ec7a586eb17b634fc075873d1b561ce20edc4510836076c3a085c11d0e1ba460c8a1a83b7401c6ab873318761cd439c8385070d035e3a28451083602f43b3839308de1ba45d481db04b21e1c3b58d310efe401c6ab80d70e9109661c9878703ee1dfc2338249a00e41820fbc451083611bc3758bfd17b60b1416485fb081a2df43b2861500fe11946e541db8e8a11443b383931451013602687b90179013605e8767025a052418b804d1792076c81984490e8a1d94579872e83b717dc0ed86010e8a1dfc3b2876b0e161cba0edc7950ec9035e6df8758817b07dc06b8761008a076c124826d0ee6092418c83dd092a120c68c85b3017a0b14005801d1746096407b8ece86331dcc814876a84db1d1463f86f50d5a40543ac424987a60b143a2811904da17541eb83190ee610946448ed520ae10f431d810104e61d343a4824917a90f5e3b98317858a002c1638013084a02f41e5831684db1dcc68c826c83b707dc3b081db07a71e943a241db808a035c0ed84fb0ee5076e0fb80d70ec21d9c1e983d70e5e1dcc3bb874508ae076c225877f07b21d92225c1db193a112c3c384758c0233e40a5444b82321d943ac808504ea3d721ebc74507a607dc06b87610ece04641eb88110fce1f9464e87ed03b61f5422d808507b23d743f5827304ea328c3da41db858a002c164801908c20efc1ab835503b6026a1ecc45d023219fa1ebc3d301ae1d9c005801907b2112c3f7873b0fe60e5423a859718860f5c52b87d688eb04646a080ff0e3a03ac33684cf19ea1f5a225c2c51c263b04075859701fe1dfa1ecc0d70016108416283d887a707dc06b876107a61e9420d87970f361cc42108f930dd62ff4225879d1d96113c616859718861e4a225c2c500160f6600e846701ea0fba1e9c1f70ec21d9c005801d0032004c22587a50f361cc41c88c7708e61e7c37586f517fa1ab464b879d0c020f4c80a878a87a717543b3844b1aa61e2473e8da283ef01143bd40ff88ba34fc337871f1859035e022877b0ec203fc2dc84ff01ae1dcc3b3877708360e4423a87770dd62f6c0fb80eb1ac61d120fbc6ed0ec61d541228f7881af03fc3bb85b901fe035c3b087910ece07dc2a580450fb20f4c78183d909ae39f45a443d98fb20f4c3e487c70f86387c37486c50ece391424880190916004c0e3855f04ee3c4432c8b3f0f460a8c0c441f78fb20f4c3b382c50922122c2ad8b4f168a151c3ee40d78ec203fc2dc8791008a3c0c3b384910916035c3e387e709ae07dc2ad87cd0fd907de3b085b909fe03fc3c8846901ae1f943f387c709ae) (ReplayFast.packedGroup 6 0x182400281c70c023c1c13740618fca3e1c2a8829f0baa181c0308efd045e08cc125818505e3000c6cd406188821f542588a67051e10f430086070baa1f9414f8f870aaa11043ea84b114ce0e2c17880610f3a151421582ff0b1a0f240a642ff838a12dc2fb83f3196623fc47288f3015e0e0c7228d9305fd10ae21e87e51f0e15542a88545053e07141fa87151626167c1f9c91511d2240c06b88f680c31f947c385510aaa11043ea84b114ce0e2c17883f308220a7c25b8119038a18042db842b02921be412580611a660954486828f0b3e28da178c7e51f0e154414f85d5096e07143038601087a322417880f90b6e29dc2d180f1155d29de4868e3b12110bc61788421178e3bf41178233049606121c5c4b10fca0a7c2ea81c50c0e180421e838b19121e5c2108bc71dfa0afc1174797916222d469888ae871712c43f28f870aaa154425b838b07e610ac0a482bf0df31f9414f85d50c0e36742ea87e5053e181c77c8f8718521544300800f000e06143cb8db702da09ba1f9c29f0baa3dac37c82f90466003c5bd438b853e17543038601087a1e7445888a9115a0a3c1c580af07e5299e533885a89631f947c386071852154414f85d50c12180421e87c91c7a3a0c1268be516f63be42f6800f000e12c47e281851f6e36dc06c885894cf1f9425b81c5023221b47c38555053e175430386010bee10f46598dd110d2219c644879d883e1ebc37c879c94af0a240bc8c90946714c404c835a945f04645e58dc28cf31a5c33c4a2982323742116c22d1a81286e1d48896938f0e745c38eca912f117423987a30dd521ce2cb87fb883230ba3fcc4131a651fde0bf82308fdf03c44694005800a35523f6cee719f91fae0f589fa8fd3117467a8519010a378a3f3c08510111f96300826a8f93108c3e447d5858e01140ce80b90aaa0dfa3e4c2d90b5e17aa381c71305761c0a3cbc9df030912de25b8797038a181c41f87450e86213471d88510b921f2441c82a1028612ec3fe87d503ea21040f587e5109e0ea43e98ffd046a1bdc42547e5907e071425b884d1c7621443ea884103d6181c0fa8797054212ec3a187450c022f94614855105121f2c11a823904de20ec0b68ee48fab1e5c25b884d0e861d1441f81c51e263854422884b074b0e947fe47c98f2e071441f84b7109a38ec42887430e8a300c4208f131c2a211442584190b4630ba25bc797038a051c41c883f096e21443f08c03108112de3cb843d107e07140a388391cc6210414f85d50b3e1764303860102921ff43ea85b71be216d425b84b1083e1ebc7cf8713194e11644238d670f911e5e3cb88428fc30a7c12689bd0c0e180471a86190f8a41c42dd47dd83d62cb23edc5c9087a2a042118b9707e20fb42f5859304a200ec26f82d901c20b8e17184fc8fb3167c3eac28f16851f3e15f8b328f9b0a7c2ea87d91f0d1f0e7c385550efb0a7c2ea84450286043c3ec814120062dea0e2c601038a214a319c24d0f862f7a249cd6112750b6625684ab07d907160e284930f2e180446d82d910de051c48b84510c6623243be86eb0c02051c48b82a109763a1c490477d8bee323c33cc28918e118ce300879711b607147c342d98c0217dc7c388c905170a2c33c8c70838b124c30085f7038a1f3448b811908a21f3c49087d510de395446482d9083618cc31b828f08e21ba415f8ba91e5e08ba16cc6011242046420d886f1956243c2288607088217dc21e81e916f63bf45e38405084223ac16c877d120a0de41c0828f08de1a7c131477d883611442fb838b08de1ba434b828f16e10b6600a800f0c0221bc3be877f0c0e110421e80a50fb623e43ee8ef505b20d741aa836f019a02ea3eec015001e155c06147db872e11bc3748ba91c1d1f5630081c5122e1f3c490841b08a20464249877d0efe1f3431b85450c0e110421e87d503ea2dec77e814316da20640528cab121e2f1c21088eb0e961ba437586c517b640840938cf5120a01fc47c855906de0b641ab47d58f9a18cc31b84930c0211143ec88c91cb61f523ecc10f04660504117824b1c7d1f5630087cf1242124c3e6823b0fa70afc59547cf8f9a0afc300877d0efe18cc3e786f7888a10f42118b970be6130437b47cf8c02124c3e681c5122e1f3c72d88c90c0e07d431b80f9121e1f460788e5e8f9f180408c877d0efe18cc31b86070c12093470a8f131df2243c47584cb01e2126c3e7886f028620641148b890e951f3e20984510ce22fb45ed85970dd617b423784e5074624723e6c7970c02236a0e2c7970c02236c31b86010efe1df40e282bf0c31071621e8601028e21bc08c84930c0e1f340a488191b8619cc5ed822919ea048c48788f900fe107c5f183ad03891f3607580f10f5e243a3e5c2bf1645071631986070c02110421e8bc707ae12cc38781c506b91f2620f8441087a2e041ae8e6b01ea003c0708dfa8e1f11f421e859307da003c07082d71bf50f5e21e86011cf60f5c31986070b6a31342c984c901c2103a2bac5750e1e310c04c8d748f8f304c3a54775851e2eaa3a5c45118c9124e30088b686bf114424982b481bf037c012835f02b513b6276874b09e61dd2276c6070c122f9427688848f8b172421381690f8712ac2f947b983d6271a3dacd3f1c6e40623d7c41f178d1e9600e800b058a03d475447a388ba17dc21e8bdb17fa))) (q (ReplayFast.packedGroup 6 0x10c07c83eb0fca12dc08c81c50c02042c08887731212168c0788a9507e63c4c2db4111828e1f844338ec510d9042e02180f907d61f9425b860703ea042c43488c312120a840f587d08217051c12e811080870fac3f2860700860e2c085886902fa07d442e81eb05120af457c417d8fca10f4215886d057e0c5a085c38b07d600c43f284b7038a046422e86070c0217dc21e834b0baa0a7c21582ff07ee0f5c48a828f0b3e329c38987191bda2ea434b86bf03d2370c77182650bbe204c44d81b91106092c0be8ef9045e05fc204810b189a3b4c259816d03b90f5e01887e5096e071408c845d0c0e1824300843d0292107c3d78f8701d60f5c092847d0cde157c38f8d67194e23dc3ba881687ef181c300843d122605243d7881501d628ba1a5c38b07d61f9425b81c5180604644618149083e201c1a58dc28717010c1f580310fca12dc0e2811908ba182430084410bee11ac1fb838b0fb6108c2cb84b10516231444b8a1b07020e741d18807117e15d445e44b190ba07ac1448dec87ef010c1f587e5096e07142fb843d08560fdc659886c87ef0a7c2ea85f7051e0fdc080cb33096204041fd822f185e07a410587b4896304646fe81310ce607f4766442b8f4a385212ec2bd057e0972021c7e5028e0a841f58031096e071408c845d0c0e182430084450856244c3b984b1122a167c65387190d7e177c44184df0baa1f340a1810f1cfe092c5bd81410efa001c5908eeb00863b9c27144df83ea1f7446144b1828e1dcc15085f70b9212ec70a86f7118608d412881eb14ae220a215c1c50fca00c41f5842b0542181c2228441087a1f340878e7f16f63bf40a0877d003a38ec2ac836f1c2a246c77a8b4d1d2223da215c7e5054200c425b81c50232181c0fa87dd118a10ac2118a1b0286201a215c5f71966231a1f5c7e5087a0fac15084b108561e9470a88a5097b0a2458a442b8fca0fac0a388b10fca12c42e483eb08560a8425b81c508ba182422284410bee10f43aa88af0826271c70e88ab0dd62f6c5fe8f8d185a185444685970a2e182c25e842909be17aa25ec35d0c92077403a8141057e2f62258c3eb08561f940a381c5096e117425888b1116a22bc20d859d1a863872258c3eb0fca051c45883eb08561f9425b81c509621f940a1880489630a8408c845d14360ea42038411084211bc3778701116a22a426b8dc50ae510ae01888b287d71f9415e8b15051e216a18bc7e5096e07143038601087a107c3d783171f0e2c241eb83eb05b2176a1fbc2350f9d0fb608c845d1e6a350212ec4270b9218643f090388183107c2c9403181821f9401882a1096e071430386010f8607d412e83ed07ee1dec463805703d60a243da87cb04de28b4103816d15810fde1f686070fca00c43e181f5028e0a840e285f71966230c0f5828904761f2a1f6c25d0fca00c40608147096e07140a183ed07ee03ac69f8bdb0dd622d47a588b087ef22d42fb843d1162201420d8be71a6210342cb88af1eaa22aa1f6c7e500620a843aa80578c0e1824614805684bb181c3f280310f8607d40608601090a05747c185b50ea63f2c53f40c18fca00c415087c307da097421e85c90fca00c415084bb0c0e15540228c290f922f941f685510f86051c25b81c50bee03041288db309723b92060c11907ee1fe406043f791820b6c44043f39c2234ca1f6c7e500620a8425d8555008a15142e48147096e0464303843d0ea622b44588c2902861f2440288af072602ac7558e1f01060214374888d11561b1429584fb07b34084454434b8f4619ca177c66504330fec77f40c191860b6c44140318062071430085f704de030410c834b05de0e2e1c5886910da1d0442e438b9806231c65988c285df10f430082ff0fca181c0a48c89083e1ebc5f183c505de00143f68f511e110d2e060821900621f9425b81c508ba216c45a88a51fa622c40a4843b17c60f1440288ad15e622aa17fc01d00160b141ec42ef887a18043038bc71cf618242228441191616d46148c4d0b260fb431f800701c218d470b82ef06960b8210cc0c10fca181c01884b7087a17243e487a508460bfc3a98be504310bfe08c860705fe373c15d84bb185209765028756843330a46e782bb097503063f2860104de181c01881f5096e071408c845d088217dc07c80c10faa097410c886710ba0bfc07881eb051231c454d86970c6e1c0a10cc11905fe0a3c30386010bee08642dd852b0b0218dc60188c1061b03c454942ff8ace181c2fb8be509da1d5c16dc23903d6295a10cc5ed0576086414588c084bb11043ea81190c0e216c1478753114a2f9412e82bf0bd9097608287530c0e180421e85bb08fa14ac7028581070215142aa88ad015e390c72088a907ee32241c388b0818310f412e885b023222d44578797114a105c0a48c89087604142e18805115222b4060812e84bb181c0fa86010b6e044412e88c7121a07ac07885a31539097608c8e631ba22302088c86d10ce1a3442e40318fca0a7c0188061857e26f2019caa91516097454e40318fca3e1c30384410faa30a42ea8061081218cc21e8601053e04440198bc70b6e00c42a88185057e3be2018c7e51f0e181c6148601057e277c137852b02da162425e81b700620b6c06c830d00b900ce3f28f870aaa018430384410faa30a42ea840901f2042c07a870f0066) (q (ReplayFast.packedGroup 6 0xa6c80544a7846e09d46948c7307f60fe45b386a2894b152461c40df8232406422e8d411a7e2df467380de890b0ba42fc8484892f117c20f8df305b20972242c29b015e35a223fc4851e1609721fac0f7064635921f7c41f0a7212cc12e43798fde210a1bbc98108e10d4611e8243114906460ee857703210d3e0f08ad286932a44583820515ed028e16480a2863f0b1c164837700890bd643d887f01ae21f2172c8b509e222a2115c4530ec5089e2c284c10b11028e16380a30089085619181191c7107c61cb84a483cb036c17a858483ab11042a98d20833f125c2e8801f03e21652051c3bd06f101c60178ea31c3617b2015c02b00e20af41468b148057085403882130c12028c13388b9034a03e40158543057a3982051c0710c12099c0158c7b042a3a4c216819f0842028c45c891902321144451892311da358443881431036020c67d874a8147099c01580710c12342463d842d1d26028c458419f88ce31ec71190508147114437088b480e3099c0158c7b057e0af403880a31c5a0b940cf90511ce2223a0cfc26700e23bda051c26700e2223c1338071005631ec15f82bd1dee119c0ea83ef0c9a39c2038c0a3042a067c4658267005631ec2ef864d05ca075415e82bf00e2089c10a89231222105c6dc891083ab119c1fa41a581e224420cfc0a3052200ac15f82bd04ce075418f81e5033e069454987cf045607f431a8a4e863f0af432682e5045708ac54942e5869e120477e422b8f9e082c58941e58f9e2ba40ff81fd0c662bba0eac1c1037e11fc7f141a59c5a182a0cfc1cf0c16187c58740a384ce223445282150056099c15e82bf00e222d405188b9107e17f480e8c8f0e4a35ea051c215052222e2038c0a3034a08ac3268070814717342f685f30c9a102474140718b9a2f64118402b84ce16ec446802b057a028c578402b805607542c680710146099c0cf81ca83ab01c40518215039a2b940f28b1e833f2d6c0cf41cb83962af20e6c5070aee2f12051c0710c3a188c133850c80e32c7403880a315790666253819903a227720ccca3d039a290a038c071013f2af457281cd163901c61338070808f165c5ef402b8056089c10a82bf04ce027c023418da00a2adc74a8a7c82cf0054003809a813f228c4458167156e414c4918069122203e40788a7c808f00ac10a88b880570af40158291159500ae2dd8267111a16ec43a809f0c6e16ec322818d0332187430f8623057a099c023802b069228c20cfc0d519b900ae14682930055011e31181d480570d44172819515b228d43d4899f139a1e9c02380d50056067c18f4637813e187431182670a1a072e57281cb1495028e0e88a4a813f16ec31b8291057e0af41338aff0146330c3618a49013e0354518819910e91b0e0e88b0e81470af43028b0f03a2073452480a315c518de2dd82bd04ce188430d8645052221d40cc8b0f14620744524834981aa337a0eac61d04ce2d6c0ea8637069116ee15f85bb0cbb197458440e581ca198a32ec65d1579198e01680f48cbb082459045bb84ce16ec15f8bb1174916ee1338645057e16ea322c2bf161118fe59d863f0412082c542463f954e0834564460b8c162bfa31bcd870286400218fc10f063d18d625c8e088c6738b4544460b962607fc57c4609857a089c303c2911629177e15f8267174906960d28c22844f085442a4037806e089a2edc5fd05262aac75a81fd0f9d16ee54b8ba5040e082c55e864d1641163615f81b68aeb00147ee8e4682670ea41478132895712245d6431b89560c6a099c0a7023604cc6138ff28ae704646f645598516222228fc03106a513ee2e484ed806218ea271c3c30a6e0d62145c28b10ad137e62e8b5e896f113c765839d1bbd12c613a8c710f363f42145c877107617ec1458874886b147c3228662885700c45ba41018742146408043f7864e347a1f9cc3306190fae2138d6687af021433686c31b1233d21c5c2b50d461aac60c8c3f1cd10dbe3528d2486973d6c157434394a22b140e58aea864b1ee44e24215857a085218bc27705120a3c4d241d580de0752189c313062e2bec0fd8aba862f08240ff8ab486272c1c55b820315ed0c3621485c91a950ade12182b685ff11746ad425d9d821c8c5e0424b81e208a40e2cb8b160105fe44388831ae22222061ccb9027e030a0bec84f0a9621220b1c5a50b290446234835a8217108c2074101886a10dc69d834280c304647a74043864a0c4c20989148067164c07c40318fca00c4019829f00c100ce018875300623e0c0b0815d090a058c3f284b7038a181c300804302020f742d180f10b7600cc15d8a7e8203046422e87570ede1da41448f6f2019010e08c845d0bee10f41ef87570ed20a243a0900d20461de2018c7e5096e071430385f707d6010c0858101006207d41ef886711820a843ee40318216010c1f580310fca12dc0e281190ff217dc080829f023211742228441087a219c485876b0f9a050c0878b7b1022050400383a91c76029480187e90cba2434478807f1e2612ec1b78dd28203046414587f91182175414f828b02321fe44608e3b121a093414781008217010c07c83eb0fca12dc0e2810b022205f460188c082fb11740788a2f1806230c0a4880682230a7c30081110fc216dc0be80f10fb224320bece5d121a0a3c2cf8aa882232424147830c8217) (ReplayFast.packedGroup 6 0x19ca09bc0af026d07b60f683bf02320fd46b883cd10c2092c42d43f588ae21a420984710dd62f6c114885a877f0d8c6b883bb01a60f7407c8a9714da03c405788ac86cf19dc45685e111510d8e156814e8563229412588bc83db07b4437852b10d507b608b81ed1a4a1a945ed8229116d07b67258d591165044625b886a804b243401285db018e04444888867022e06bc0a7843b11fa1ecc5d486a31e5222ba088c86705062daa025c3c51f29009648685db018e06bc1fa8277004a24240f68c7f118218cc6a3890e804b09dc21d88fd004a243c6a381451a32230440888e3047e02ac174838f055e0d8c35188f10d8a31ac80b8366804b10ec47e82770ace0094460810f0546175473f8cf9087a11140a28c8902822044471804b071e103c23b8b40804b09dc22e8cbd023219342fd90150d461a9434b8bdb17fa2df469f8d410c2a00942cd8dd9022107b63618908818f242c0f685db018e243411f85c31d8e219c13e811905621a943538bdb0d7e31bc47181451702204467a88f0818f07b42ed80c7077e230221ac2451db50efe48683bf10ce351c1facc9d12210efe48683bf048a22ba1dfc2790232118c5ea82b308021a8c3538ba90d7e1ecc63788fd0daa238a0f6c5db03da11ec48641ed835e230448486e10c8903ce2fe83f4818f24342ed8435118215c4487890b04ea086c2fd8119047e170c22e858b18e61a8c35286a70d521a5c3628bdb17fa1afc32d8701203209945be80631d96185463781ed00ce01fc01280f311e2145c471865f08c20efc3298d4f011a031c47e45718bb610d4460847b98ea2422063c54b072a02ac2b88365018e145c6564435835e10d4235847b00860cc44698c5d06ed10d621a890c8b0b30641f04435921e06bc21a88d3042609ec764872517b6323c2c24435835e10d430588d28c331b74355460b9216243c295cecb201e1c7a21ac90f122210d4478852b0bb6242c408890908c2219c15185430c1623f41ca82771615182e22e85fb0232349413b86a51eba2ff403f860a8bb706bc46945438546043c2ea83bf08ee33e473f8445206a103a295c1af0a56176c2a1460b9c9a353a2edc14510cd162e22e8ccf1f19150e4dd82a304ee2c52295ca09028a26ca21ac1af0426234c14784351a49139e6fc8d931bad12866f18128835f06bc425435f8a56139c2c44295852a2eaa0d7c02b06be051c1af81af11e2243c433814915ba20421afc84b1212162c015835f0a86128430e435f915e243c4338d07180624441af88c08943182c250458b8b1600ac487458b94ee22ba280ccf51b2e199227ec1050b8640b2275c0a905d20e3c6ff448d8e26306478a4373994a2dcc78a41af8b1612340d7858b12160af4635840709d900de2c48355006e0d6a02bc05706e506be2c581af091b0af40a380f910ce24442ed88ae835f162c2b38b81035e0fac0a482bf008a0af40af41af866211ec015803106a61404275890f115e398c460415f884e18642e487c5002212340af800902ba17cc27e805d035d03de26b854719b203da342c4d70bff0ba434d45e3874e336a2c5c33108f624222a9c11b17091406484814710cd11ee0dd884a818717543008f67171e2274061863a886b1a8c2f186a481bf10d45ed8c8f17fa0a4406f44358dd61c941488e6885d710cc1b241078bfe11ec08382eb0db50cae22886848623020c7ae411184ca098c28184350b15030e29883c90132061c08883110b120cac06183050a0113ae5018a27180627a2188c3c90a62061c188858883cb04647a941bb8376079427585530dc3084c08c845111a609dc69286a30d4a1aac61a869717b62ff461f886701be31fc1518fae8aa7234c48589110aa6412a275c1bb03ca12841af890d09d622ba31bc28f0c671ba437585e38d2e2f6c2c2cbfd01bd13ae6ab8e3b121d1286228846b121624442fe8d0b0b0a0a44392872b021e0a746478c3f0942010c23844a19d0607a45b841e5837623c431981e50c6d06f625085fb0232406c80c826502b606f42f141e58c6611ac469827703ca243466688ae83cb234c13b8769023213ac487864d113207940a9464588a2234c4888c77121918de48885fd0232114446988af0aa61e4462f8dc1024a11c40fe83f917e62dc2319c6330a3e11444888d9f121918ce1af860b9c7a238c48885fd1a0e0a44433810f053a050c741881103d21d2c69a86e88aa709dc1488a0e86bf0a7c27d41bb91e218cc0dd88c102321144469890b051234941af86ab186a204461f88670bce154c23941bb8c6e230430e82890b9200c430588af1ca2099c0f58867113236fc0dd8ff70ce518ce31986448d87243463a88d28c8b1914460464da0361e6c6924645915e129c469461d8c3a24420f2c3c90a62061c04c8c170b12192418881e503b918ce3198637918211ac021845108e21ba45d4861d122236fc457890d10ce0a2411d82a10f9d18ce478861d0c1624443b484ea8c47244468088ae8c17187430588ae8c3b230468488ae8c1723044878911180617240188e5110cd18260188dc68bbf0a1415a86a30d56306461f8d79196d17466ee86aa86ff0dfc02243c187823c722ddc6fd0bd916563758c7c8b1b0f2442c45858a92219c14d8eb30dd231f41fd83f919c637f22bbc09319ed154e1c888e3075623f22a1c2a109f5143604181228967))))) (q (q (q (ReplayFast.packedGroup 6 0x28322b7c5f918a2229440380f10b460214654812289e341dc13684f1103223ac45b808501e207160e2812289e3090c2cb85a31b66229411a8c5484db23e4455826d117d0f3e22b8c55117a0b341cd83d719950ce640385ed10010bd647c88bf10fa17e42f6424388ae30040f788bd0e3a1b5c3b141bd80ca00040de83cf1a220f3c12182f50672165c45880f104f617f408c8457055a15bc379806309e20fe43328c1904d218c429786b0867317346a6856e85eb0f3c461902f1161090e1e7827b05ea22c4121859701e217f408c84570de6018c1fc8e110cca3f3c60c8fc8848722c407884570672220c1218d1c85eb115c461857b0b2e0bd4458457b8ee61dbc2348cc90c0616ec11a8c52879f246408c84130a4e15ec172c8fb05ca206c1e785cd1a9a18ba1e7c119055a0f3c317457b82322464209852704ee13da293c5970b162fb227bc52d08d21e1c3c18cc90882180c2dd823508ae0d2c60f807f1b750ce61278db2837b019400083390ace17a427b852708263cfc1ec81bd0dd5149e30c88b08673149c49241bd84f604642fc845717b6323c5fe864b16fa34fc61686b3067206f2293c8b907b2246227bc4f70af6149a27bc92512320f64293406580ca0f7407c864d152d11ee2a48b1e80cb01940009011084e115c2c5847b1172232c2e6827700c62f6c35282af046a090c2f785f31116165c27b8b6f082a23b223dc21308f5191612785ee80cb191400080651a22247a322c91300cb000480880648a1b14345ed86a50c8919460f48e9a8c9b03c4459464585023f4223dc8b908f6232a317c8b911f6092c47641bd81da06f21adc00108ae162c0f642d3871a0d641ad82d31b091876230879286230c4414c45bd875a16f2027c40f099a013a30cc2850bb51436286829885ff03c417f45858b0a1c4a305c2771975162e07888b88a6b34f42c585348bdb08f462845e99a22245a2f0c91716be1ba460c8c5b1191019622b89190826019448c45db88ae168c7ea8e2a8b732fac580457b81e208dc809453590d221c4437906510b914ae2a482850bf23f9a293c8b9116e22c41408c7889eb15241428fe6850703c46d641b3850606ca25fc44504d10f9e27a8f3285ff168c17f43bf806233e209bc63b04e604da1c6c5350a4d0b961cf80851d5504d623e84e91dc901760ef8a408003000445a80f1055a1f9408c82e500ba04d4337871f071a21b46ac852b1242165c2318b9504d223a4222824b11ed0e366a3862f12410d9e05782e9071a37fa173c3ad1a9d0b9600088b508f6231a0d9c1171e8d01760008c5d00b904d611488b481af129c45a405d87ba010c22b84711229000600082ad01ae109c25f907709f609cc02e812d022e33cc23181b3026a089410f85db0b2e0bbc45688ab116e17ec1df4135855a1f946e3854509f609cc7d682530b2e0bbc45688ab114a04d4057902b06460d9c33b88050d960b9c2dc41b38002035c02e84fb04e641dc25f842702d2373c2cb84d305de0b9445686991155017615684fb04e641dc25f842708ae15ec11a805d09be33cc432886308c60464191886f055e17ec30c405d855a15ec21385c91f5a0f9c12985e9028a12fc022826b0af23464008800900ba06ca2bdc7e51b8e109c6e7857b1ae209aa2edc4bf008a109c2e4872f0022335a1f3cf6319e50646096814e81af13ec15680d70546053a06bc00103220ab412982350fca371c2aa804508ae1e5406b859718661d4c1f3875681af13cc15687e51b8e3eb418684111ece15542a282ad08ae15bc06b80f104d214bc2c483811a35035e45688a901ae22aa2b7c8b111ca23cc1a8c119049506461a8819085eb0bd41f3c0f107cd0d462cb85c9183a384415687e51b8e1554022879518662dbc3a942f5916208dc461419187ba03e415687e51b8e17b427285db03e636cc75285c9183a153c2aa854509f609cc22b87951ece09a42b782f506a206422edc555008a3e140ae8a7f0ea5064600a8007038e05d40c8807f0b5704641a5456f88ae22c4461888301e215ba2cdc2c90fa9162e209886885df045c17744899d1e1222177c22905de1bca244c4630b56189223bc48908ed11ee08c827508f515c62d180fe87cf07ac36f83e70d0e0fec1fc8b668adf018c6778d148a57045c22b812519d22fb2247c28b13950f6607886e280030ab4000848f02960f6426f88c5023209d423d88b287b30ab41ec814a8a0b35c41c08dc90a8a2f4413984630c02109c2e481690ade08d476f43d98f2a417c6b883811b9215145e8827308c6180421385c9056a1a8c35286a90d8a2f6c380856f0b4a16ac08c8229100a1d4c67a8557115622b45c080ab07b1137e15184fa891f0004161447b845233bc7e842c3855a054a000c001028a0b0a23bc48f0abd111629b8cc2887b02dc7c7430f816e0c3a161c4df058603c445842c388ae07b68138062800307b400083631ae20eec1e68381084e0ffc30088630b92045c46f88ef05d21942000c1ed0002109c1ff886311f2356445540ad84fa0ad2000c1ed08ae0004434841300cb3174238400189be045c22b89170ee21db413c85fb088a03b4077843d06023d3469287510d46019405686971bee000413285050585111613c8117024a10f65ed86a505690ffe1e38b7e87eb0c8c0578dff07fe36521b3cb61179a0d9a1dfc7b31e32) (q (ReplayFast.packedGroup 6 0xf341e389a71356315c4d440c9842e013400087950192109c6b885cd08c60ab40a58b9507fe0eec478886712160b8c488828711c623f417487171b621b3c200867b1bf90b8e08b860111c60d9c47e40c980020324026800110cd0b7618282e282c73a4c1628b790b5a119c21185c91b9218047ef87c90bd6141c5f48c3d02c63e0c24d42b58b92182415a830c8587216c7de886e856f17243048fad056b190c140c4230b5e13942f54279883211c2136c3c9146509661c18d7684ab22e45eb88ca847b0ab421540ad8bf6046422880ad0565085e026836283db19c40988bdb07f61652064c8c117ae22ba04bc39d1f71013600082ad009a025c3ca80c903da060674985ad20e2118c6b885cd021e2e743e48181060609720f6cb791d2600ec07582ad03da16b48388d7108c6109c0348181046a19842f585bf042e232c0ea88b8842f09ec7be41818b5a1c340c040c99ae20e042318811042e351c11e90771912410c478825508b6021418080c90cd508f648882772096242a10bc8111ae2085c83b83b904b223c40228dc90af2151466887de842f35c41c08427047a172482f8bd11b92180424482730a8a22bc3b488c1121607ac11b8fd10a0a1a8c2d2868f0d2e1b143a4821718e2097c47e81e105d50966408907711e2021422d83010cca1a5c31188c0847b24444088d71047a231408c827b056a40ec352854717b6280467a83ad11e108f61408c9b18b507b60f6845f191241dc83884270b92137c3e480311f5a2eec2d38c2a83db117c2e4803109f618e409d813d17260dc422340c98cb603220eac275096233547e84181847a12fa04bc2c3009b05140268001012e1e545bc80eb033a06045bc8e9300760b142d684670846164c7c18fdd1186003c07085cd2022244c6a6872f0f920d1c1de81d483032de40758281030206ee68488b0833b09ec0c0c4510bfa3704031417f8b9a108c0c0822e812f06ec48481190bfa09ec198845b1b820c0462f837708e60fe419a8d6c809b0514000804d0f2a24644888b7901d616b4228817f1172018c13b8bdb0d4a1bac15b80970be2222a0c0c233049e0602056c6a50d5a2f6c5fe84391e6e2df2026c04d00021e545e882a3055a07b446088f1015a067412c84a7115d09667f48dc90a8a2f4413989e70fc6288c7e883f30d463d2450f41ed88ce16b45bc8e93058a07b2056cbd1054623c4484845b121623041ce85d1015901360a2804c847b18145bc85ad0846164c7c180e11a42316470b85ea83db3e0c0188cf90b9230f431c8423172e17ac2c98c4904a6047421f41bd899e0964621417f9196129c45c404d86620004156804d03762de40bf80eb03da24620bfc5ad0c0212fa04bc45108e21064476404d86620004026817f12322494228823d04ee09b2026c331037a09e40188cf908460b742cb85a7009a025c46482e58ff622f204bc45104ea129c65d88b6809b1194386804d0846133c16882431f06126c04b8d7285bb11941f880eb03db11440f64279922e09dc22e823d04db32ec125c0eb0b2e3ea2121c3c31f8108f622e81ec837b00040ddc1bb121105fe0dd8a2480cb115c2dc404b88c2012a000c00106b6019445a40bd8a6e0b9a032c5fd04f603c422b80630cca1a5c5b88bdb0d4a306431582b307f207fc5b74001837a019400080bd04da05fc11a8457047a045c14384c31c16245c213907711f2090c2e6824a848708d4121823c84db0ab4438811904f209b483c89190826149c27b82e484db0bb4438417f855a05fa125c8b705de092c2cb8d4b11d5090e26188c9179a22da11ec86f0bf2216c1ec8e2b05fe21a41fc84150e4a218431483cb181d02f603281bd055a02f40bfd079029d02f605e82f5050e05fc2e6823d084e17bc2cb82ef17e222da11ec0bd05ea08f43908916847b30942f4417f80ca06f405e82f5050e00041ee82ad05520ce42359077062a090c1e8826d02fe37bc7d182dc82ff0a1c22b831d119223ac47c817f059a08f4598431d850e35ac69e8b3d16820cec45f426d884e136c22b84f31f7e36cc18e85bf0b8e165c5fc826c86731784612853511850bd605e800105db24946ac88b8817b01940de8001017a173443882ed04f621bc1c5886885db109c83b83151b320bd205ec065037a000422b886f10e2217417680bd18010bd622b886f10c61d9443042ed90de315411e885684db13cc136877f07a238120e2c08503890ac614282b4842b326c1e941bd80ca000422b81bd084e41dc0a287951a3235c423183b90562173408782ed0b2e0ce41a8808505ea0f3c0788123038a199410a88e086a3202c1a888048673237c35788aa856335c41dc8d1920ee0ce41af808505ea0ac481783cf88ae22b408c85fd1c520c02158c11905610d7e40d8807205e201219cd07711f622fc81788aa85eb115c1ee88ed1df6241c2c5841507c90bb60228cc70bd613942be86251a4200443974243a0ee115c1218315046a09b417a82ed1032232404282810b550bb62fc8339010a046413d834a848741dc213826d05ea115c1218819119222240428281047a16aa121c4570bf2090c19c8597010a0f3c11a85ef0b7e09ec1808c671ab909b683b826d07ba13cc2788315079608d42b78819119222dc04285c5050203c428681230cca19ac2c4858706be306436085170a8a0bb431889050712) (ReplayFast.packedGroup 6 0xb0c7958d471f350756056845f055a2e5413e845f028a085c20f81d5000209141a880bd06710756000827d08be051412282170f2a107c02682ad1a8e095c15480bd03aa201a154c04d055a095c0008245117e07560ea81eb01d63fd4595427d828a0004122821706761e5440a88f508b602141ad8d470232231413e834a815b085c19d841f08be000405682ab116622ac45482ad08f2052c1dd82a8855702b41868627055610d4000430d815a000410b833b0f2a107c22f804d065a0cc430084a90b6209742cb830d1e462182186c41f08be1e5423c83810002091402682ad09ae0bf459b86a704ae3da4186433180020cb40568245042e107c22f887111f623b41cc82fd0d4e3db2196c0ad207a000419d8795083e117c435891f11ce045c300847907020eec48082e91ac2402446240ad828a02b2154c705115902b6000833b015a22cc45484d7042e22ac1cc879508be01341988805010a0aa481b88b8855312a452c40ad828a085c5dd833b0f2a41c420f845f015a180423c85b107aa09742d485570c7218f42058c8b027604fc19640ad815a000421a82a8815b0aa410b833b083e117c40a88f511ce0e6c40a8001048a0a1405642a98002091419d88ed0552206a10bcb8106be085a155c33b10d60aac48f435f86be00040a28361048a20121b1c4d7166d0d86026800108be1e5419d835f028a0ab440a880b09ae0d8440d84a91a8e095c59b43618b823f6a1afcb81055a03141af814a85530aa448f435f845e1e546a3833b00020d7c1228f9b1dba411c459435f845e1e546a3833b00020d6c1af82a9874e0aa21afc2ff11d908be0008f2b009a0ab4117435b91661c2448f433b80020d6c12282ad0f2a33c419d8d4718d2051420f8c6b1f363e74402815911590d6e156879519e20cec6a3814506a20ab422f841f0f2a32246358cf118d211e419d8d4707020ce417f88ed173e241a19dc0011e56107c22f879508f231a41568cf1028a31ac6449071009a0cec300852904ba16a45b28bbb04ae35247bf8c2b04e604ec09f8c8b088e14541ad8807100a07ac5378b2703ce2b9a1adc381015a01341568257117e22ac47781eb015629ba19dc2ad19e2051419d835185fe206a19dc2ad083e117c678814518d63224198833a867b2d5c388433b809a0ab412b8a53010a0ce617f88fa8663107c22f8e6b013a00142ad431d872a1a6a18ac2e313450c365b48000860b0264271430380560df217fcc9f00010bd683b831485df06bc4b742ed98fe0002026c5d900990bae2a8854f0aaa011424d42e79b92153c2a88fe9008a2f82171c5d90f61086e13a821a85c308fc42e406f80de3d42161cc9d00010ae612288b681af1b2c06b42ab850e0004122880316d238bc07586a707f62f0435f84ee8553000422f841f1b690a0626b83a71bc9085e20f821684b331ec21640ad810a116c05682ae846702ac4dc4001809a00041568b5d045f095c58441b3815606ca10ac2d909f102f604283a108b60ae4056c6a50d562f6c1eb8da7024500060268001004a013405e80ad124106ce2a68285056208547f386a307fa10cc5c140ad86de3fbc05640bd809a000401280ad083e06cc05e80ad042f0ffc81e40bd855a02b40d98cf1017a107c056804d055a118c491891b11ee21b430085d5022e052c23c81371cad06ce05e804d1a8e248a05ec1b3017a02b420f8c6b009a08cc10b40bd815a107c0d98145050a02b463584630c1a013448d8817056213d43518437085e0d847ae8311120601fc05e41b3836601341178233894a21b2117c2ad015a33c410bc04d123506ce0d980ad009a051440b41b38366013448d82b109ea1a945ed843719ea23da0d9c0ad009a31a40a28903102e01340ac88f6833b029c620416994721a8a06bc32304b102b6056804d122a248c228879104f617f40ce88b503fa2dc434e8c8f187e1c946c740ad83660ab406b821702d2054c6a3810f05461754109845100020134012892104ee0a04319901908e207a42088419045e08cc4748235009e39e405688f681af05a402680d7118d0a5e12b8b32850317ec2288001009a009434e8697187e19b4389847108e60c0469f8c2d0c2a104419e80eb0b2e311447b423d858e0b241bf4217842e06ce0b48451009a06cc436421782d2085c228804d1246177c48d421782d201342288001018e035c463810f0baa246c13b8d251a4e1aac20c8c3f11d211cc77583911205035e02680d682d3013448a40c98b920a042d3823c809b013410b8169019108f62e48031185505a615680d9a0f209aa064c0c901b216b43ca40d98192085c02680d908be109c1568bc102d2030473980e1055605fa112cbc11d8200ec213823c82d3173422f842702d21cfc5ca87c909f6093c1128bb284ab11742b9423d97c617ac0a583c70cc1036610b80c908be109c02682ad055208f46b885ad16f23a4c5ca80690296030401d825307fe036400782e11b42195423e8e66847b0954462823d052e2f5c4f6429796c219ec3968c15123d095611e825511922d8433d872d17ae0a5c4f942558e420952154c2170192117c213804d055a0b0c6b885ad16f23a4c5ca80690296030401d816304a60ffc1dd80e31c020b846d0847d17320aa44d78ab310d50b0e026886b0192085c02682ad17c6052c161842b10e10b0e16189ad0776))) (q (ReplayFast.packedGroup 6 0xdbe4d9800112650da64d8800112590d9e246861286c322dc11d88c886bf15dc1ac435b9f422d721a8c927047624a2149c29310dd0d364ec85b701f22a92041c51b01062c14523834d0a7d06962c2851903490d2e26b81eb16490cee0008c9f10550ce60238842866f000442988551dae20e2198cbf506610bbe01282ee8663115478b432d942e00044cb431d805e05d218cc00703e50c460168d9b1d110c36017830c85570aac268430d9d32357a0f8c41903e101e622380790ac50c06413800110690bfe0178eec85db0de445342e18002213a161c9c90002251a15cc4af0d0105067fd80da821b04340a042ad8b7a10146b3428b85162522155c4050bd50a6e6f08979051a256a140c2770512256a0f7c27703dd086e2a4821a84e32e443ff40a7814e02bc412422f9ebe2142112c9371272135c496421b9332152c4c441ef852225e20f1c823015225b20ddc71b1d95069622c8fb28253152442a410188ae328436c86d30cde1c6409484371e2d01960328eca81e7117428c80850201011e02380f3030300ac0bdc1c904dd04b60788aaf0b46330449040ff9ba2229a079c04d008d02b60e48270809b07241344047808e013448c88b10302245c14986e517de224c389820503dd01965f78712809b011c026860d0532099c13d80ad1ae2118c08b812d0002229c1128b950296234c1bc88cd078e019446740ad855a045c0968001114e23642e080ad10123744469841f19e2235c149817b17de224c1fd87070e4e078c26984d9119a21e41e68b8100b2233c5ff845b01e62342056c12d018a052a026c047009a0ae407f81a5035e03e405688b701e20a4c15e8aaa815b06bc21380ad0376052440241bb837606ba056c117025a031414d8d3d114a2f7c2cb81ef015a1c4a0d2c11702920aac40c829317de199467a88f907d641dc4828319123903fe15c80ff116a22dc08b814906e6201207fc2b901fe06920ddce2b0b460fe43a741a58292205c117881881ff03fc630892081ff045c07f82ab035d03fe14d81ba809b22e4023804d057203fc492821b035e06942b8421b818a249421382c3123e086c5c083eb11da241c1748c031196173412685f309a60c72026c0470572013407fc1491035013649289230b3e031476281af083e0b0c48f821b009a06f407f871d0e3223b407586b90d7e0a02161c1491036107c5f18c6b077223ec81589068573000445382ad022e04b400088db08ba17e415c88d306f238ac2d1841503de2334389871d17021a8433686d7119e04a419b83e88573000422f8be319e22e540a583bb078e235c46688cf18ae2342156c00111b90aae5f78ff08537168c654822884ab1edc2a3812f0cfe100436587291b2108be14d822e844b17342d68224838b3d0c6c241598b5a03e2023c04702b2060644d800104ce23520acc60d053207141338001114e237442f8145101209ec08781810232234c1148665183200040ac8d0b11ad0716306829900020714133885e838b099c00088d9114e23742e08119052232c43928bdb171a334c0e288d283c7107463784d703fe17720e2c41f000205144048cf5119e31ac5c088d70bc623320ddcdd1124104061d081010941011e0dd81c50002235448c8917116221a414885db021e0a7411781af122a108c74181e9008e09520e2c001038a229c0a3885a838b0aac0a3886f10e217e414881c5023221b4213824d1c6a165c6a087130d2e30641328d0b0c5a21ac0f381e32086136c56c848714d90aae00088db11ba217c08c845d052208bc46c82ab11ae342c3928bdb191e2ff480c8ce7179d0aae0878001028a056440441c588ba167c5e787130e3a306436b8d8106d2334c2a48865035e31a443541598b9a109c0009077119e056446883b917c6234c1bc8d45038a23320ddc2ab123206ec46142ab84f6051c153c85d10e2342442d422f8b3e08ba13dc001114e22ec68488dc845f1174649421b924a206c48f806111f506462eb87f6826b05b409a40d795fa080455e40c3854e2cca026c45d194d012e1e4857e800300040268d13000201340258709116102b642d8c371009013602582ad029e01340618d47045d0136056804c8187012c48c8c5d05d902b602582ad03210136026804b0002030c01880ad01ae33e40eace3b10b5035e000841b05723f62061c925123202f671d88b8815b012c00089171f2e22c2026c04b00023cac37889171186086c458404b8096013425280ac809b0004056856703aa118c13d80d7009a22e46438bd3115102b616180ad0096075413d811701ae118c643812d055a22e445988a908763c9c67988ad0812030c05e88aa8553115c22d88f084fb157430e427b809604b481e404b8096404413e404b84fa012c435827d0096189c0ea846300020ab46798407081204642fe8ec904f60bfc392823505c2323c32882628097404402580d71165012e0ea8145015a013401284570002183406b81190bfa3b2413d88050e4a0c445ed864b19ea0c0419088ab00fe012a13ec27d028a035c42d427d84fa07541568475045d09f606b88b8847f08fc5d08f1a83ab075406b88b6842f0e5434241d583aa000422b859d0c150756056804d0049035e00080ad009a28a401240bd8f6602bc06b8676815b0ab422f80ad172a117c0a281d5042e0cec3ca841f0002201445988ab017a) (q (ReplayFast.packedGroup 6 0x2ac097892d1aee1b1c3448c8f171a2ff4108820f04be08ac30b80eb02ca06e40d785170ab607720b4c03106a6210209cc94f130624bc731895e81071ff4421814b04d602a40328d470bb2095c0128083108e118c14082af0d461b1408286d50952213c1178b36820b21240828323015605f41b240838bb200c421d8d19108e04e40b4892b12da25ac08d80830baa13aa0b4c8470272346421d816903020c5c05f82a51cd9060649889511ac225820b4c1c5006217546518f2102d209cc2a28245030224c408d819c83030c8c055832e82d300c4493895102ab046c1fa41399a3210ec4218d471e5621246a38281038a0c8c0558c090d8a35dc422412f879640a42db8a7a82530604026410587420e244c340ff949605a458e408383c625d4411895b12d625b40e2808280cb11ac023885508d6011c03240c1822e23e469988aa80cb03fc1148025027220e44238065018221141148839004a211c273884918d204a441f8025108e03044228139025e06ba07fc1550251030607f810502720304114883900cb01944274139827204a2060c12901820afc17a4229828e04a607f812883ef0004467412990aa210c060826b025205140fb4215907e08dc42041f7884e118c679884f094a20e2094c8550252210a0d2c0eb16f20de2094c1a5109e04a481f41b39832316c42041a590aa1ff442180c1034a35c41dc81b2834b21540fb810510a6210c0d2884e83ef1ff4421885503ee0414429845907722f8c42582b10d4a2ff45e785a3107d07de0d98854825f116409741c587360e244bd41b3836621220b4c33f162d057e1ee800105d9030607f80c110a104be16684150b4633941f140c1825e03040aac1490ff904be060802502aa04bc0af8463190e05a442a8cf1108602a41be416990aa210c2e080a9108e05a41438c0d086e3cc441f85a1109505a6493892d192a24ca0afc15508d60cdc19c415581820514097c823103e091419d40c188d6011c42880c1025e00ac0a380250272041422f8be302aa20e40af83b907de213c24b8519045e2d420afc8551a2e21220aac3cb0766213c42a86ff109104e60158852825f03fc42880c1005603fc42a80c1035e04bc229813910a617e42ce8366827303040a38838825f03fc082c025108d03de04286650d7a048c30786cc8183030446c80c111ba210c08c8025119e170428040c186ee000464e88548177118c0608bc10c4a001c2928574815300047ba408385d2107408285c308061b2201bcf231299009601b83ff0292109c012885100a7000446c4025806e0ffc213814502920f1c5f180530002009442f8f2d114d014e01b814502920f1c5f188391086212c6d7883e806f11845c08037084e41dc23c8d670702011402982bf028e00ac15e815f0106203c40587ff1032121440d4083884e0e04022815f01fe20e442a8849108a213c42985470bf202a47c4850904aa1c4c2df84311f6217ba029c461006e109c23c8b810296014c2a180831086233408c826b0c02058c13488a711a63ab42224083806e014c230842708f2052c2a18d6720ee2e0400088490ffa2114420827502fa20fc7e880ab02d1014e01b84271ace41dc05d884311a2235c46e88a70a8e014c0aa88ba80a700dc2138d6704d602ec46888a717022334404875d108611840a5804508f20e042e6810f04d2020c469841516de03dc2cb80530c8a21e2041c70d0b5a042c041844481ef046420a8b6f0452165c33485eb0d6a07da05dc4271ace0004424885503661ff2041cd21098a17aa01bc03701060eb46b38be3080e10440a3802b035e03dc05d8851116a21b4818892081ef0af427640bb810600dc1d68be3035e00ac156854508d6011c42988550bf20cc46c04083806e11845c080f70106240c474881701fe00ac0a3886d022e248422e8031116a0d4c2759055118e173c0d781050f5e416c097408381ee00dc04180ff028e1ffc05d8d57100a3e2c34a8806817703dc041803701fe051c3ff8819006220141a98e63100d020e07b8045006e11845c0813917c6107c1e28147057e00ac15e80ff006239ec1a9863b0c7a174c2e782150f5e00141788b57017609f4041838d2002111c1a281c51dce131c0ee8ea10372063c43a88570d2221da041c259036e3a840c781b110ea2214515808284fb2474475890510de0d8426b8372827303dc01b8b81035e394c09c8147006203e41a9827d0c1a16742db8aaf01e222b442d88a909fa229213ec02b042f3f2c2db88b71dd20d840788aa4827303dc07fc46b008d03de5c0884510a200dc3fe884901ee085c42740f790921ff40a3883901522e04422838f078a0af405f828f14e900de5c0826b006e03dc15683ad064e359c5f1814b080a101c5cd813f0272320c6b7827c81ef052c07b8001006e09ac2308b8108d6235c46c88cd09ae011c6a38601095222ec453835b04ae09a40f5844516ca2c9207bc037170203dc1c0884f0ffa2114424822f0bfd03de01b826b08c22e04428884f108a2124185822f169603dc2548854806f09ac2308b8118d614b41e2841f01fe0c9c01b40ff98d6107c1bf82ef1086236408c80fe86ff000413583c5029631ac2038b810ffa2114424838f036621546a38c83027e095c7f280ab14e10df676d8f7a86ef00044284373815229ca1a7ca69069e2b821b8c5fd04c9) (ReplayFast.packedGroup 6 0x9ea092c00102862374453812f052217f408c84510002306c6e088d9034a0492097c001028623742fe88a70426236c1ef80de825b0e8c26b85e48247079c536411b915223b468488bc822b12b416e406b88da01aa082c4511b3e248205dc4511246227c14880ba8207000410a40f79fca0d6a079c429048503be741817e81db12540cf40e385220dc206cc413109501ae740806a818f0a4c4299049124103063cc80010f7502fe4fc800112c502ee6e081e48157343419540a985c2235a042cd0d08d901de705893680d7233c03b88cc806f04642fd81ed18fa30bc37486eb0c662ea434b803701de03b46fe8265203201ac0ad81030dcd013e211804e80ef0cac237880907220eac468406f884617aa029c00900a50196004884c80a70004426403788aa192a004c009020a014a012cc0313f9005e45a8c03118d0026004814900a50026029802b00ca014c0a38009004a005c5f1841f08be0af4018863b0c7a102c2e787af000a00dc1b59001088d00de00283d505aa111c07185930cc62ee418d85b4802f019402981470012005c01281af006216dc07c8353006e01bc09688a511660a54402406f90b621bc43587ff01e203ca01bc03711ed014e004801700ca009413580531ae201bc0a283bb03ee1724018807680df014c135801700ca00240128427006235c46e384fb08c6052c67c813b027a01bc1b5844680df07dc0188dc70a8a00041ea806f01521f9c00081a5070213ec13985c90062048c33286690cd61a5c362868b0d8202140f58c71141a145c3128597042208d41838dce810b27dc0608ed880df00044178cd113ad014e135801700ca0024000802500de014c5f183bb028a021445388d9000222ec6b0885e810b00c42ea81f700ef000446b885f11a2045c09b405388c6321c06380531ca636e4041406f8296005c134826b08c6019401880090002009467c835b04ae01dc20f85b100de02ac254825d16ca020c0fb80bb14a602141808837069620ca05dc001117502ae20f8463006201bc67c825700020d6c36a80bb16ca02ac0fb80bf00021f9c52640bf8002231441889f701ee03047ff40ab8002276c4ea882f13ae03dc05f8ffe80ef005c032803119f2095c000835b04d6118c00480c701f2057c03b84a91546020c055868d00a502ae46289f509ae27ea03bc0170012031c0af80f9004a0aa4032803119f2095c000835b04d6118c36a80770eee297c05f80c10d1a20dc0558a06818327dc0558830817f275c055882e80ef057c0188cf904ae00041ad84631906191c2c880771532045409286690da6229c66987ea8153000446b400982360194018800906a604a4097843b008a009405480090292005c07c8009035e030408d8065025204bc0a3843b01b202fc40b902b120502fe4d080f1017d046e0048105813a019205fc0bf0b6e20b418a823314c103660048017035e0094154814710c622ac40680f1145d03060328017006200241a98129025e10ec02280250bb2030406c80a9883e117c0a480a881b300c41a98147087606bc0a484170bb203e406c82172062201481588ac81b302fc2ec85b701f20b8c138885b01e22982060c009029217640328017006200241a98129025e051c21d8045004a00dc0d7841f08be02a6814806f067a11fc15f82bd00ae11f424082d90f5e1fb40db800503063c240d84037882e03044314009802e002401b80d900a5002601b80170002236400b8001025222440328031004a0514004826a806f00dc00b8001025222440328031087600942ec80a905de107c22f8cf1028a01bc67c826b04ae0d6c05d8b65114e20247f588ba8153005c05481171ba2020a054c02500ca005c0008129112200dc2ec885f07ba03e40af8031000233e412b835b069a118c68c852f0c4a37bc55082cd1199020e00088a6806f005c0008025119d005e00b8149002e09ac01b8d71077601940a28083004a1724018884f1072211c424811b026d00de42180650106005c1358463190e12a401880250152095c10a8139028a20fc082827f006e358419640a988c6321c2548031028a328c139883f02aa213c01bc84710a2118c64380a905661a9c0b08be3083e16c412e83810b2e0bf401b4161908a1adc4254155925e24e449b8369044a0e643828b4b077624c209cc8c512ba0d8c4b2410592720d441128b368107005c1358463190e01940188025087605141e88cf319e235c42038b770a8a09a429786250b2e020c4238851020a26144be8154820b21147868848810724bc49c836912623c341b7401780ca04a40418017025e00c41a98147013a255c053c99b1272300c4b2409d857a13ea00bc02500ca020c135812902961ff43068299002e02744238843107e00c411b8851084e172427d8dc71ae209cc09e82af0d461b14082836d081d02766a38840802f00c4428800988c614bc31282e7002e00240ae8161013a0772041c12900ca00c4041814706a604bc0538829103e20747318820825f18341338298814f0194018808306a6051c01280a7025e04e4780883882730094032814700620d4c097813912aa249c0dd8958825f04e42ec8967129623142cf8519163a14e459040a7804a0194041814700620d4c09c826f087602fc0b4883f025e029c34a412f83d608ec21d81470bb224ec49884590b3e17ec19183890512)))) (q (q (ReplayFast.packedGroup 6 0x2066a08c2f04321c4a031c0811a0e018c4924081820a018e03180110102341c4658c031171020668385fb023201cc2118451010238f45ef85971a820fb4617871d083230fc36e8a1d066a11ca040cd07123e12dc47d4063802201ac00d82a700e6108c0358e3d17be165c6a0871d004b30fc43180a910c1006e035811110c50046012801b010a0044057808100620d4c03189ef13a61f1c20d89e3070e0ed41c989e480c701cc2288a2f01d6133c0318d61010d02be0088085004a006c49081331239021e3e389fe802301cc042802500d6341c04380111249021e0128d07010a021c49240719c763f4c45240638f8e288200dc06300361764035808510de031c63f89250dd22ea470780a5015e38344824063810a009400d841b18fa1ba45d48dbf0dde1c0437686b50d7e1bac5ed8119010201cc2328451123a232440c829f006222dc32080630a8a049c075807f099e23ac26b83a30da237942b68235048e102473885171112066c3418070810b009400d841b18fa1ba45d48dbf00e60f7431b40818036009468380bd1249009600d806b10de01ac0ea401b80d601cc04280bb0022006c490811900e606f40188353004a106463e86e91752020200dc06b00e6021405d886d002317242cd80311bb60d4c30485510b921c3423280c90022006c7c18113099e0be408540c98c12108c0648e731f09009601289e08177021404380bb01e6248408c8073037a114448d808111d2309c23640f39242084c05d807307ba06f41478451123618cc23688e8817701ac436408780e613ec139803106a6114408c8087017624744648f59190204c45d480eb0dd2133c23688ea817706f40f680eb1f52165c27f82e4810f01cc27d827300620d4c0358451017604142fd81bd10c2216c42e846d0d3e31c2042c085010e248c042808700d6341c436408781e6341c035886f00e601ac2288087037a046c42e84191a1d021e039842300d6114471e8bdf0b2e350438e8c3f04f22182042c0871246021c683806b00e611444e181bd0109021e04380f3924a01cc0de88ed0832199c1258c2e810f341c035886f00e60f74035808710b5037e1688c4301e60f0c2d382d28107090458440819902231a039c02b01be01cc0d7808100620d4c08340819a0e0a0c04089f080e7037c0d7808300620d4c27d8273023201ca041c02b01be06bc2098d070506162c041411d91d607c447c40379a0e24943c08785006d037e0d780df00560412083cb5f0dd22ea46df828313a23fb44e9407380e60a0c452410580d621ba06fc41300d63b0c42d4085938202144db40bb80d621aa055d07502c502a61cb8e76810334c44f9406b810211ac035815280e306442af40039b6613cc77284b902ee01c400181891d61020e33389f2810302a404182a109f6401c0408591015638ec1b08e5b0fa502ae3ee88c68153147c041404f821e0a74211824d0b9a410402782308107020c0548451015602ec4918c7f0dd62f6c0f28267114502ee0558083015211446cf85fd04ce02ea055c0a900d6114440d8d9f102d020e05480810106041c71d89231a12231a041c0a90106020405589251c76248a055c10504260f7406f40a98056020c2118081023202a46c180ab0892119408381bd023610646178d230ccd041e4928d09119102ae08c80a91b06020c211829d021e09342e68e83046202ac0839041009d02ae08c8d830846114419580ab0dd6249447d8bfd08ca40946164107923a23d423281bd1ce621cc47340a9810602041ee806b1032206c043cd0901bd020e0d78283010301ac4028081035e020c01882a1200e13ec45b88b51a5e106c2cb8667081a03ac4558e4f1889020e04081af00d6201404188b9114a0a342fe811908a2316c6878bfb1b821cac20c83a9073e079436e811b116622ac446832114c9020e45c84510106367c45a4083842622e404081af1dc2037c45b40818102229404382a10105021e2098e8481030a740408083a00e13ec45b8d311169020645c810f053a104c035880508a211c43758bdb03ca223404088b51a62099c45b408188a2104c23886e90d2e17f408c8e8303d20cca035c1430002020c09788bb026e236434688d30b86106c3b0875d01ee0494228874111b6119c04080b70606235c035812d0dda233435f842118c60edc38585570b2e3e02040c1430002020c09788bb026e236434688d30e82236c23381eb04ae03dc092803111a202040548b2b03e62d9400a811d0a4502060a18001010604bc45d813711b21a34469874111b6119c08c85c308361d7c3ad80f708a201ac09683910dd21bac46685e519c21aec210849f09aa165c2cc90510b262b7c16580dd064636ac1a08081010e041a09bc125025e020c0a180010eba1d8445d81370272058c0a588db11ae114400081190bf60a2416d8c7110f21a746a88c3f1f7504e60928137016e04bc041814300020de446980f90826000445d81eb1d86236c6e48a63153e07cc7eb8015150e158c0f08a8c826f050c00087610eba04940978137029604e446b414b88460ada09cc143000204bc092813702c6236c2fd8083117623441c88fcd0cf21ba209bc12f0106050c092800111a6104c07c800111a60de445d803103d63b0c46d8a9f04d207d40f98b650902001c22286fb0329020e0a18082825f0efc092c1250286) (q (ReplayFast.packedGroup 6 0x24404e4095812a027205dc5370139026604c809c810728640008998808f011c42740498002159c61082b3128a1aac61f85e71282133c4a18083089a11ca001c003009101de00180768173000c08640af80060e32052c0030aed028e0018c5880af000c02b405580060152050c0031da5026e0018d208113000c37e40738006126a00fc003003d016e001835e808b03d407c803b20a100ae1898c3d0c7d0076043826a80332d9431f401780063cf4009c01300161d72009c0010e8500460cb844a801700ac04340038e8a02f400d80030026002c23380bd0492005c3fa85c1001a2fdc04e400b817a002c008800d013a12442418541014200243f987990fae14740448a5a801700440068013008a0b140058491058e00642418465003a026c1fb81490a761e646278046802300443a2401d8026011416282c90922120c23280ae802f41c4009c0090025000e001877a8027005c009826a802f1d14006809d002601cc3f980030fe2076c0d78495090616cc005801d01fa1eb40bb8cd301e21b4c54181010e32074430840138006005c009800100b61fc403987be80b7004c0008017017602e401580c10f421f0463f81170dd22ea42598c371eca1ef402d80a50145004e00b80bb0172002c00e801900261e7c3c687890f32006c3ac87310f1e2d8c2a2831f01a608f200bc0b9018e1ce405d8016818f031c05dc0b9017a02ec01b801b0f3102ee0a380bc8173124424180bd001a02ec0e080c90a7a028405c40c9a00e166a063c0450772031c32c40bb88d20922001c0030176031e0a480bc81771dcc05d801b0ec1000e00180bd8ec202ee000874480b71cc400087368007000c248800d0032070c241802b0a7600340058019013602e2001c491001a00640e1800b013602e400680bb0016122c241817700b609442798003059e36da02dc00b0916004c02d8185018e15f405e40c78026122c0c2800b00b60c7c0e680bd831e1d3205dc4950932120c05d82eb0b360a8425d40bb808a172400e80190176401c3008d570242196445083db207102ee00c800d037e002c04d8491090614ec05cc00d013a002c2418177033102be7da8357075e14ea054c98108e5029e2d0823e812f09d40f582b30d461aac34b8c3f012e11c204ec09d0012226a04ec83d0002006c4484097886210bc131401b8056004400d8852810f0034137408598f60f247ab858909d23822040c1cf15c901962578ba6809f1064422401b801a1834137400d84ce003400d804700ca0036006801b009d00360a1800c80ef026423280de809f0044040401b8a3e027400681430012013c0048011003601da041c943073a251a040c081089e214a040c8391c16215203bc011107d018e27081b480c30c9457b40499c2e3482012c84100d6230a006c267001200340318852801b00240a680250022003402480110542011a024c4fb008d003601280490a3e00940248025001a0afc018801100c204d40a682a11ca218f42c885cf05d616d40ae8f8314fe1eaa030c025002222c44618813122a3b14489859f047606bc030822d11e6135c0de88e4809f0204458402580ee003415f814d004a13cc6d98083021e0a7471e804f1d062ebc7e280071b6d020e42682bf001a01dc0128db30b2e020c42a8f9103661c4a012c84d004a20fa041c14d054213ec0414077810a021c03b829d012e181c4ca40978ffa021c42788551a1a02ba03bc7fd00ee24d44c780b9132901de227809700ee266204bc3a91f9a1ba460c8f9f0151021e28f8085909a1ff4042809710810216426884f089e1ff40a682a109f60ea40428965083611bc3758bfd194e252a042c14d054212f2006c085001a147c024400d8012003404280a7001a021a053c06b1105021641d800d857a002415f800d09f601243fe814d107e214c42a884d010a029c4208e3d009e21141d281ae814f08e414687ce810b213442a8853109e029c05783a910821bac7fe85cd17fa06bc3278b96801b00240068049010720fc429884d004b38ec428400d857a002415f851f0b2200340088084801b0af428f8009057e0034012808310a61d04420408596122bf404289ea810722d404188a4817317e42a940af9f9a0ea44274025804a2592054cd0b1279029e3fe8853012f215442783a9089e2fea043c48f00220a2a042c247139d00960bc80248103245c43488c31cc6245200dc01b014e02043a08492810338ec4b34071863232ba031c011122d01260088046806f01ac023400d8316258c01b8179001900960128ad8801b2b540068e9f00922b8c58881e714d500de1448962804b003474f804915ca048c58f401b926a264c4b189531cc6264200bc0b90e75004600b806b10de005c00880250a3e006c63f8920804b341c492401b8dd22ea46df88c8802f005c03581d5002e01ac008886c802f006c0088071002d006e1098d050022147c491841b1c760a3c01b40118036041403185c9006200946ed801b0022020447c838512090206228806300620d4c00d84fb04e63d646fe88c917521ba433a86930b920044035846f023a22dc1fc8d2d043a1562012c01b00c613ec139803106a600442288f59123a23e404b8dfc8037018c00880810bf601cc01884fb04e60d4c0358a81003621743a3885b18e20ad4012869c810301cc27d8273084602042cb82bb19d5) (ReplayFast.packedGroup 6 0x7c04a801705ae16fc029804f181a025c4b44003814600f4001801d08ce16b4026804b0c4a180c30284231ce62de40198069027e01b4077807504a600d404a4003814600f400e870d08ca108c0098b790b5a013401981210c0a026c001807d099a132404940a381f2028c54b407380e600f2051c009007a00dc426884b16be1bd43568855003e0ac41bc40958026028c00b406b82b2007201dc0f908463a4c2d685eb00760452031c29b000201ac031828d1429024607c8c430621023e0338503011d01ee0658091012a02e2039c00900e5010e20d8850804b02bc0048073003e0134025801d1fbe0094004804300c209d403d8275003e029c425402580120092057c25700122d94012801f00c22ca2039c073108502b602580c680cb000401b806b00ee36a405f8065165100ce084803280c301844214083810625d411d895a80f72644610807a811f009c251833f011d0296052834880f7262c0008a0a807300e43b3806f01f501e6310861b00f601e2052c0a5041607f457d40a5952a07fc547409d8002069445340938b960aaa041c245010501b6065806c810b06640634083800208dc4b2407792ea01ac5084071834e05ba032c2450476018e4fc806b12b50186000824510a1016e004815280af1cf42c780508097003402b804b01fa014400f4059801200340a740578c3e09aa028cabd152e0834590404b80a2012c07e800d007a0efc01b801f04d607bc30f8b15043e015655e8b2104062bf2028c04b0026003407c825704a6108c098861f017603040808e93014600ec6d085ea8097007407e801f0c3e1972024c0d7152d00460088ac5165e083454f403d8012053a00fc00b003e229a01ac0bd018d007e000883e800f0134135801f006a001c5e8803100d633e41408049052d001e09f8035007a00c409080df000e012c23b82a303ea09cc05d8099003e01ac0ae805700a2016c1ac80db00aa016413080e880b701ac024846b07020f0c421805b012e009202dce8b129901260818842807b007c0358035000e00f4300805b04e60a8c74f8121137e0bfc28581170572094c0c982c3127e040c024405b807a001c02580bb006a180423480990a160d742218ced0ba618ea01ec01f00d6210c00f806b10a6007c0ae806b007a014620d8077009d00f613b8f44803f09ac01a80310012001c0ae8469009611dc67c805b0b922f4402681f50f1604840328057027a04ec01e80e900c2018c111825301ea007c02882f719d901860ae806080c733b426084cb0326018c4414065806a016c09f8bd080b700d40188cf9009611a40038009122603dc12b805b00ca04b42af84c1009a02ec2b54065809a02ec04c81410ad5016e01a803119f2095c07b8009017e001c02584690786019402d804d01be0a2457f813b19da132c1a7406180aa0bfa02dc12b01a206d40c9807100c1012e19383b1016a00d423486011142047c0414035806e001c00d80350a8a10f410d4035800e006c0a28035132a41141d88327188e25fc1d18b18806b016c003801b028a050c01a815d010a02944b8804b0ac225b41c8809d169e10641e1896a80970ec405b837b0126012a04ec44f0bf20e4404e846e814b016c003852b003501de06c807710a10216042814510990216232801b010a210a04ec6e9183207bc316408581b21ccc1f0405b800e006c0a28143006a016c4c9899d12ee0214232898d0a920a145af86e91832407a042c03502860214049c0ad013102160a28035000e050c02d801b02ba012c23d899c809715842ae84ab061e1a0c179809d015d00d60a280850232012c00080070036158401a408582860132025c143009600dc4b8404b80d6050c421403d82ba03e401c8fdd00ee1c342d68423068e000c2f5403584362c7a003c3c9000e00d4064809901b6012c01a803c80fb028c085404b8356162201ac17b0a5a00d40ab8f56806b055c1e4817b0a5a001c01a8469112a0d54194811d1ece03cc23e84af0aca012a039c06b11a9015e049811f00f900d601a802f01b5001e02b80c9000e11a40924057800e015c234817a80b700040358a1280af001c23281110c920f9c01e400780ae001c01ec50b0221001e02b803d000e016c1e480d3095e162202dc4b501a6032201ec3c900ae057405980a50162007c01e8111020e0d6202bc0b101660f240ae812700ae007c01e805a80af057409383c900ae160c26e84af02460ca403981a9078204bc05880b3000e03cc0888649027e04c400684410c8e16a407680f7006e07bc57f40578792049c1138127079204b404280bd016e05742b2813f00ad04c6006826a825f049c2c641238792048c0ab8354825b02c405985110a1e020a093c0c90a5a04960a180ac810739640ae801f014a00f41ab404794a228ec1028a5c8037020c00d804681070b844b98083024a26d46838046824b0b844b9806b008d02760e48bb4810b0724042407780ee0272091c26d01390036006809c815f02bc04e4121888a027208ec1c90c69046e0e48e3282333dcc04e4117860a0272089c1c902cd04460c3809c821f0724704410d83923bba050c0a10139041e0e48170820b072462541018a4a027207ec1d9013903d60b5809c81e707240bb40f183ae027206fc1d30139034e0e48172819314c404e40c783ba0272060c533013902f60b6809c8123))) (q (ReplayFast.packedGroup 5 0x3c10980010252012c006800b000a0044009801f00c22c2412d818b152e2b9451a8b1d01f20bc41ee801501e202645df80a100aa2af406e85f50046109458b867d058200a401f82fb14da033458c4015800a002c0948a3500222b9402580c5010a292c0d081a900ce008456c8b1b01160dd4020400f800204a4006801f010600540158129001a0024031800f018500560008129001a0094015400f801a095a000c129001a0004039400b8016016a002c005005a006c5254005801e006c008801f001a00145298015147e082410381fb14ba28ec5d88342802b0014006802f00290016006800f003e005c08e810f0902035408d8113000a07e405240178066005c0064033801e00cc00f863f177e0c4a019c61f010d003e15f800e802f004404f400f80b60354007801b003e00f401c8033002e1cd424080470e7a00d412d40338036003c0198a3b003e28fc1068a5d007200f42c7873d14aa004452282530442017201cc0110075003e008800f007200f412d803b801a01c40e54039857e00b606a805a801f0044035800f001a09440b781cb01220412007c06b005a003c5de82f101f2000c07084230b9217ac20783090075003e00d806b003e00f412985cd01ca3b4451f8ffb061a003c01c403d8022069c0e580ac804f012c0088b3915da023c59a401b803601fc00881cb003601fc00880ac8037006c03f802f002a00f200dc043005e006c0ba849d0a1601fc00a804b018a03fc033804b163a2c5c2818027011a007432b860d0a41010e0088ae48037004400d8ae4807b003402d401b80fe068c017801515b2078453681df00362c5200ac10d0029006e0068009027e033c0a84017834e0c7200ac011163a0204525401182520074006801f001200ac00b8601077e00540088dc704ae01940124011825200740158017077e005406f801f0ac6001403c8010802f04a400680030056007c004803700c2006c00b84d3109a010c4288cb510a9006e015803710aa00ac00f8129001a000c01b8061003607bc2a28c0b203d006e094800d006e07bc00181b9001201dc4bc8971083635f4392872b191e30fc7a080e2802f04a40258581002e006a015c12900b1005609480df001a2d9400a82570055005e00b8b1a807706b402f403589f6000a015c02b003d0056006801f000600c46e3801d0a26058c0e380f9002a07cc0084033803e294451f82011475005e58e8569163d000e009803d0146108c026801d009601a45bc85ad08ce1894019860300061734127806f011200ea001c03d0146108c00e8b790b5a01140018b6d04e6119c026804b0c4a180c30285f700d208d474980730002) (q (ReplayFast.packedGroup 3 0x7c00185c9006218e4003801d0c1a01a40d2809d05be040c0138a52800b04a400080f1001e00ac006800b000a007c0048235002209cc0098257000617240188639000e007409f80ab034a027406d838105661aac61f80a91099004e094800101e200ac0068213077e000c01b801504b50046094800101e200ac006803504ae096c10983bf006e0052000c00f01d600ac094800d003e000400183bf002200640c64011825200340008035001e03ac00f80570091000600780eb005604a4006800b0026007c00080611612095c12d8213002a0124028821f01ce01ea007c02b025200340078003003a02ac07c8a96801f) (ReplayFast.packedGroup 1 0x281290056003400f8001077e000c01b8061161100060028129001a000407b8b0880030014094800101e2003c015800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22933 : (runProg 6 (evenMask 217) (s22933,get4 s22933 0) p22933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h29 h30 h64 h76 h78 h87 h88 h90 h93 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u94 := (R (R (R (R (R Z7659 u24 24) u30 30) u64 64) u88 88) u128 128)
  have good : Claims4 f s22933 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4735 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1315,Z5687,Z1315,Z1315⟩,(R u43 Z2224 43),(R u109 Z3134 109)⟩,⟨⟨Z256,(R (R Z4946 u12 12) u76 76),Z256,Z256⟩,⟨Z1579,Z7192,Z1579,Z1579⟩,(R u113 Z2508 113),Z3501⟩,⟨⟨Z512,(R (R Z5038 u12 12) u76 76),Z512,Z512⟩,⟨Z1863,(R (R Z7646 u24 24) u88 88),Z1863,Z1863⟩,Z2680,Z3829⟩,⟨⟨(R Z983 u87 87),(R Z5166 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2049,(R (R Z2888 u88 88) u128 128),(R (R Z4117 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4756 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,Z5814,Z1388,Z1388⟩,(R u107 Z2270 107),(R u94 Z3203 94)⟩,⟨⟨(R Z298 u78 78),(R (R Z4964 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1608,Z7250,Z1608,Z1608⟩,(R u49 Z2527 49),Z3613⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5054 u12 12) u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1890,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z1890,Z1890⟩,Z2759,Z3880⟩,⟨⟨Z1017,(R Z5244 u90 90),Z1017,Z1017⟩,Z2065,Z2962,Z4216⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1422,(R (R Z6958 u64 64) u128 128),Z1422,Z1422⟩,(R u109 Z2325 109),(R Z3263 u111 111)⟩,⟨⟨(R Z351 u87 87),(R (R Z4996 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7436,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2602 113),Z3675⟩,⟨⟨(R Z776 u111 111),(R Z5079 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1965,(R (R Z7807 u64 64) u128 128),Z1965,Z1965⟩,Z2785,Z4048⟩,⟨⟨(R (R Z1090 u87 87) u93 93),Z5307,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,Z2087,(R u43 Z3005 43),Z4588⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4928 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R u29 Z1488 29) u30 30),Z7051,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,(R u109 Z2357 109),Z3418⟩,⟨⟨(R u65 Z434 65),(R (R Z5022 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1780,(R (R Z7568 u24 24) u88 88),Z1780,Z1780⟩,Z2663,Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z2017 u47 47),(R Z2837 u87 87),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R u23 Z1160 23),(R Z5622 u90 90),(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2175,(R Z3075 u64 64),Z4656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4741 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1322,Z5774,Z1322,Z1322⟩,(R u107 Z2230 107),(R u109 Z3145 109)⟩,⟨⟨Z267,(R (R Z4950 u12 12) u76 76),Z267,Z267⟩,⟨(R u29 (R u23 Z1583 23) 29),Z7219,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,(R u113 Z2512 113),Z3564⟩,⟨⟨(R u107 Z551 107),(R (R Z5042 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1873,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z1873,Z1873⟩,(R u113 Z2712 113),Z3859⟩,⟨⟨(R Z988 u87 87),(R Z5177 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2053,(R (R Z2892 u88 88) u128 128),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4766 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,(R (R Z6736 u24 24) u88 88),Z1395,Z1395⟩,(R u107 Z2276 107),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z309,(R (R (R Z4982 u12 12) u76 76) u90 90),Z309,Z309⟩,⟨(R Z1621 u93 93),Z7270,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2549 113),Z3617⟩,⟨⟨(R Z696 u30 30),(R Z5061 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u109 Z1924 109),Z7695,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2771,Z3884⟩,⟨⟨Z1030,Z5250,Z1030,Z1030⟩,Z2069,Z2978,(R Z4448 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1431,(R (R Z6974 u24 24) u88 88),Z1431,Z1431⟩,Z2329,Z3326⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5000 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7452 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2613 113),Z3683⟩,⟨⟨(R u80 Z823 80),(R Z5086 u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1979,Z7834,Z1979,Z1979⟩,(R u23 Z2796 23),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨Z1095,Z5378,Z1095,Z1095⟩,Z2091,(R u107 Z3031 107),Z4604⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4932 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R (R Z7108 u24 24) u88 88),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,(R u109 Z2363 109),Z3454⟩,⟨⟨(R Z455 u105 105),(R (R Z5026 u12 12) u76 76),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u43 Z1789 43),Z7580,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2667,Z3758⟩,⟨⟨Z906,(R Z5137 u78 78),Z906,Z906⟩,(R Z2022 u47 47),Z2841,(R (R Z4098 u12 12) u76 76)⟩,⟨⟨Z1254,(R Z5640 u90 90),Z1254,Z1254⟩,(R Z2180 u41 41),Z3093,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4745 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1330 u30 30),Z5780,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2242,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z276,(R (R Z4956 u12 12) u76 76),Z276,Z276⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z7228 u24 24) u88 88),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,(R u113 Z2516 113),Z3574⟩,⟨⟨(R u107 Z558 107),(R (R Z5046 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1879,(R (R Z7664 u24 24) u88 88),Z1879,Z1879⟩,(R u113 Z2719 113),Z3866⟩,⟨⟨Z993,(R Z5184 u78 78),Z993,Z993⟩,Z2057,(R u113 Z2934 113),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1411,(R (R Z6821 u24 24) u88 88),Z1411,Z1411⟩,(R u45 Z2301 45),(R Z3237 u47 47)⟩,⟨⟨Z328,(R (R (R Z4986 u12 12) u76 76) u90 90),Z328,Z328⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z7399 u24 24) u88 88),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,(R u113 Z2553 113),Z3641⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5066 u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1943,Z7741,Z1943,Z1943⟩,Z2776,(R Z3980 u78 78)⟩,⟨⟨(R Z1037 u88 88),Z5268,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2079,Z2989,(R Z4464 u90 90)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4918 u12 12) u76 76) u78 78),Z139,Z139⟩,⟨Z1457,(R (R Z6991 u64 64) u128 128),Z1457,Z1457⟩,(R u45 Z2333 45),Z3375⟩,⟨⟨Z386,(R (R Z5014 u12 12) u76 76),Z386,Z386⟩,⟨Z1768,(R (R Z7501 u24 24) u88 88),Z1768,Z1768⟩,Z2626,Z3708⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5120 u78 78) u90 90),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1988,(R (R Z7845 u64 64) u128 128),Z1988,Z1988⟩,Z2818,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z1114,(R Z5595 u90 90),Z1114,Z1114⟩,Z2095,(R u107 Z3041 107),Z4620⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4936 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z7131,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3460⟩,⟨⟨Z478,(R (R Z5030 u12 12) u76 76),Z478,Z478⟩,⟨(R u107 Z1819 107),(R (R Z7611 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2671,Z3762⟩,⟨⟨(R Z931 u90 90),(R Z5152 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,Z2034,(R (R Z2864 u24 24) u64 64),(R (R Z4103 u12 12) u76 76)⟩,⟨⟨Z1296,(R Z5651 u90 90),Z1296,Z1296⟩,(R Z2204 u105 105),Z3102,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4749 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1382,Z5785,Z1382,Z1382⟩,(R u43 Z2247 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z289,(R (R Z4960 u12 12) u76 76),Z289,Z289⟩,⟨Z1591,Z7238,Z1591,Z1591⟩,(R u113 Z2520 113),Z3591⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5050 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1886,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z1886,Z1886⟩,Z2748,Z3876⟩,⟨⟨Z1003,(R Z5189 u78 78),Z1003,Z1003⟩,Z2061,Z2950,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1415,(R (R Z6873 u64 64) u128 128),Z1415,Z1415⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4990 u12 12) u76 76) u90 90),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z7429 u24 24) u88 88),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2557 113),Z3658⟩,⟨⟨(R u80 Z752 80),(R Z5070 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1953,(R (R Z7765 u64 64) u128 128),Z1953,Z1953⟩,Z2781,Z4020⟩,⟨⟨Z1042,Z5295,Z1042,Z1042⟩,Z2083,(R Z2996 u90 90),Z4560⟩⟩,⟨⟨⟨Z186,(R (R Z4922 u12 12) u76 76),Z186,Z186⟩,⟨(R Z1464 u76 76),(R (R Z7030 u64 64) u128 128),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u45 Z2337 45),Z3392⟩,⟨⟨(R u80 Z397 80),(R (R Z5018 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1774,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z1774,Z1774⟩,Z2646,Z3715⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5125 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1992,Z2830,(R (R Z4076 u12 12) u76 76)⟩,⟨⟨(R u94 Z1139 94),(R Z5611 u90 90),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2100,Z3052,Z4636⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4942 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u29 Z1575 29),Z7160,(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R (R Z2482 u111 111) u128 128),Z3465⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5034 u12 12) u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1833,(R (R Z7635 u24 24) u88 88),Z1833,Z1833⟩,Z2675,Z3816⟩,⟨⟨(R u23 Z941 23),(R Z5156 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,(R Z2044 u111 111),Z2869,(R (R Z4110 u12 12) u76 76)⟩,⟨⟨(R (R Z1305 u90 90) u93 93),Z5667,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u43 Z2213 43),(R u45 Z3108 45),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4736 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,Z5695,Z1316,Z1316⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R u109 Z3137 109)⟩,⟨⟨Z261,(R (R Z4947 u12 12) u76 76),Z261,Z261⟩,⟨(R u23 Z1580 23),Z7200,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2509 113),Z3560⟩,⟨⟨(R u43 Z530 43),(R (R Z5039 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1864,(R (R Z7647 u24 24) u88 88),Z1864,Z1864⟩,(R u49 Z2688 49),Z3830⟩,⟨⟨(R Z984 u87 87),(R Z5170 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,Z2050,(R Z2889 u88 88),(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4758 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1391,Z5838,Z1391,Z1391⟩,(R u107 Z2271 107),(R u94 Z3204 94)⟩,⟨⟨(R Z299 u78 78),(R (R Z4965 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1617,Z7252,Z1617,Z1617⟩,(R u49 Z2528 49),Z3614⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5055 u12 12) u76 76),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u45 Z1892 45),Z7689,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2762,Z3881⟩,⟨⟨Z1018,(R Z5245 u90 90),Z1018,Z1018⟩,Z2066,Z2965,Z4220⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1424,(R (R Z6959 u24 24) u88 88),Z1424,Z1424⟩,(R u109 Z2326 109),Z3317⟩,⟨⟨(R Z352 u87 87),(R (R Z4997 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7442,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2603 113),Z3677⟩,⟨⟨(R u80 Z811 80),(R Z5080 u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1967,(R (R Z7817 u64 64) u128 128),Z1967,Z1967⟩,Z2786,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z1091 u87 87),Z5310,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2088,(R u43 Z3009 43),Z4592⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z4929 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R Z7052 u64 64) u128 128),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u109 Z2358 109),Z3420⟩,⟨⟨(R u65 Z437 65),(R (R Z5023 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1781,(R (R Z7570 u24 24) u88 88),Z1781,Z1781⟩,Z2664,Z3739⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2018 u47 47),(R Z2838 u87 87),(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R u23 Z1161 23),(R Z5623 u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R Z2176 u41 41),Z3076,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4742 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1323,Z5776,Z1323,Z1323⟩,(R u107 Z2238 107),(R Z3153 u93 93)⟩,⟨⟨Z268,(R (R Z4951 u12 12) u76 76),Z268,Z268⟩,⟨(R u29 Z1584 29),Z7225,(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2513 113),Z3566⟩,⟨⟨(R u107 Z554 107),(R (R Z5043 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1875,(R (R Z7661 u24 24) u88 88),Z1875,Z1875⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z989,(R Z5180 u78 78),Z989,Z989⟩,Z2054,(R u49 Z2902 49),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4767 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1407,(R (R Z6781 u24 24) u88 88),Z1407,Z1407⟩,(R Z2294 u76 76),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4983 u12 12) u76 76) u90 90),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z7271 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R u113 Z2550 113),Z3618⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5063 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u109 Z1925 109),(R (R Z7696 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2773,Z3885⟩,⟨⟨Z1031,Z5251,Z1031,Z1031⟩,Z2076,Z2983,(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1444,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1444,Z1444⟩,(R u45 Z2330 45),Z3327⟩,⟨⟨(R u80 Z381 80),(R (R Z5001 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1731,(R (R Z7467 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2614 113),Z3684⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z5115 u78 78) u90 90),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1981,(R (R Z7836 u64 64) u128 128),Z1981,Z1981⟩,(R u23 Z2797 23),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z1101,Z5410,Z1101,Z1101⟩,Z2092,(R u107 Z3033 107),Z4608⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4933 u12 12) u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R (R Z7110 u24 24) u88 88),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,Z2435,Z3455⟩,⟨⟨Z459,(R (R Z5027 u12 12) u76 76),Z459,Z459⟩,⟨(R u43 Z1802 43),(R (R Z7587 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2668,Z3759⟩,⟨⟨Z921,(R Z5148 u78 78),Z921,Z921⟩,Z2025,Z2852,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u29 Z1255 29),(R Z5644 u90 90),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2201,(R Z3099 u128 128),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4746 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1360,Z5781,Z1360,Z1360⟩,(R u43 Z2243 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z277,(R (R Z4957 u12 12) u76 76),Z277,Z277⟩,⟨(R u29 Z1588 29),(R (R Z7230 u24 24) u88 88),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u113 Z2517 113),Z3575⟩,⟨⟨(R Z559 u76 76),(R (R Z5047 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1880,(R (R Z7665 u24 24) u88 88),Z1880,Z1880⟩,(R u113 Z2720 113),Z3873⟩,⟨⟨Z997,(R Z5185 u78 78),Z997,Z997⟩,Z2058,(R u113 Z2937 113),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1412,(R (R Z6824 u24 24) u88 88),Z1412,Z1412⟩,(R u45 Z2309 45),Z3248⟩,⟨⟨Z331,(R (R (R Z4987 u12 12) u76 76) u90 90),Z331,Z331⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7411 u24 24) u88 88),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2554 113),Z3653⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5067 u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1944,(R (R Z7747 u64 64) u128 128),Z1944,Z1944⟩,Z2778,Z3984⟩,⟨⟨(R Z1038 u88 88),Z5271,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2080,Z2993,Z4480⟩⟩,⟨⟨⟨Z160,(R (R (R Z4919 u12 12) u76 76) u78 78),Z160,Z160⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z7000 u64 64) u128 128),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,(R u45 Z2334 45),Z3376⟩,⟨⟨(R u80 Z388 80),(R (R Z5015 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1769,(R (R Z7502 u24 24) u88 88),Z1769,Z1769⟩,Z2628,Z3710⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z5122 u78 78) u90 90),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1989,(R (R Z7847 u64 64) u128 128),Z1989,Z1989⟩,Z2819,(R (R (R Z4070 u12 12) u76 76) u90 90)⟩,⟨⟨(R u94 Z1126 94),(R Z5596 u90 90),(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2096,(R u107 Z3042 107),Z4624⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4937 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1572,Z7132,Z1572,Z1572⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3462⟩,⟨⟨(R Z483 u12 12),(R (R Z5031 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u107 Z1827 107),Z7620,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2672,Z3763⟩,⟨⟨Z932,(R Z5153 u78 78),Z932,Z932⟩,Z2038,(R (R Z2865 u24 24) u64 64),(R (R Z4104 u12 12) u76 76)⟩,⟨⟨(R (R Z1301 u90 90) u93 93),(R Z5652 u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,(R Z2205 u105 105),(R Z3103 u128 128),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4750 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1383,Z5786,Z1383,Z1383⟩,(R u43 Z2248 43),(R u94 Z3191 94)⟩,⟨⟨(R Z294 u78 78),(R (R Z4961 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1592 23),Z7240,(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2521 113),Z3593⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5051 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1887,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z1887,Z1887⟩,Z2749,Z3877⟩,⟨⟨Z1004,(R Z5190 u78 78),Z1004,Z1004⟩,Z2062,Z2957,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1417,(R (R Z6916 u64 64) u128 128),Z1417,Z1417⟩,(R u109 Z2315 109),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z348,(R (R Z4992 u12 12) u76 76),Z348,Z348⟩,⟨(R u94 Z1652 94),(R (R Z7432 u24 24) u88 88),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2558 113),Z3670⟩,⟨⟨(R u80 Z753 80),(R Z5071 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1956,(R (R Z7768 u64 64) u128 128),Z1956,Z1956⟩,Z2782,Z4032⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),Z5298,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,Z2084,(R Z2997 u90 90),Z4572⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4924 u12 12) u76 76) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z7033 u64 64) u128 128),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,(R u45 Z2338 45),Z3395⟩,⟨⟨(R Z402 u88 88),(R (R Z5019 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1776,Z7514,Z1776,Z1776⟩,Z2659,Z3716⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1993,Z2834,(R (R Z4081 u12 12) u76 76)⟩,⟨⟨(R u94 Z1141 94),(R Z5613 u90 90),(R u94 Z1141 94),(R u94 Z1141 94)⟩,Z2101,Z3067,Z4640⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4943 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1576 29),Z7161,(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u49 Z2505 49),Z3467⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5035 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1850,(R (R Z7641 u24 24) u88 88),Z1850,Z1850⟩,Z2676,Z3817⟩,⟨⟨Z960,(R Z5158 u78 78),Z960,Z960⟩,(R Z2046 u111 111),Z2872,(R (R Z4112 u12 12) u76 76)⟩,⟨⟨Z1309,Z5669,Z1309,Z1309⟩,(R u43 Z2214 43),(R u45 (R u29 Z3115 29) 45),Z4724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4738 u12 12) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1317,Z5699,Z1317,Z1317⟩,(R u107 Z2228 107),(R u109 Z3139 109)⟩,⟨⟨Z262,(R (R Z4948 u12 12) u76 76),Z262,Z262⟩,⟨(R u23 Z1581 23),(R (R Z7201 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2510 113),Z3561⟩,⟨⟨(R u43 Z531 43),(R (R Z5040 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1866,(R (R Z7648 u24 24) u88 88),Z1866,Z1866⟩,(R u49 Z2700 49),Z3831⟩,⟨⟨(R Z985 u87 87),(R Z5172 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2051,(R (R Z2890 u88 88) u128 128),(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4761 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z5856,Z1392,Z1392⟩,(R u107 Z2273 107),(R Z3205 u128 128)⟩,⟨⟨Z300,(R (R (R Z4979 u12 12) u76 76) u90 90),Z300,Z300⟩,⟨(R (R Z1619 u87 87) u93 93),Z7255,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R u49 Z2529 49),Z3615⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5056 u12 12) u76 76),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1913,Z7692,Z1913,Z1913⟩,Z2769,Z3882⟩,⟨⟨Z1019,Z5248,Z1019,Z1019⟩,Z2067,Z2973,Z4360⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1426,(R (R Z6970 u64 64) u128 128),Z1426,Z1426⟩,(R u109 Z2327 109),Z3322⟩,⟨⟨Z353,(R (R Z4998 u12 12) u76 76),Z353,Z353⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7443 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2604 113),Z3680⟩,⟨⟨(R u80 Z812 80),(R Z5082 u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1973,(R (R Z7822 u64 64) u128 128),Z1973,Z1973⟩,Z2787,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩,⟨⟨(R Z1093 u93 93),(R Z5347 u90 90),(R Z1093 u93 93),(R Z1093 u93 93)⟩,Z2089,(R u43 Z3018 43),Z4596⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4930 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 Z1490 29) u30 30),Z7089,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u109 Z2360 109),Z3451⟩,⟨⟨(R u65 Z440 65),(R (R Z5024 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1782,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z1782,Z1782⟩,Z2665,Z3741⟩,⟨⟨Z883,(R Z5135 u78 78),Z883,Z883⟩,(R Z2020 u47 47),(R Z2839 u87 87),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨(R u23 Z1163 23),(R Z5636 u90 90),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R Z2177 u41 41),(R Z3077 u64 64),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4743 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1327,Z5777,Z1327,Z1327⟩,(R u107 Z2240 107),Z3158⟩,⟨⟨Z270,(R (R (R Z4953 u12 12) u76 76) u90 90),Z270,Z270⟩,⟨(R u29 Z1585 29),(R (R Z7226 u64 64) u128 128),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2514 113),Z3570⟩,⟨⟨(R u107 Z556 107),(R (R Z5044 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1876,(R (R Z7662 u24 24) u88 88),Z1876,Z1876⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨Z991,(R Z5181 u78 78),Z991,Z991⟩,Z2055,(R u113 Z2924 113),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1408,(R (R Z6794 u24 24) u88 88),Z1408,Z1408⟩,(R u45 Z2299 45),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u23 Z317 23),(R (R (R Z4984 u12 12) u76 76) u90 90),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1625,(R (R Z7286 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2551 113),Z3619⟩,⟨⟨Z724,(R Z5064 u78 78),Z724,Z724⟩,⟨(R u109 Z1930 109),(R (R Z7711 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2774,Z3886⟩,⟨⟨Z1035,Z5256,Z1035,Z1035⟩,Z2077,Z2984,(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1446,Z6982,Z1446,Z1446⟩,(R u45 Z2331 45),Z3328⟩,⟨⟨Z383,(R (R Z5012 u12 12) u76 76),Z383,Z383⟩,⟨Z1742,(R (R Z7485 u64 64) u128 128),Z1742,Z1742⟩,(R u113 Z2616 113),Z3686⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z5118 u78 78) u90 90),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1985,(R (R Z7839 u64 64) u128 128),Z1985,Z1985⟩,(R u23 Z2807 23),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨Z1102,(R Z5592 u90 90),Z1102,Z1102⟩,Z2093,(R u107 Z3035 107),Z4612⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4934 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,(R (R Z2456 u47 47) u64 64),Z3456⟩,⟨⟨Z466,(R (R Z5028 u12 12) u76 76),Z466,Z466⟩,⟨(R u107 Z1815 107),(R (R Z7596 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2669,Z3760⟩,⟨⟨Z922,(R Z5150 u78 78),Z922,Z922⟩,Z2028,(R Z2861 u64 64),(R (R Z4101 u12 12) u76 76)⟩,⟨⟨(R u29 Z1266 29),(R Z5648 u90 90),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2202 u105 105),(R Z3100 u128 128),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4747 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1361,Z5782,Z1361,Z1361⟩,(R u43 Z2244 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z285,(R (R Z4958 u12 12) u76 76),Z285,Z285⟩,⟨(R u23 Z1589 23),(R (R Z7236 u24 24) u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2518 113),Z3578⟩,⟨⟨Z618,(R (R Z5048 u12 12) u76 76),Z618,Z618⟩,⟨Z1884,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z1884,Z1884⟩,(R u113 Z2726 113),Z3874⟩,⟨⟨Z998,(R Z5186 u78 78),Z998,Z998⟩,Z2059,(R Z2942 u105 105),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1413,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1413,Z1413⟩,(R u45 Z2310 45),Z3250⟩,⟨⟨Z333,(R (R (R Z4988 u12 12) u76 76) u90 90),Z333,Z333⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z7423 u24 24) u88 88),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u113 Z2555 113),Z3654⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5068 u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1947,(R (R Z7753 u64 64) u128 128),Z1947,Z1947⟩,Z2779,Z4004⟩,⟨⟨(R Z1040 u88 88),Z5273,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2081,(R Z2994 u90 90),Z4492⟩⟩,⟨⟨⟨Z173,(R (R (R Z4920 u12 12) u76 76) u78 78),Z173,Z173⟩,⟨(R Z1461 u90 90),(R (R Z7015 u64 64) u128 128),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u45 Z2335 45),Z3378⟩,⟨⟨(R u80 Z390 80),(R (R Z5016 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1770,(R (R Z7504 u24 24) u88 88),Z1770,Z1770⟩,Z2633,Z3712⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5123 u78 78) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1990,(R (R Z7848 u64 64) u128 128),Z1990,Z1990⟩,Z2821,(R (R (R Z4072 u12 12) u76 76) u90 90)⟩,⟨⟨(R u94 Z1129 94),(R Z5609 u90 90),(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2098,(R u107 Z3044 107),Z4628⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4939 u12 12) u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1573 29),Z7146,(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3463⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5032 u12 12) u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z7629 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3764⟩,⟨⟨(R Z933 u90 90),(R Z5154 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,Z2041,(R (R Z2866 u24 24) u64 64),(R (R Z4106 u12 12) u76 76)⟩,⟨⟨(R (R Z1302 u90 90) u93 93),Z5663,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,(R Z2206 u105 105),(R Z3104 u128 128),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4751 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1385,Z5795,Z1385,Z1385⟩,(R u43 Z2250 43),(R u94 Z3193 94)⟩,⟨⟨(R Z295 u78 78),(R (R Z4962 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1604,Z7246,Z1604,Z1604⟩,Z2522,Z3595⟩,⟨⟨(R u109 Z657 109),(R (R Z5052 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1888,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z1888,Z1888⟩,Z2754,Z3878⟩,⟨⟨Z1005,(R Z5192 u78 78),Z1005,Z1005⟩,Z2063,Z2958,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1418,(R (R Z6934 u24 24) u88 88),Z1418,Z1418⟩,(R u109 Z2316 109),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z4993 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u80 Z1654 80) 94),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R u94 (R u80 Z1654 80) 94),(R u94 (R u80 Z1654 80) 94)⟩,Z2574,Z3671⟩,⟨⟨(R u80 Z756 80),(R Z5072 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1959,(R (R Z7802 u64 64) u128 128),Z1959,Z1959⟩,Z2783,Z4040⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5300,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,Z2085,(R Z2998 u90 90),Z4576⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4925 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z7036 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2339 45),Z3399⟩,⟨⟨Z406,(R (R Z5020 u12 12) u76 76),Z406,Z406⟩,⟨Z1778,Z7554,Z1778,Z1778⟩,Z2661,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1994,(R Z2835 u87 87),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R Z1144 u88 88),(R Z5614 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2155,(R Z3073 u64 64),Z4648⟩⟩,⟨⟨⟨Z244,(R (R Z4944 u12 12) u76 76),Z244,Z244⟩,⟨(R u23 Z1577 23),(R (R Z7190 u24 24) u88 88),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2506 113),Z3488⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5036 u12 12) u76 76),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1858,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z1858,Z1858⟩,Z2677,Z3823⟩,⟨⟨Z970,(R Z5159 u78 78),Z970,Z970⟩,(R Z2047 u111 111),Z2878,(R (R Z4114 u12 12) u76 76)⟩,⟨⟨Z1310,Z5677,Z1310,Z1310⟩,(R u43 Z2222 43),(R u45 (R u29 Z3121 29) 45),(R (R (R Z4733 u12 12) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4739 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1321,Z5771,Z1321,Z1321⟩,(R u107 Z2229 107),(R u109 Z3143 109)⟩,⟨⟨Z265,(R (R Z4949 u12 12) u76 76),Z265,Z265⟩,⟨Z1582,(R (R Z7214 u64 64) u128 128),Z1582,Z1582⟩,(R u113 Z2511 113),Z3563⟩,⟨⟨(R u43 Z532 43),(R (R Z5041 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1869,(R (R Z7650 u24 24) u88 88),Z1869,Z1869⟩,(R u113 Z2708 113),Z3858⟩,⟨⟨Z986,(R Z5174 u78 78),Z986,Z986⟩,Z2052,(R (R Z2891 u88 88) u128 128),(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4764 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,Z5860,Z1394,Z1394⟩,(R u107 Z2274 107),Z3211⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4981 u12 12) u76 76) u90 90),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z7256 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u49 Z2532 49),Z3616⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5060 u78 78) u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u109 Z1918 109),Z7694,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2770,Z3883⟩,⟨⟨Z1029,Z5249,Z1029,Z1029⟩,Z2068,Z2975,(R Z4446 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1428,(R (R Z6972 u24 24) u88 88),Z1428,Z1428⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3325⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4999 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7451,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2605 113),Z3682⟩,⟨⟨(R u80 Z813 80),(R Z5084 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1975,(R (R Z7826 u64 64) u128 128),Z1975,Z1975⟩,Z2795,(R (R Z4054 u12 12) u76 76)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z5358,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,Z2090,(R u107 Z3028 107),Z4600⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4931 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1560 94),Z7101,(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u109 Z2361 109),Z3452⟩,⟨⟨(R u65 Z449 65),(R (R Z5025 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1784,Z7578,Z1784,Z1784⟩,Z2666,Z3756⟩,⟨⟨Z894,(R Z5136 u78 78),Z894,Z894⟩,(R Z2021 u47 47),Z2840,(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R u23 Z1164 23),(R Z5638 u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R Z2178 u41 41),(R Z3078 u64 64),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4744 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1329 u30 30),Z5778,(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z3179 u64 64)⟩,⟨⟨Z272,(R (R Z4954 u12 12) u76 76),Z272,Z272⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z7227 u24 24) u88 88),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R u113 Z2515 113),Z3572⟩,⟨⟨(R u107 Z557 107),(R (R Z5045 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1877,(R (R Z7663 u24 24) u88 88),Z1877,Z1877⟩,(R u113 Z2718 113),Z3863⟩,⟨⟨Z992,(R Z5183 u78 78),Z992,Z992⟩,Z2056,(R u113 Z2928 113),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4828 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1409,(R (R Z6819 u24 24) u88 88),Z1409,Z1409⟩,(R u45 Z2300 45),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4985 u12 12) u76 76) u90 90),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R Z7292 u64 64) u128 128),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,(R u113 Z2552 113),Z3620⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5065 u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1939,(R (R Z7732 u64 64) u128 128),Z1939,Z1939⟩,Z2775,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),Z5257,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2078,Z2986,(R Z4460 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1448,Z6984,Z1448,Z1448⟩,(R u45 Z2332 45),Z3337⟩,⟨⟨(R u80 Z384 80),(R (R Z5013 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1755,(R (R Z7488 u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2617 113),Z3688⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5119 u78 78) u90 90),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1986,(R (R Z7841 u64 64) u128 128),Z1986,Z1986⟩,Z2815,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5593 u90 90),Z1105,Z1105⟩,Z2094,(R u107 Z3037 107),Z4616⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4935 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),Z7118,(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,(R (R Z2457 u16 16) u47 47),Z3458⟩,⟨⟨Z477,(R (R Z5029 u12 12) u76 76),Z477,Z477⟩,⟨(R u107 Z1818 107),Z7610,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670,Z3761⟩,⟨⟨(R Z930 u90 90),(R Z5151 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,Z2032,(R Z2863 u24 24),(R (R Z4102 u12 12) u76 76)⟩,⟨⟨Z1278,(R Z5650 u90 90),Z1278,Z1278⟩,(R Z2203 u105 105),(R Z3101 u128 128),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4748 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1381,Z5783,Z1381,Z1381⟩,(R u43 Z2245 43),(R Z3183 u30 30)⟩,⟨⟨Z286,(R (R Z4959 u12 12) u76 76),Z286,Z286⟩,⟨(R u23 Z1590 23),(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2519 113),Z3589⟩,⟨⟨(R u45 Z622 45),(R (R Z5049 u12 12) u76 76),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1885,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z1885,Z1885⟩,Z2734,Z3875⟩,⟨⟨Z999,(R Z5187 u78 78),Z999,Z999⟩,Z2060,Z2946,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4865,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1414,Z6861,Z1414,Z1414⟩,(R u45 Z2311 45),Z3252⟩,⟨⟨Z335,(R (R (R Z4989 u12 12) u76 76) u90 90),Z335,Z335⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7424 u24 24) u88 88),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2556 113),Z3656⟩,⟨⟨(R Z750 u47 47),(R Z5069 u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1950,(R (R Z7762 u64 64) u128 128),Z1950,Z1950⟩,Z2780,Z4012⟩,⟨⟨(R Z1041 u88 88),Z5282,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2082,(R Z2995 u90 90),Z4512⟩⟩,⟨⟨⟨Z179,(R (R Z4921 u12 12) u76 76),Z179,Z179⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z7026 u64 64) u128 128),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,(R u45 Z2336 45),Z3380⟩,⟨⟨(R u80 Z394 80),(R (R Z5017 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1771,(R (R Z7507 u24 24) u88 88),Z1771,Z1771⟩,Z2645,Z3713⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5124 u78 78) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1991,Z2827,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R u94 Z1138 94),(R Z5610 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2099,(R u107 Z3045 107),Z4632⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4940 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z7149,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,(R u80 Z2479 80),Z3464⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5033 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z7633 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2674,Z3773⟩,⟨⟨(R Z934 u90 90),(R Z5155 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,(R Z2043 u111 111),Z2867,(R (R Z4108 u12 12) u76 76)⟩,⟨⟨(R Z1304 u90 90),Z5665,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2212 43),Z3105,Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4755 u78 78) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1387,Z5802,Z1387,Z1387⟩,(R u107 Z2269 107),(R u94 Z3202 94)⟩,⟨⟨(R Z297 u78 78),(R (R Z4963 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1605,(R (R Z7247 u64 64) u128 128),Z1605,Z1605⟩,(R u49 Z2524 49),Z3596⟩,⟨⟨(R u109 Z659 109),(R (R Z5053 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1889,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z1889,Z1889⟩,Z2757,Z3879⟩,⟨⟨Z1009,(R Z5241 u90 90),Z1009,Z1009⟩,Z2064,Z2959,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4908 u12 12) u76 76) u78 78) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1420,(R (R Z6945 u64 64) u128 128),Z1420,Z1420⟩,(R u109 Z2317 109),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z350 u87 87),(R (R Z4994 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u80 Z1663 80) 94),Z7434,(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,(R u49 Z2579 49),Z3672⟩,⟨⟨(R u80 Z758 80),(R Z5078 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1962,Z7805,Z1962,Z1962⟩,Z2784,Z4044⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5301,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,Z2086,Z2999,Z4580⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4927 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u29 Z1487 29) u30 30),Z7043,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,(R u109 Z2356 109),Z3417⟩,⟨⟨(R u1 Z414 1),(R (R Z5021 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1779,(R (R Z7567 u24 24) u88 88),Z1779,Z1779⟩,Z2662,Z3733⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5130 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1995,(R Z2836 u87 87),(R (R Z4083 u12 12) u76 76)⟩,⟨⟨(R u23 Z1159 23),(R Z5615 u90 90),(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2173,(R Z3074 u64 64),Z4650⟩⟩,⟨⟨⟨Z247,(R (R Z4945 u12 12) u76 76),Z247,Z247⟩,⟨Z1578,Z7191,Z1578,Z1578⟩,(R u113 Z2507 113),Z3496⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5037 u12 12) u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1862,(R (R Z7644 u24 24) u88 88),Z1862,Z1862⟩,Z2679,Z3826⟩,⟨⟨Z971,(R Z5164 u78 78),Z971,Z971⟩,(R Z2048 u111 111),(R Z2887 u128 128),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨Z1311,Z5678,Z1311,Z1311⟩,(R u43 Z2223 43),(R u45 (R u29 Z3125 29) 45),(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22933 ok22933)
