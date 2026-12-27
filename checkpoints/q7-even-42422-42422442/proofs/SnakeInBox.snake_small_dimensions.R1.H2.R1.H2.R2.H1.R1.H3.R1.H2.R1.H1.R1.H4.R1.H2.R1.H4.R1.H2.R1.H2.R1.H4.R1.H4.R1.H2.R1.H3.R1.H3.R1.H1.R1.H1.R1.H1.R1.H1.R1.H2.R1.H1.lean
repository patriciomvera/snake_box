import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s17871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371873817837565493278) (lf 57349) (lf 57349)) (node (lf 15906349221) (lf 747678905762365460) (lf 15906349221) (lf 15906349221)) (lf 44535523123217) (lf 141304224768189)) (node (node (lf 7379382255801213173892) (lf 1004392886386851854) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64324987412501) (lf 1153049059096592422) (lf 64324987412501) (lf 64324987412501)) (lf 1810587) (lf 3162407)) (node (node (lf 3288473613) (lf 1004406082405629994) (lf 3288473613) (lf 3288473613)) (node (lf 1548349) (lf 1153049061915164752) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 3342701)) (node (node (lf 253979) (lf 1004417079266902084) (lf 253979) (lf 253979)) (lf 1630279) (lf 68727597867061) (lf 95667712540696))) (node (node (node (lf 4630585349) (lf 9371810780636921724982) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994319) (lf 9002947938064399990804) (lf 34637904994319) (lf 34637904994319)) (lf 1744981) (lf 2089087)) (node (node (lf 7453250302387237781643) (lf 1004396185324437524) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 134148203675696) (lf 99517816152213) (lf 99517816152213)) (lf 14832804045) (lf 3391797)) (node (node (lf 3422724115) (lf 140751649718314) (lf 3422724115) (lf 3422724115)) (lf 4228309039) (lf 7449976939) (lf 3375485)) (node (node (lf 532511) (lf 140753864745076) (lf 532511) (lf 532511)) (lf 128107132035269) (lf 9298262528114529304756) (lf 1294366))) (node (node (node (lf 13221798021) (lf 1004392885984198664) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 7010564478907416199204) (lf 131403384971407) (lf 131403384971407)) (lf 1777863) (lf 9408965512754617893054)) (node (node (lf 43432789811215) (lf 950357388916310052) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015642841255) (lf 140749434191922) (lf 105015642841255) (lf 105015642841255)) (lf 1925351) (lf 3440961)) (node (node (lf 117110136316053) (lf 116010422566962) (lf 117110136316053) (lf 117110136316053)) (lf 140200551768223) (lf 1639370194860933196) (lf 83572547584016)) (node (node (lf 1324114369164197927) (lf 9002677717688710758412) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 59928820162629) (lf 66528306077753) (lf 109963377180726))) (node (node (node (lf 9739988966106397196292) (lf 1004384090159480844) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289920813158069854226) (lf 9002893903664964468772) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 991321) (lf 3195149)) (node (node (lf 6420178585566483398790) (lf 1004396186532397094) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524816023605) (lf 1098986069003108408) (lf 66524816023605) (lf 66524816023605)) (lf 15638241477) (lf 3318163)) (node (node (lf 10671546503) (lf 134155384815672) (lf 10671546503) (lf 10671546503)) (lf 4362543153) (lf 140203773255855) (lf 9298023783451228373008)) (node (node (lf 127554490237064) (lf 1153051256375050252) (lf 127554490237064) (lf 127554490237064)) (lf 8707854107422429315212) (lf 1153058410315284696) (lf 1736788)))) (node (node (node (node (lf 155655) (lf 9371810776238875213870) (lf 155655) (lf 155655)) (node (lf 129754989936804) (lf 1153014973027663892) (lf 129754989936804) (lf 129754989936804)) (lf 114912858316945) (lf 141304224719037)) (node (node (lf 2885804043) (lf 122605076348942) (lf 2885804043) (lf 2885804043)) (node (lf 31339638464533) (lf 9002812842170206535722) (lf 31339638464533) (lf 31339638464533)) (lf 1728667) (lf 3326247)) (node (node (lf 44533509398537) (lf 1004410480452206634) (lf 44533509398537) (lf 44533509398537)) (lf 68723839311925) (lf 1908841) (lf 3342703)) (node (node (lf 86871821664394) (lf 1098994320709419076) (lf 86871821664394) (lf 86871821664394)) (lf 13490512007) (lf 136905641320661) (lf 9150395792063801491480))) (node (node (node (lf 2483200005) (lf 9150539929242110165056) (lf 2483200005) (lf 2483200005)) (node (lf 25841409253391) (lf 1153055654958497812) (lf 25841409253391) (lf 25841409253391)) (lf 102762974726248130400632852) (lf 14093884496544902529086)) (node (node (lf 1207006482650996746) (lf 950362885400789012) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 134702859460773) (lf 140750642249776) (lf 134702859460773) (lf 134702859460773)) (lf 1827023) (lf 3408183)) (node (node (lf 12013723795) (lf 116011093688368) (lf 12013723795) (lf 12013723795)) (lf 8523341871) (lf 16846266603) (lf 3506557)) (node (node (lf 1351717) (lf 9002677715489687502856) (lf 1351717) (lf 1351717)) (lf 128107668971721) (lf 8523800631) (lf 100067235512366))) (node (node (node (lf 2617319431) (lf 122604673695752) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 8707664933691781955620) (lf 131404458745999) (lf 131404458745999)) (lf 2023635) (lf 141304224751809)) (node (node (lf 96216999387275) (lf 1004406082002976804) (lf 96216999387275) (lf 96216999387275)) (node (lf 855784546461073558) (lf 9002866889763781591090) (lf 855784546461073558) (lf 855784546461073558)) (lf 1876069) (lf 3342661)) (node (node (lf 954862087250813074) (lf 1004410480989077554) (lf 954862087250813074) (lf 954862087250813074)) (lf 9371810785588483047582) (lf 16980484325) (lf 100065222246416)) (node (node (lf 11745419399) (lf 1153012773467504652) (lf 11745419399) (lf 11745419399)) (lf 100344827939109294114947084) (lf 13872496543863466033208) (lf 136351656640566))) (node (node (node (lf 9740205143287027277828) (lf 1004396184787566604) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133053122248883) (lf 1153049058962374692) (lf 133053122248883) (lf 133053122248883)) (lf 16711885013) (lf 3162383)) (node (node (lf 7600842271574581174406) (lf 1004407181648838694) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11511308769138242404404) (lf 140753058463800) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 16443547845) (lf 3490145)) (node (node (lf 1677893641) (lf 950367286131720252) (lf 1677893641) (lf 1677893641)) (lf 17181450430) (lf 1144045712696787118) (lf 9298275985030361579536)) (node (node (lf 1342130966160039946) (lf 1153011674090078222) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 12322920481182758551622) (lf 2056315) (lf 2080894)))) (node (node (node (node (lf 1204357) (lf 9150404814656219037748) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 9002812830075578630164) (lf 1433647) (lf 1433647)) (lf 941365585509941392) (lf 139104664395965)) (node (node (lf 10403029131) (lf 1004410478573158414) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 1153049059365027882) (lf 64325524299797) (lf 64325524299797)) (lf 9224371956932425629850) (lf 3309867)) (node (node (lf 114908697059465) (lf 1044957720505810986) (lf 114908697059465) (lf 114908697059465)) (lf 16980123837) (lf 1621361843598295112) (lf 3375481)) (node (node (lf 105014032031895) (lf 1071979320820219984) (lf 105014032031895) (lf 105014032031895)) (lf 57729796874309) (lf 136905641205973) (lf 9150449835259330035736))) (node (node (node (lf 10000343173) (lf 112163608428616) (lf 10000343173) (lf 10000343173)) (node (lf 61027123585063) (lf 9002776810074652622884) (lf 61027123585063) (lf 61027123585063)) (lf 8117540287063797563540) (lf 141304358953151)) (node (node (lf 112709673787531) (lf 1062965520469164052) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098981675319574692) (lf 140753863868464) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 843877) (lf 3227961)) (node (node (lf 46732801155093) (lf 122608700391472) (lf 46732801155093) (lf 46732801155093)) (lf 106115691372703) (lf 16040943819) (lf 3408255)) (node (node (lf 1315106070263537668) (lf 140746615554056) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 8560262138234951729288) (lf 16712130743) (lf 100067638165556))) (node (node (node (lf 11208302727) (lf 1004417075240370184) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 846766893926121508) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1826967) (lf 141304291852480)) (node (node (lf 113809185431687) (lf 1044957720103157796) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974220062870) (lf 9003074055346641010738) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047258149) (lf 3457359)) (node (node (lf 3691192343) (lf 1098994319501459506) (lf 3691192343) (lf 3691192343)) (lf 35738356260913) (lf 1957999) (lf 136349106503696)) (node (node (lf 100617059360903) (lf 801717703244398604) (lf 100617059360903) (lf 100617059360903)) (lf 114912724033677) (lf 141303956300021) (lf 116561118134336))) (node (node (node (lf 13490004103) (lf 950363984375562252) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 1153014974235623462) (lf 1482805) (lf 1482805)) (lf 16711884953) (lf 3408159)) (node (node (lf 1140973581) (lf 1062972118746890278) (lf 1140973581) (lf 1140973581)) (node (lf 4228358187) (lf 140753863868472) (lf 4228358187) (lf 4228358187)) (lf 7449944167) (lf 3211625)) (node (node (lf 84122774184073) (lf 1071979319478042684) (lf 84122774184073) (lf 84122774184073)) (lf 11953940565910847266820) (lf 111830139851395719213236274) (lf 100065759117336)) (node (node (lf 128654538793098) (lf 140747018272782) (lf 128654538793098) (lf 128654538793098)) (lf 131405532717199) (lf 17114833147) (lf 7084333437505344225310)))) (node (node (node (node (lf 80273610948740) (lf 9298023803242437673012) (lf 80273610948740) (lf 80273610948740)) (node (lf 61026184060971) (lf 1098959680723943444) (lf 61026184060971) (lf 61026184060971)) (lf 696403) (lf 9445872513900345000124)) (node (node (lf 11476787339) (lf 1062972117136277518) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 1098976173398310960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1024093) (lf 3244337)) (node (node (lf 936828446616682632) (lf 1071979318270083114) (lf 936828446616682632) (lf 936828446616682632)) (lf 4362592311) (lf 16712016101) (lf 3506553)) (node (node (lf 999903581552427150) (lf 1071986468652433516) (lf 999903581552427150) (lf 999903581552427150)) (lf 114912455614661) (lf 9298276040563618513108) (lf 105563719991326))) (node (node (node (lf 11074117765) (lf 14965956656) (lf 11074117765) (lf 11074117765)) (node (lf 96218744414351) (lf 1098968476816900132) (lf 96218744414351) (lf 96218744414351)) (lf 974871) (lf 9445881521099734106334)) (node (node (lf 13758505101) (lf 1004393987374891044) (lf 13758505101) (lf 13758505101)) (node (lf 34638441930791) (lf 936846584397103154) (lf 34638441930791) (lf 34638441930791)) (lf 1594336947366314084) (lf 3522875)) (node (node (lf 117108257235091) (lf 130856849883184) (lf 117108257235091) (lf 117108257235091)) (lf 140200686117023) (lf 9224444023324234301610) (lf 3539327)) (node (node (lf 12148056197) (lf 140746615619592) (lf 12148056197) (lf 12148056197)) (lf 15772262603) (lf 17114783927) (lf 136351522422836))) (node (node (node (lf 11208417415) (lf 1071979315988381704) (lf 11208417415) (lf 11208417415)) (node (lf 167129056133136) (lf 1098968476816965668) (lf 167129056133136) (lf 167129056133136)) (lf 729173) (lf 3178761)) (node (node (lf 96217938911371) (lf 1099000915631702052) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558553) (lf 1098981670956531768) (lf 35737953558553) (lf 35737953558553)) (lf 7852564517) (lf 3424599)) (node (node (lf 10268893319) (lf 122608163455032) (lf 10268893319) (lf 10268893319)) (lf 4362592305) (lf 13503516619794991923246) (lf 9371729694952907980816)) (node (node (lf 15637733513) (lf 140746884055052) (lf 15637733513) (lf 15637733513)) (lf 8707854109071898132676) (lf 141303956283609) (lf 139650862661696))) (node (node (node (lf 10268844169) (lf 1071979316256817164) (lf 10268844169) (lf 10268844169)) (node (lf 64325255864371) (lf 140748628885542) (lf 64325255864371) (lf 64325255864371)) (lf 1827037) (lf 3227941)) (node (node (lf 44533509398543) (lf 950357389318963242) (lf 44533509398543) (lf 44533509398543)) (node (lf 4228276267) (lf 1153055657777070142) (lf 4228276267) (lf 4228276267)) (lf 16040927463) (lf 3178861)) (node (node (lf 118757524684948) (lf 1004417078864248894) (lf 118757524684948) (lf 118757524684948)) (lf 954875284611965060) (lf 16846315699) (lf 136349643374616)) (node (node (lf 12684976269) (lf 7010501419716539875348) (lf 12684976269) (lf 12684976269)) (lf 8781650092566125265038) (lf 17114816747) (lf 7600878300367170224158))))) (node (node (node (node (node (lf 90117) (lf 138549069316126) (lf 90117) (lf 90117)) (node (lf 15906152589) (lf 6567806583544469602324) (lf 15906152589) (lf 15906152589)) (lf 5436448841) (lf 139105067245757)) (node (node (lf 1138699) (lf 1004393985898496014) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1153051258119880742) (lf 33538930286629) (lf 33538930286629)) (lf 1827027) (lf 3211559)) (node (node (lf 44533509398541) (lf 950363986388828202) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362575925) (lf 1153051260938453072) (lf 4362575925) (lf 4362575925)) (lf 16040911015) (lf 3162479)) (node (node (lf 221195) (lf 1044957722250641476) (lf 221195) (lf 221195)) (lf 5302198343) (lf 66528305913909) (lf 6715425574329711493144))) (node (node (node (lf 1409392645) (lf 9371873831031705026614) (lf 1409392645) (lf 1409392645)) (node (lf 61027123601455) (lf 1153035863748902932) (lf 61027123601455) (lf 61027123601455)) (lf 64327135043605) (lf 69826975227967)) (node (node (lf 1155085) (lf 116008409235476) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 17180327984) (lf 134702322573477) (lf 134702322573477)) (lf 16980353237) (lf 3424565)) (node (node (lf 10134659219) (lf 116010422517808) (lf 10134659219) (lf 10134659219)) (lf 4228309023) (lf 7315742763) (lf 3391869)) (node (node (lf 204817) (lf 630578718380752904) (lf 204817) (lf 204817)) (lf 114912455598217) (lf 9298276040562678857908) (lf 136350046027806))) (node (node (node (lf 7231862348606289805445) (lf 1004393985495842824) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015105872015) (lf 7231925407792333471780) (lf 105015105872015) (lf 105015105872015)) (lf 2023641) (lf 141304359002361)) (node (node (lf 43433863553039) (lf 1004400584444756004) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841239) (lf 7010609522600271380530) (lf 105015642841239) (lf 105015642841239)) (lf 1990887) (lf 3547567)) (node (node (lf 117110136283269) (lf 122607492333618) (lf 117110136283269) (lf 117110136283269)) (lf 1144019871287656622) (lf 13429788191944845590604) (lf 86871082516496)) (node (node (lf 1324114368627269638) (lf 6567779557548658819084) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 44535388872717) (lf 66527500640313) (lf 112162400469046))) (node (node (node (lf 9740205138888510980100) (lf 1004392886252634124) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 1153029267752779812) (lf 100617462112403) (lf 100617462112403)) (lf 729113) (lf 3244301)) (node (node (lf 7600770206283894702214) (lf 122606686961702) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279119897) (lf 140750642249784) (lf 66524279119897) (lf 66524279119897)) (lf 15638241445) (lf 3375457)) (node (node (lf 12282224791) (lf 17181597752) (lf 12282224791) (lf 12282224791)) (lf 11806208975238779568176) (lf 1144045712696983758) (lf 109960827043856)) (node (node (lf 15570616456) (lf 6567779558648170446862) (lf 15570616456) (lf 15570616456)) (lf 8707854109071898083468) (lf 1121531563521933528) (lf 138552693194836)))) (node (node (node (node (lf 155659) (lf 9371873826633658515502) (lf 155659) (lf 155659)) (node (lf 129753781928076) (lf 801722101290909716) (lf 129753781928076) (lf 129753781928076)) (lf 114912858284177) (lf 141304224653501)) (node (node (lf 2885902347) (lf 122605076414478) (lf 2885902347) (lf 2885902347)) (node (lf 64325255864357) (lf 1098971775351849002) (lf 64325255864357) (lf 64325255864357)) (lf 2056395) (lf 3162411)) (node (node (lf 5436219409) (lf 950373881993625642) (lf 5436219409) (lf 5436219409)) (lf 1423205656265465908) (lf 1621361843598311524) (lf 3482023)) (node (node (lf 1302559) (lf 1099000917779185732) (lf 1302559) (lf 1302559)) (lf 13893165191) (lf 139104664576213) (lf 7084369463003828371480))) (node (node (node (lf 4630683653) (lf 9298113881832055013440) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 6567788577942053109796) (lf 61026049810471) (lf 61026049810471)) (lf 134704738771093) (lf 141304358985967)) (node (node (lf 1207006482449645572) (lf 950367283447365652) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702859460757) (lf 140751447654448) (lf 134702859460757) (lf 134702859460757)) (lf 2089183) (lf 3424567)) (node (node (lf 12013756563) (lf 122608163455024) (lf 12013756563) (lf 12013756563)) (lf 8523341855) (lf 15906726091) (lf 3539325)) (node (node (lf 160532187619332) (lf 6567779555349635563528) (lf 160532187619332) (lf 160532187619332)) (lf 128107132035209) (lf 16712130803) (lf 105564793733166))) (node (node (node (lf 2617368583) (lf 950362884595482632) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664260774) (lf 8781451909986754379812) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1728663) (lf 141304291885304)) (node (node (lf 113809185431691) (lf 1004407181514620964) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989974220161190) (lf 1153025970157371442) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315726437) (lf 3375433)) (node (node (lf 7822230218758660702340) (lf 950373882530496562) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1144019320927797406) (lf 15906676941) (lf 105562780467216)) (node (node (lf 12282290311) (lf 1153014972490792972) (lf 12282290311) (lf 12282290311)) (lf 114912724082829) (lf 113643491687329514818043960) (lf 138550679928886))) (node (node (node (lf 84122371432583) (lf 122604942131212) (lf 84122371432583) (lf 84122371432583)) (node (lf 1089971177462849682) (lf 9003074047650059616292) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14564368537) (lf 3293455)) (node (node (lf 7600842271574514024582) (lf 1004410480183771174) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11511308769138242404376) (lf 1099008059235991608) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 16443547813) (lf 3514795)) (node (node (lf 3825410069) (lf 1004410481660166204) (lf 3825410069) (lf 3825410069)) (lf 17181450428) (lf 1144045712428351662) (lf 86871619387416)) (node (node (lf 11745452171) (lf 801718802756026382) (lf 11745452171) (lf 11745452171)) (lf 12322785372643846045710) (lf 8523849851) (lf 138555109113976)))) (node (node (node (node (lf 1138823) (lf 7822284277342989189172) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1153019371074240532) (lf 26941189349415) (lf 26941189349415)) (lf 114912791199888) (lf 139104127525053)) (node (node (lf 11476770955) (lf 1004417075643023374) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1153051258388316202) (lf 64324987297813) (lf 64324987297813)) (lf 1810525) (lf 3326251)) (node (node (lf 114908697043081) (lf 1062965521945559082) (lf 114908697043081) (lf 114908697043081)) (lf 16980091061) (lf 136904835915977) (lf 3408249)) (node (node (lf 999886538786652302) (lf 1062977070374420584) (lf 999886538786652302) (lf 999886538786652302)) (lf 57729259970569) (lf 136905641074869) (lf 9150539907251877609496))) (node (node (node (lf 11074084997) (lf 113263120072776) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 1153014974101405732) (lf 61026049777679) (lf 61026049777679)) (lf 9003002018649834406036) (lf 141304358887615)) (node (node (lf 13758472331) (lf 1062972117538930708) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319459988) (lf 846774590507515954) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 876645) (lf 3277113)) (node (node (lf 10182836929063844724740) (lf 122609505796144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 140200686117047) (lf 16040943787) (lf 3441023)) (node (node (lf 1482917) (lf 801715504221143048) (lf 1482917) (lf 1482917)) (lf 8560262142083443769480) (lf 17114783987) (lf 105565196386356))) (node (node (node (lf 13355786375) (lf 1044957718224109576) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622097) (lf 882795691481956388) (lf 35737416622097) (lf 35737416622097)) (lf 1630359) (lf 141304157634752)) (node (node (lf 96217938927759) (lf 1062972118612672548) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953558581) (lf 9003083062545895768114) (lf 35737953558581) (lf 35737953558581)) (lf 7852630117) (lf 3391829)) (node (node (lf 3691241495) (lf 1099000916571226162) (lf 3691241495) (lf 3691241495)) (lf 4362592317) (lf 69826438291535) (lf 138548129792016)) (node (node (lf 1035927981531652230) (lf 7010564465713276665868) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 121510062301325) (lf 136905775554793) (lf 1572928))) (node (node (node (lf 84122371432581) (lf 1004407179904008204) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538930286643) (lf 140748628820006) (lf 33538930286643) (lf 33538930286643)) (lf 1007691) (lf 3490079)) (node (node (lf 26939175854093) (lf 1071979318001647654) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228358171) (lf 1153025970828460092) (lf 4228358171) (lf 4228358171)) (lf 7047274535) (lf 3228009)) (node (node (lf 119307280490633) (lf 1098994320172548156) (lf 119307280490633) (lf 119307280490633)) (lf 11953940565911115702276) (lf 16577896691) (lf 105563317338136)) (node (node (lf 12684976293) (lf 1153051256509267982) (lf 12684976293) (lf 12684976293)) (lf 131405532684431) (lf 16980599027) (lf 9371729702649489375262)))) (node (node (node (node (lf 1089541) (lf 9150503893848021368884) (lf 1089541) (lf 1089541)) (node (lf 34637904994343) (lf 140747420925972) (lf 34637904994343) (lf 34637904994343)) (lf 1745107) (lf 9445872513899808129212)) (node (node (lf 13624270987) (lf 1071979316391034894) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 140749434142768) (lf 103915996995749) (lf 103915996995749)) (lf 6241820749) (lf 3326257)) (node (node (lf 114358941237388) (lf 1098994318964588586) (lf 114358941237388) (lf 114358941237388)) (lf 4362592303) (lf 15638241481) (lf 3539321)) (node (node (lf 8191210140077751713934) (lf 1099008065611399276) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128106595147973) (lf 9298276040563618513076) (lf 109961766567966))) (node (node (node (lf 13221601413) (lf 1004379691844468744) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971431) (lf 140748494602276) (lf 131403384971431) (lf 131403384971431)) (lf 12618104419557378146326) (lf 9445881521099733975230)) (node (node (lf 13758472325) (lf 950352990869733412) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 1062947375842525234) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892581) (lf 3195197)) (node (node (lf 117110136283283) (lf 134154579509296) (lf 117110136283283) (lf 117110136283283)) (lf 105015642808479) (lf 1941613) (lf 83572547584016)) (node (node (lf 12148056197) (lf 1153025967338799112) (lf 12148056197) (lf 12148056197)) (lf 13758980235) (lf 16577781943) (lf 138550545711156))) (node (node (node (lf 13356032135) (lf 1099000913752653832) (lf 13356032135) (lf 13356032135)) (node (lf 167130062790672) (lf 140748494667812) (lf 167130062790672) (lf 167130062790672)) (lf 8120901717) (lf 3227913)) (node (node (lf 113810124955787) (lf 140751649669156) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023607) (lf 140750105313336) (lf 66524816023607) (lf 66524816023607)) (lf 6778560549) (lf 3359067)) (node (node (lf 12282175639) (lf 122608297689144) (lf 12282175639) (lf 12282175639)) (lf 35738222010417) (lf 13503584176538449985582) (lf 9150395787665754980368)) (node (node (lf 15637717129) (lf 1153029266142167052) (lf 15637717129) (lf 15637717129)) (lf 8117504253868195217548) (lf 136905641238745) (lf 1638472))) (node (node (node (lf 110511187435657) (lf 1098994316951322636) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538661834789) (lf 1153025969352065062) (lf 33538661834789) (lf 33538661834789)) (lf 1810643) (lf 3260709)) (node (node (lf 1140957193) (lf 116009885696042) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455200006170) (lf 1153035866970128452) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 16577798375) (lf 3195245)) (node (node (lf 972861642219094152) (lf 1044957721847988286) (lf 972861642219094152) (lf 972861642219094152)) (lf 1026932878649892996) (lf 9224480056519836713138) (lf 138548666662936)) (node (node (lf 15906349227) (lf 7674584206371291693076) (lf 15906349227) (lf 15906349227)) (lf 1712209) (lf 2072701) (lf 100066161770526))))) (node (node (node (node (node (lf 155653) (lf 139648580960286) (lf 155653) (lf 155653)) (node (lf 15906349197) (lf 765693304271880212) (lf 15906349197) (lf 15906349197)) (lf 5436448785) (lf 139105067180221)) (node (node (lf 1006739467) (lf 950352989393338382) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 140748897255466) (lf 33538930286613) (lf 33538930286613)) (lf 1728715) (lf 3227943)) (node (node (lf 3288473609) (lf 1004407181917274154) (lf 3288473609) (lf 3288473609)) (node (lf 8389140541) (lf 1153051262549065832) (lf 8389140541) (lf 8389140541)) (lf 16577781927) (lf 3244399)) (node (node (lf 10671579283) (lf 1062972120760156228) (lf 10671579283) (lf 10671579283)) (lf 4899528711) (lf 68727329169461) (lf 7084360455804573614104))) (node (node (node (lf 2483134469) (lf 109964048269376) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 9003074038853966594068) (lf 61026184060943) (lf 61026184060943)) (lf 102762974726248130400632900) (lf 1720444884832141422)) (node (node (lf 1206973497100812292) (lf 122605479002132) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 134702322573461) (lf 855787287454646320) (lf 134702322573461) (lf 134702322573461)) (lf 16980353229) (lf 3522869)) (node (node (lf 10403094675) (lf 122607492284464) (lf 10403094675) (lf 10403094675)) (lf 8523341879) (lf 7449960491) (lf 3416479)) (node (node (lf 532505) (lf 1152998479547695112) (lf 532505) (lf 532505)) (lf 128107668906181) (lf 8523817079) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 950352988990685192) (lf 1105927) (lf 1105927)) (node (lf 131404458746023) (lf 7674647265562168016932) (lf 131404458746023) (lf 131404458746023)) (lf 1777815) (lf 141304359002305)) (node (node (lf 81604190059559036492267526) (lf 116009483042852) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135801968418983) (lf 9002857882564526833714) (lf 135801968418983) (lf 135801968418983)) (lf 1990891) (lf 3227973)) (node (node (lf 810731505810817156) (lf 950362887414054962) (lf 810731505810817156) (lf 810731505810817156)) (lf 1144019871287656606) (lf 16980484331) (lf 95667175669776)) (node (node (lf 1324114369164140550) (lf 738667308461096972) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 59928820162573) (lf 13872496543863466164312) (lf 116560447045686))) (node (node (node (lf 9740205143286557491204) (lf 1004393985764278284) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133602945163411) (lf 9002947946860493013028) (lf 133602945163411) (lf 133602945163411)) (lf 8120901657) (lf 3293453)) (node (node (lf 7600842263877932630150) (lf 122606687027238) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023577) (lf 1098992666072973368) (lf 66524816023577) (lf 66524816023577)) (lf 16443613413) (lf 3408225)) (node (node (lf 12282159239) (lf 17181696056) (lf 12282159239) (lf 12282159239)) (lf 141300197744829) (lf 1144045712696983726) (lf 112159850332176)) (node (node (lf 15570600072) (lf 738668407972724750) (lf 15570600072) (lf 15570600072)) (lf 61028331806735) (lf 1153058410315186392) (lf 2031736)))) (node (node (node (node (lf 1106053) (lf 9298276001523035996206) (lf 1106053) (lf 1106053)) (node (lf 129754989936780) (lf 7010564470111323176980) (lf 129754989936780) (lf 129754989936780)) (lf 114912724066449) (lf 141304224522429)) (node (node (lf 5033517067) (lf 1004406080526581774) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 140748897321002) (lf 64325255864341) (lf 64325255864341)) (lf 1663131) (lf 3195179)) (node (node (lf 79724190736521) (lf 1004417077522071594) (lf 79724190736521) (lf 79724190736521)) (lf 12953559221) (lf 1621353597059760200) (lf 3424627)) (node (node (lf 4228112399) (lf 140751649931332) (lf 4228112399) (lf 4228112399)) (lf 1035941177416278150) (lf 139104933028069) (lf 9150404799263056248856))) (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743823) (lf 6567806592340562624548) (lf 34637770743823) (lf 34637770743823)) (lf 134704470204565) (lf 141304358985919)) (node (node (lf 1207006482650996740) (lf 1004410478975811604) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 134702322458773) (lf 140753058463792) (lf 134702322458773) (lf 134702322458773)) (lf 1826975) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 122608297689136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638307647519) (lf 15906726059) (lf 3359103)) (node (node (lf 160535408967717) (lf 9002749773083725561864) (lf 160535408967717) (lf 160535408967717)) (lf 8560262142083443769540) (lf 17114800375) (lf 1425454))) (node (node (node (lf 2617434119) (lf 1004406080123928584) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 9002812838871671652388) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1827015) (lf 1157564759124410560)) (node (node (lf 87420906365063) (lf 1004410480049553444) (lf 87420906365063) (lf 87420906365063)) (node (lf 1107989974220161174) (lf 9002893911361545863218) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852597349) (lf 3375437)) (node (node (lf 954862087049461892) (lf 1062965522482430002) (lf 954862087049461892) (lf 954862087049461892)) (lf 1581121) (lf 16980484301) (lf 116557896908816)) (node (node (lf 15503646887) (lf 76969572433932) (lf 15503646887) (lf 15503646887)) (lf 112713566560397) (lf 13872496543862660726840) (lf 139650191573046))) (node (node (node (lf 9731907719) (lf 950357387305697292) (lf 9731907719) (lf 9731907719)) (node (lf 133052988022930) (lf 1153051257985663012) (lf 133052988022930) (lf 133052988022930)) (lf 16711885001) (lf 3277077)) (node (node (lf 1187857) (lf 1004417077253636134) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242387992) (lf 140753326932024) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 15369543845) (lf 3162467)) (node (node (lf 31337759285257) (lf 1004417078730031164) (lf 31337759285257) (lf 31337759285257)) (lf 46734412161093) (lf 9372022478413690945710) (lf 95667712540696)) (node (node (lf 15772016811) (lf 9002812826777043746830) (lf 15772016811) (lf 15772016811)) (lf 12322920481182758518798) (lf 1024123) (lf 139654620758136)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 34637904994347) (lf 936830091722686484) (lf 34637904994347) (lf 34637904994347)) (lf 114912791167120) (lf 9445872513900345131228)) (node (node (lf 13624254603) (lf 1044957718626762766) (lf 13624254603) (lf 13624254603)) (node (lf 93089501971846011145191444) (lf 97860293378096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 761941) (lf 3178801)) (node (node (lf 79724123619464) (lf 1062972119015325738) (lf 79724123619464) (lf 79724123619464)) (lf 138551351550132) (lf 16712016103) (lf 3424633)) (node (node (lf 999903581552459926) (lf 1071984269629177960) (lf 999903581552459926) (lf 999903581552459926)) (lf 57729796874249) (lf 139104664461525) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 113263388508236) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 801730896981262372) (lf 61027123585039) (lf 61027123585039)) (lf 9003002017000365523092) (lf 140204578824383)) (node (node (lf 9731940485) (lf 1098994317488193556) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 855781789896474674) (lf 1499191) (lf 1499191)) (lf 876647) (lf 3359035)) (node (node (lf 10182981059645284720644) (lf 129756532932656) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 106115691307167) (lf 16846250155) (lf 3473791)) (node (node (lf 1351813) (lf 9002812823478508863496) (lf 1351813) (lf 1351813)) (lf 5167996939) (lf 16577880247) (lf 116560312827956))) (node (node (node (lf 11208351879) (lf 1062965519663857672) (lf 11208351879) (lf 11208351879)) (node (lf 1369129474381430800) (lf 936838887815708708) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 2023575) (lf 3252619)) (node (node (lf 113810124972175) (lf 1071979317867429924) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339772813337) (lf 1153055656971763762) (lf 31339772813337) (lf 31339772813337)) (lf 7315693637) (lf 3424597)) (node (node (lf 10268893331) (lf 140752455090226) (lf 10268893331) (lf 10268893331)) (lf 35738356228145) (lf 69826438094895) (lf 139647641436176)) (node (node (lf 11208532105) (lf 9002812825677532119052) (lf 11208532105) (lf 11208532105)) (lf 130306155323533) (lf 141303956300009) (lf 136352327729216))) (node (node (node (lf 9731907717) (lf 1004410478438940684) (lf 9731907717) (lf 9731907717)) (node (lf 31339638579237) (lf 801731996895559718) (lf 31339638579237) (lf 31339638579237)) (lf 1007643) (lf 3178789)) (node (node (lf 26939175854089) (lf 116009885630506) (lf 26939175854089) (lf 26939175854089)) (node (lf 8254906429) (lf 1153052359107919932) (lf 8254906429) (lf 8254906429)) (lf 7449927751) (lf 3309929)) (node (node (lf 84122707067016) (lf 140751649865788) (lf 84122707067016) (lf 84122707067016)) (lf 117111478853765) (lf 16443662515) (lf 116558433779736)) (node (node (lf 11476967565) (lf 6567779561946705330196) (lf 11476967565) (lf 11476967565)) (lf 8781650092566125297862) (lf 16980599019) (lf 98966650126366)))) (node (node (node (node (lf 872488965) (lf 9298113875234985246772) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1153025968144105492) (lf 26941189316623) (lf 26941189316623)) (lf 1990867) (lf 9335178535360133824700)) (node (node (lf 11476885643) (lf 1004392886789505044) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 103358120001584) (lf 103915996995733) (lf 103915996995733)) (lf 8389369941) (lf 3162419)) (node (node (lf 114358941237384) (lf 1099000916034355242) (lf 114358941237384) (lf 114358941237384)) (lf 4362592287) (lf 16712016073) (lf 3187075)) (node (node (lf 253977) (lf 1099008066416705644) (lf 253977) (lf 253977)) (lf 110514274869385) (lf 9298276040563618382004) (lf 112160789856286))) (node (node (node (lf 11074183301) (lf 1004380791356112904) (lf 11074183301) (lf 11074183301)) (node (lf 105015105904783) (lf 801730897383931940) (lf 105015105904783) (lf 105015105904783)) (lf 1777875) (lf 9445881521099197104318)) (node (node (lf 918813498284261508) (lf 1004396186398179364) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730989123407855654) (lf 1071954575231483954) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1925349) (lf 3244349)) (node (node (lf 99516071190661) (lf 134155384815664) (lf 99516071190661) (lf 99516071190661)) (lf 140200551833775) (lf 13429788191944845590604) (lf 5829855753602429288464)) (node (node (lf 1368103) (lf 6567707499954620760076) (lf 1368103) (lf 1368103)) (lf 1053955576194228362) (lf 2039929) (lf 139650057355316))) (node (node (node (lf 7305658333200028598407) (lf 1004380791624548364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9002857874867945439268) (lf 1466419) (lf 1466419)) (lf 5973385241) (lf 3293449)) (node (node (lf 96217938911367) (lf 140752454975524) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524279136281) (lf 1098982770468175928) (lf 66524279136281) (lf 66524279136281)) (lf 15906709733) (lf 3440987)) (node (node (lf 10671546515) (lf 130856849883192) (lf 10671546515) (lf 10671546515)) (lf 4362575929) (lf 140203773485231) (lf 9297969740255699828752)) (node (node (lf 11141415048) (lf 1153035863212032012) (lf 11141415048) (lf 11141415048)) (lf 8707800064226900869260) (lf 141303956185305) (lf 1671244))) (node (node (node (lf 13490069641) (lf 1099000914021089292) (lf 13490069641) (lf 13490069641)) (node (lf 29140480991253) (lf 1153029267886997542) (lf 29140480991253) (lf 29140480991253)) (lf 1810635) (lf 3309861)) (node (node (lf 26939175837705) (lf 122606955462698) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104751533025017898) (lf 1153049061109858372) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 15638257863) (lf 3244397)) (node (node (lf 118757524684936) (lf 1062972120357503038) (lf 118757524684936) (lf 118757524684936)) (lf 1026937276696404100) (lf 2007157) (lf 139648178307096)) (node (node (lf 15906201741) (lf 9002749779680795328532) (lf 15906201741) (lf 15906201741)) (lf 5436465229) (lf 68727329366077) (lf 9371765731446508404766))))) (node (node (node (node (node (lf 90119) (lf 105564793733166) (lf 90119) (lf 90119)) (node (lf 103365502861452) (lf 9002776801278559600660) (lf 103365502861452) (lf 103365502861452)) (lf 5436416017) (lf 141304224719085)) (node (node (lf 2885787659) (lf 1004396184921784334) (lf 2885787659) (lf 2885787659)) (node (lf 64325524332597) (lf 801734195918815274) (lf 64325524332597) (lf 64325524332597)) (lf 2056403) (lf 3260711)) (node (node (lf 5435957257) (lf 950367284923760682) (lf 5435957257) (lf 5435957257)) (node (lf 8389107765) (lf 1153052362329145452) (lf 8389107765) (lf 8389107765)) (lf 15503777959) (lf 3285391)) (node (node (lf 10671579275) (lf 1071979320014913604) (lf 10671579275) (lf 10671579275)) (lf 13893181639) (lf 139104933028083) (lf 7379508360984463310872))) (node (node (node (lf 4630618117) (lf 112163071557696) (lf 4630618117) (lf 4630618117)) (node (lf 34637770743847) (lf 1153051256911921172) (lf 34637770743847) (lf 34637770743847)) (lf 102762089264516544363790356) (lf 1720444884832141374)) (node (node (lf 9887797105876965343236) (lf 116008409301012) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996881045) (lf 140750105313328) (lf 103915996881045) (lf 103915996881045)) (lf 138553297895628) (lf 3359031)) (node (node (lf 12013707411) (lf 14965735472) (lf 12013707411) (lf 12013707411)) (lf 4228243487) (lf 16040960235) (lf 3441021)) (node (node (lf 532497) (lf 666607515399782408) (lf 532497) (lf 532497)) (lf 128106595131529) (lf 8121147447) (lf 98967723868206))) (node (node (node (lf 1006706695) (lf 1004396184519131144) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 8560090981101837107236) (lf 131403384938639) (lf 131403384938639)) (lf 1728711) (lf 141304358969537)) (node (node (lf 87420906365067) (lf 122606552809508) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322663) (lf 1153024870645727282) (lf 135802505322663) (lf 135802505322663)) (lf 133056612319460) (lf 3293509)) (node (node (lf 954846693886673028) (lf 950367285460631602) (lf 954846693886673028) (lf 954846693886673028)) (lf 1144019871287591070) (lf 15906726093) (lf 98965710602256)) (node (node (lf 12282355879) (lf 9002749775282748817420) (lf 12282355879) (lf 12282355879)) (lf 59928551661581) (lf 13872496543863466164280) (lf 1490998))) (node (node (node (lf 9740205143287027277830) (lf 950352989259120652) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 100067639189650) (lf 1153035864822644772) (lf 100067639189650) (lf 100067639189650)) (lf 14564368585) (lf 3326221)) (node (node (lf 7600842271574581174410) (lf 1004406082137194534) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11511056563710617616408) (lf 140751447654456) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 15906676933) (lf 3440993)) (node (node (lf 1253401) (lf 1004407183125233724) (lf 1253401) (lf 1253401)) (lf 12953567420) (lf 1076488969238724782) (lf 9150539902853831098384)) (node (node (lf 1400875) (lf 9002749776382260445198) (lf 1400875) (lf 1400875)) (lf 61028197556239) (lf 1153058410180968664) (lf 2064508)))) (node (node (node (node (lf 1138821) (lf 7084369478396991160372) (lf 1138821) (lf 1138821)) (node (lf 129754989887628) (lf 8707664924895688933396) (lf 129754989887628) (lf 129754989887628)) (lf 114912791199944) (lf 139104664527037)) (node (node (lf 9597722763) (lf 1004407180038225934) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 1153024870108856362) (lf 64325524299813) (lf 64325524299813)) (lf 2056347) (lf 3244331)) (node (node (lf 114908697059469) (lf 1044951123436044330) (lf 114908697059469) (lf 114908697059469)) (lf 139101174472885) (lf 1621361843598311496) (lf 3252619)) (node (node (lf 10551816850382935736334) (lf 1044957723055947856) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1646665) (lf 139104933028053) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 9298276011418640646208) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810447) (lf 765702100364902436) (lf 61026049810447) (lf 61026049810447)) (lf 9003002018649834406084) (lf 141304358953199)) (node (node (lf 9731940491) (lf 1044957719029415956) (lf 9731940491) (lf 9731940491)) (node (lf 846776247694688404) (lf 140753326932016) (lf 846776247694688404) (lf 846776247694688404)) (lf 193520221225040) (lf 3522871)) (node (node (lf 1220629) (lf 116011630624816) (lf 1220629) (lf 1220629)) (lf 106115691372719) (lf 16846282987) (lf 3383707)) (node (node (lf 160535408844804) (lf 74770549178376) (lf 160535408844804) (lf 160535408844804)) (lf 7969930299079227113608) (lf 16712130791) (lf 139649654702126))) (node (node (node (lf 9597689991) (lf 1004407179635572744) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 1153019372147982372) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 2023647) (lf 141304291885248)) (node (node (lf 96216999387271) (lf 1004417077119418404) (lf 96216999387271) (lf 96216999387271)) (node (lf 1107986125593821334) (lf 1153049059901898802) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7047258181) (lf 3359055)) (node (node (lf 954862087250813060) (lf 1071979318806954034) (lf 954862087250813060) (lf 954862087250813060)) (lf 35738356260921) (lf 1135037413930598604) (lf 1179664)) (node (node (lf 15503515783) (lf 140746883989516) (lf 15503515783) (lf 15503515783)) (lf 130306155323589) (lf 13872496542763149099064) (lf 112163071557696))) (node (node (node (lf 10268778631) (lf 1004406080392364044) (lf 10268778631) (lf 10268778631)) (node (lf 133053122240658) (lf 1153055656032239652) (lf 133053122240658) (lf 133053122240658)) (lf 14564270233) (lf 3359007)) (node (node (lf 9346855575561) (lf 1044957720237375526) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228358195) (lf 1099009158747635768) (lf 4228358195) (lf 4228358195)) (lf 1892455) (lf 3178857)) (node (node (lf 3825410057) (lf 1062972120223285308) (lf 3825410057) (lf 3825410057)) (lf 11953940561512800755716) (lf 7852679219) (lf 98966247473176)) (node (node (lf 15771984011) (lf 1098956382189060110) (lf 15771984011) (lf 15771984011)) (lf 131405666967695) (lf 1040507) (lf 139654889193596)))) (node (node (node (node (lf 1204363) (lf 9150449850652492824628) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 1062930883168108564) (lf 26941189349391) (lf 26941189349391)) (lf 114912656949392) (lf 9445872513900345131196)) (node (node (lf 10403045515) (lf 1062965520066510862) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337380) (lf 855781789896425520) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 761933) (lf 3211569)) (node (node (lf 936828446616682632) (lf 1071972721200316458) (lf 936828446616682632) (lf 936828446616682632)) (lf 1564735) (lf 15638257865) (lf 3449251)) (node (node (lf 999903581552459918) (lf 1099005867393450088) (lf 999903581552459918) (lf 999903581552459918)) (lf 99135164195684672269221896) (lf 139104664330421) (lf 100066161770526))) (node (node (node (lf 10000375941) (lf 136353669906516) (lf 10000375941) (lf 10000375941)) (node (lf 105015105904807) (lf 90163711967268) (lf 105015105904807) (lf 105015105904807)) (lf 974937) (lf 140204310388927)) (node (node (lf 112709673787525) (lf 140751649538068) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796967) (lf 882803388063350834) (lf 31339772796967) (lf 31339772796967)) (lf 942183) (lf 3391803)) (node (node (lf 99516071190675) (lf 129757338239024) (lf 99516071190675) (lf 99516071190675)) (lf 140200686117039) (lf 15772246187) (lf 3506559)) (node (node (lf 1876133) (lf 1098953083654176776) (lf 1876133) (lf 1876133)) (lf 13893214411) (lf 17114783975) (lf 1474612))) (node (node (node (lf 13355835527) (lf 1062972116733624328) (lf 13355835527) (lf 13355835527)) (node (lf 167130062790702) (lf 1062939679261130788) (lf 167130062790702) (lf 167130062790702)) (lf 9076798002143725928598) (lf 3350935)) (node (node (lf 113811198713999) (lf 1098994318561935396) (lf 113811198713999) (lf 113811198713999)) (node (lf 66524279136309) (lf 855787287454646328) (lf 66524279136309) (lf 66524279136309)) (lf 7315693605) (lf 3359063)) (node (node (lf 10671562903) (lf 116011093688376) (lf 10671562903) (lf 10671562903)) (lf 4362592313) (lf 13503584176538450182190) (lf 95667175669776)) (node (node (lf 15637733541) (lf 1098955282677432332) (lf 15637733541) (lf 15637733541)) (lf 130305886822541) (lf 141303956283625) (lf 138551351017536))) (node (node (node (lf 10268778629) (lf 1044957718492545036) (lf 10268778629) (lf 10268778629)) (node (lf 31339638579221) (lf 1098969576328593446) (lf 31339638579221) (lf 31339638579221)) (lf 12765696388744587329562) (lf 3195173)) (node (node (lf 3288473615) (lf 122606955397162) (lf 3288473615) (lf 3288473615)) (node (lf 4094058539) (lf 1153055657642852412) (lf 4094058539) (lf 4094058539)) (lf 7449927719) (lf 3342697)) (node (node (lf 972861642219094152) (lf 1004410481794383934) (lf 972861642219094152) (lf 972861642219094152)) (lf 1026937276964864197) (lf 16577880243) (lf 1245208)) (node (node (lf 15906201765) (lf 738671706507608084) (lf 15906201765) (lf 15906201765)) (lf 8191291231262545068174) (lf 17114816755) (lf 7084369466302363254814)))) (node (node (node (node (lf 2483101701) (lf 9150449851752004452406) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 1153029266679037972) (lf 61026184060967) (lf 61026184060967)) (lf 1728659) (lf 9445872510601273245884)) (node (node (lf 13624500363) (lf 950352989795991572) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 104457765847088) (lf 134702859460787) (lf 134702859460787)) (lf 8389369933) (lf 3227955)) (node (node (lf 114358941221000) (lf 140748897542186) (lf 114358941221000) (lf 114358941221000)) (lf 8523358271) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 253969) (lf 140753864646772) (lf 253969) (lf 253969)) (lf 128107132035271) (lf 9150688575524852891828) (lf 116558836432926))) (node (node (node (lf 13221666949) (lf 1004384089891045384) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746027) (lf 6936777502612443775012) (lf 131404458746027) (lf 131404458746027)) (lf 1827033) (lf 9445881518900173848766)) (node (node (lf 1171471) (lf 122606552743972) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1098976173398360114) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990885) (lf 3350935)) (node (node (lf 117108257235077) (lf 17181597744) (lf 117108257235077) (lf 117108257235077)) (lf 140200551833759) (lf 1639378441399517284) (lf 7084234350616960499728)) (node (node (lf 1324087980348203014) (lf 666609714423037964) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1679437) (lf 66528440295481) (lf 105565330604086))) (node (node (node (lf 1122313) (lf 950340894631034892) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1153025969217847332) (lf 3691421747) (lf 3691421747)) (lf 729161) (lf 3326217)) (node (node (lf 113810124955783) (lf 950352991003951142) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953542169) (lf 140750239547448) (lf 35737953542169) (lf 35737953542169)) (lf 16443580645) (lf 3490139)) (node (node (lf 12282159251) (lf 134154579509304) (lf 12282159251) (lf 12282159251)) (lf 4362575921) (lf 140203773452463) (lf 105562780467216)) (node (node (lf 15570616484) (lf 1153049057351761932) (lf 15570616484) (lf 15570616484)) (lf 8707854109071898132620) (lf 1153058410315284712) (lf 1687630))) (node (node (node (lf 13490135177) (lf 140746884276236) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 1153035864956862502) (lf 64324987412517) (lf 64324987412517)) (lf 2056413) (lf 3326245)) (node (node (lf 44531361882121) (lf 950362886877184042) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751533025017882) (lf 1153051260133146692) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 15638257831) (lf 3309933)) (node (node (lf 118757524668552) (lf 1071979319612260414) (lf 118757524668552) (lf 118757524668552)) (lf 1026937276964839556) (lf 68727597867093) (lf 7084261376612771282968)) (node (node (lf 12684927117) (lf 1153011674492731412) (lf 12684927117) (lf 12684927117)) (lf 5436465225) (lf 14020088513050675216444) (lf 9371810767442782191646))))))
set_option maxRecDepth 524288 in
private def p17871 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c3e2f886388e1b075c1674709876e0fda383c031006a10c2381c15f003116362c4858c8df711ac5e846f789322f22375c4ad1635141e26d85068d8712b45c6437389aa0dca214c4190851109620c84248d731b0c35c46a58d861a9236dc6eb0db5196e387865a8d631c3c35846bb8e3e1aea33bc71f0ced1bb638f86fa8ae31c5c2b8443b8e2e10ea370c7170e291a8e38b86a28d431c9435046d98e5e1b6235ac72f0d691afe35f87088dbf1afc37b46c98d7e1b22335c6e10cd51976370865c8d671c1c359466d8e0e19b225cc71d09711b7638e87028cd31c7433445718e1a15c225cc6ed097111de36e84768db71b7c23b46d98db611da21dc6d908752f6627981c4966f137c59b4bd782ae06523c6c5a70f1916462558590978711c45e14b71895a2dc22bdc41d0af504b620f812c886b106c21a4431883610c21fbc4a907ed0fd625483f48c8312ac3204639895618e231ec4ab0c7906662568198832712b40c94195895a065231dc4ab0c7518fe255863e97470ccc5d14b938b662e4a587c4ad161d2f560aa8176833712b40cd4bd396fe00620cbc4ad032d16462db8590870f12a41c3845697a305e40be8139174d2dfe2568b7e969b108c49d46c5969a1b125e7c07b179b055c5894bcb818e033400c4bc988c21c8c2ff43f982822eba1b1c3f906c517d62fa85f3098d2f1e240848f0c391cb6397872d0c4d1a7e387869e978b17bc19285a90c4d2f0e2d885e48b2f11ac2cb4b6f895a0cfc5b740b7816e0062213c419084d2e6e2348b9a9783190c5cfc5ad0bc1165e2cb8b9e8867106c2518432977f106409784288d9f1cbc3674b9b88362e6a5dec44508aa17825ddc4a50c292e6e2c78b9a973f106c2518b9e9773055c256819302fa05e40638137174d1c8e2e482cb85961c8a0a1cba90b9104ee0a1813b00312ede1db8490976b04e400c42cb8e4a1c4a164c2c908aa0b2a5d9c5ed0b022ec618385fe974716e45d14baf82b62eb62358178974712ac3228ba2975701ec5894ba98a221c4a5d3c07300d600625d2c5830b912dd62d28b748d530bfc35486b78e4a1ada353c72f0d4d15762ae870a8e6b2df438846d78e5e1b5c21d470b8b6616dc263443388d610ca368c7350e161b425d1c5f10c752e862cb84a30c311e462d382d70f212e7e0a08432973b025400c4b9b894610ca5ccc48f0c311aae38b86aa972f16bc2d584c6972b12ac19c863b091e06525c9c41d0bee15ea5c8c41b086510be20d842e8dd31bac3744b8f824e099a5c6c1610712115a5c5c55d0abe131a5c4c5ed060a17fa5c3c25f15852e16238817897070b5415f4b81895a0cc40b1819496ff061c06381928d5f1b0c3574b7d8e5e1cb25bdc7250e451b5636a85ff0e2e1c9a14cc25f05312de62388b7896eb17ac5ba86270e461c943984b7982ae05e22c8c4f90c71163620d85910a5e131a2c3c5870b1a131a339c6eb0ce51c6637486eb0e312dde0ad85b905992dd62f585fe96e711a42f04b71830e0652283c02d035d1416283850508ad1596299856496df16e431d4b6d898a04ac1364b6b8cee1c7c34b82588d1b1a340f24b43968619da346c4ff0d191af604e84908cf31af433c4b6788e205ea346c05503a5166e274859a845f14941178681811207a2114c04b04521a040e184b1096a06b45b28b668d031a04341871d0e3e19d434681ad09662d9a5b4c127054a1da25b3c089045207a2236c46d0a3a178a1b9c3c706e52d961f186748d8f1b843634b638d0a19d25b0c12716bf00dc0a24b5d8a46150a5adc38900310a3e26c828f03592d6604280f301492d5e01f842d02992c5e01f8b1696ab15d413445e7848a074a2efc5df0886179a379c70f0de52c36281805516192d4e0e1800703d12d461b08256968b09545a280a48cc31c7c3304b4f81e609525a4c4f916911af638786bc8a6b14d42484b4d8e1e1bf25a5c3d706fd1a7638e869c8c3f18cc1a146178c2e11fc30f405b80b6115a5a4c6330ac92d1e1df80bc968b19845a1c71f0d2d2d0604c856a8e03160458846578cae1c0232ac65504ad1a1638e86808cab1a640e085018caa1a1202bc05707e614041c6452b86be095a294c5290a56124259fc6810e3a1a5259ec16505a12cee34a8258967315d42cd4b378c12175c2cd4b358d062cce38f868c96630104276837a8d1718cc328447d808213b41be43e38e3a1a2a1eec3e308fa0f72597c54301561bfc332c6e10cc92cb638786c496571c3c33c47698aea09b2337c72f0cdd1d9e27c851e81d3139c30a40e781ce004c074475b8eb61d9c2c287689653012427981c2964f078c0ee84e30a3d2c9604f8490964715d426f85989643026458fc52d03e11b0628185270ad90fe638a87170d810e9625483f887370e941cd8456963b14cc2b34931926224bc22b487190e221cc22b4b1b961e066c58cc18700312c5e21684e906fd14c631886508a5f14c42978490962b11bc0bd4b1388de05f2369c6e50a231c94369450f8a2212c428743f9870e0fe22b5c53303e115a62b584c10ad105fe238817c82eb05fc22281749623148c29f4b0f82ba06140cd4b0d848e074a40fc4df0a3d20462a28549098d1e4612f82be8f1b119416e85c88f131e24408881f05aa205a3c4c7910f1a0b4c3c4481185be0b644084095812202542484b0b824e09aa584c0370179) (q (ReplayFast.packedGroup 6 0xf961808208861706cc431827103f2232445f880507ca07b42ac835f03fa234445f81ed042207e446982570d321bcc26588c90eae142c2de88dd04ae1a5c35d84ab0c9617ec1854757895212ac27784f10ac623522acc4ad0ab222e411b88cb06560c940e387fa8ab312a4255855911021d5c46a84f90ac51d5e27b87568ab3084404984a9095a08f412088cb11aa0d4427b82570d3214040e180450092038c086884087cb22fc04984a9095a0f9464388d50ab222e410f84f70eae220407380eb01da011463647578952012c63780ed01ea03e442088cf075610522acc4391102076464388d5117e0894463884108a210fc0be816f0f010f9645f81fd11a607e446488d1167610e44408c8911aa148411284f10eae03b412c86950dba15641f288cf022607923abc8d111aa13c445f822511a614843ab84cb095203e446788c706b6095c34c86970de61bb42868541071e0efc2084c89895212ac6464b3b895212b459d888101ce04340f04b3b9172234445f80f718e120160d98863117e07f44698093095212ac4028c890872220464588d116762354646c5330a0615b259dc4a9095612b4290822509e21fcc405855701821b7459d4c8b8872220445f84ab190e235411287ae991322fc45c81df190e2354290821f0e09321e25484ab0a6613e42b648058366218c0fe8c87095612b44024c87842222fc46988630126321c64488d48e0b12a42568704990f08fc1208c86991312a42568521191222e4382c4f70aae1c1436e85010d2a070c12c8045009603b40718880991308dc11c8c87919606344404c85809e038a641c089042e31ce639825498f7040463d4c81804a06aa21cc4a9095a026402a80ea857b11c42f242bb857a10e415d4c7f803e06ba63ec4f118f131ee0438c7498f3134461f8025035d31de1d18b3098eb149410c825918e72ccc0f44c71809613cc637c21d18db0964617cb3f03851b2625884b50a81197e364865e95cf021c10981e8906b0cd46174833805e043462943fd87fa20c41ff883487fb0ff4201883294cf149c2a74a239446299c1448ae698d711a4251858f085d31a61d384e1006a0df222fc45f07fe12ba04bc125012e0062633c45f093212ba623c055188d31960b183310331318e0f88093041d318601a84e1074e0dea62dcc5b0f45185e27384e90c2d317e159812704dd31760078017028d28061408a0081d3128c2ca80e9085d1c6638c85cc98b706743bc4c598f92097c3dc4a11802e0532505c64506d127d65058a11149a0a344fa4a1185160a245084a0b957e282c1498a3c959f2b0456a85c1159d315e61580d50acd315601b814c81bf0ce45e540db81be036c00c4c53811e02f2628c03d0869313e01e80410861313625e8566988f074c2db85030c8120462178c471721186e408861a989709a42bc85770c7531265c8842f024e311e01f8144988b130428f4c43806e00ec2184bcb8f222f2c58cc7910332065c0b08b18819f1c2c31f40c98192033c00c4c4180ea01b400c463d8bda17fa2aec63b0aba18f261fc50d0dbe19fa61ec44508a60ec21fbc38b01a20fda61dc19d0f2930e60cf873a984713142cf4b1b82a62f143578c228f2306140ae81948d5b061458d46a983020c1c2f686a88ce70c8c0a9879103021ab4339818e986f12942a6861a8deb197437a4c35830a1242619c3ef082530c601780bc97bf05845ef4c2f81a6065a354c25f06461aa43c84c2d8b4e16943e64c2b866a034c0cc4b21841e2c841034c29867218ea365c33503310e5e36583968f23054c3c84ac384be0c8c1838ac28f230c8c3c843a989320ea236dc6db0e511c8e2fc864087531604391437f807e0dfa1cfc3a9073e115a27dc4fd09f6115a613c4630f2519e60d686790615053e0a784ae984b12b4255834a828712540a1475d8b061d7239cc5c90e331c64257471b81ee096a357c6af0e711a96352871a98470c943c84299860e0a623c6c78d0e6a2f12391c72317652cce5998696984301fc0ad8b128e5b195c2a0414f8e5a1b8a0a4c14f0022052260fc57f0b91307627f81d28c4f17bc1948626976316145d84c1b838e077a28bc5170a36131a5cfc647173d2ec62f68bb0983314742f24c178d9219fa60acb91085e185409f8c1389ce0dea608c18701b6064a395c38d08ad17165d485c4887716a421d87328d730bfc35c872a981f0eec1f04c0d85ae1722605cb7f0df53026274837c980f01e40f24427892a1164201836d084d3016068801898070df427383de81b3036406e801897db2fb430e4c0180f205d25ffc5ad0c712ff603c817c97b716a45ed4bfb8a32131a5fcc4ed06fd2c8e1578b2305652fde22a817c97eb055c0be4bf380a2077a5f8c33f0329050e0a1842897df058c2dc833f05992fb624583e097d716e419f864097d3013c0404be781022f9600a8144977f15f45df462586761c5a239c4730c492f8e00b814497a3130c2cc415f82be2f425f0c5ef0e07169431346d38a5e0fc41de416582ca1c0a212c6d308492cf630284908dcb12542c18b3c884f109c28886e5095d2f7e0ae801897bb16945edc5eb0c4d2f46131812c8b4713a41bd459d8b4612fc2ce4bc9835e2e365a1825a967b12bc369842896370574096472f8a06074a392cb2b035d1c7e2dc863a8e3b13841bd4717838e0b4238ac1cb1679) (ReplayFast.packedGroup 6 0x12b40738439021a210a1d3c1fd04e215c425484ad074e084410f822507920f5c07380ed04b50f5e00f81ab0cfe195c254889909ae148412d854101da0f5c1df841287930f2421c835f11cd0f5e25484ad01da04240738892874f09c42b8837f820a0962152c4a90c461042045c27101820ba42958571036608243ac82a50cea19f434283e30dba1b1c32e837f074e00b404583d70eb212a425683eb04b203b407a81091126023c071804500aa1564476449b8a4a07a21f5c62307d50f5e02f84a9089a10fc1c783af07aa104c076810f04aa018c02383c986be2232045c3a7005a136c29d857101160f5c1b7875904b203b41f5840707910fae25483d508210f2625484ad07910f5e3ac84a9095a0efc12c80ed082210141e4c90d10a2149411781e91126020c642408d821a3212045c3a7071e0dc41b7841909361d641eb8525045e07a4046808b04b210141e486cd0d9e1b642f7855b0aae13d41f543d79202095c1ad88fc874f0e9c292890886ff0a94138803b07ae139c1bd838f0ff20dfa152c27103560a940d6437f8eb2139c01d83d706f60dfc292867507c607a404180bd0c4703b412c437f9222188c1bf47f989a213c461f81ac8eb312a425682110432087c112867991c2221c327c055011e03aa311c3a1121a042412c43a7895212b4484896b043208bc0f482f11122020c00389770ab223ac02a824301d50dfe42383a712210a9626c84d109b6132400d801f00520dfc311896b115a262c15282f71291188e1eb837b0c462c5c4cb8c6110b5188e41f83a7115d15c634c869516560f8c28381ab035a000c00f8029099212cc26884d909ae0c2c0fe837f043207a21bfc909114224741eb842d06fd0c2e18589928a570ba406081b304e221bc10383e50a561a64595824d835609340d643e58422087c112886508722172126c4d910fa134443b84db10ea007c014883b049a2182119c04b04661562179c4ab095a0d1a174c2f3018206cc13884a9095a21ac495892d05d2082447b864f0cea1a141f1855307ca24e41178889011e03ac02a804511c608ac2ac45538aa624e4122824911c608a444445538422149411781e91112001c12184b98ab2238a174c2f3125a21ac06081b304e207f449b84d7035a19d434282e9042208f411b823f1112238c49c804b0ab10ba649584b9012624b4138893709ae06b433d86b31256113c2288c63184a12f426282b5124e0b9c17485bd02d605bc4528679109217ec2fe893d0b320a9409d8051059d12e61ae892688ef32240ef43e790ca217402581be85e71d64060827110d624ac0fe893709ae06b433a867b0d0a1acc40582f311c60bd415c892685eb08440e081bf09ee012c49c824111110bce495827103fa24dc26b81ad0cea1a1433d86b3101619fc32b84a9095612b411d8239127222240e382f305ea200419287f885eb12a4255832b0646208a179c3e7031a20e44958317095612b417987fd06320d9c3ff42f385ea0bbc17985210c46154c25c85410a7e127c2fe857108ed202e04981f10ad6130426289391016238c4318015039609bc177892490c70c5c138844f08a2074c15a82cd124e098c1a782e7003200bc01b884902da2292405c4a9095a13dc11881c3008a012c07588888eb324ac17888f68c9f11342278451087e141c0d5828f126200a449e83d7162e2292185c857116626744c2824d885a31a2060c1b310c60c2c060824d11aa093c104830d0c9d093e27c84a90956149c2b1424d8eb2084445e84a90a4a09341a6830d1192082445f82f11196093c440808918e603b4405424f869a149410884a9095a023c12188b909ee233c6398255000e30ba126c759049a22fc2a88211117a12a4256824f0496023c02a80e301da04344208c7504b2000c00386990cb6231c468c16f00c109363ac88bd117e093412188d1110109363ac88bf0aa2084425484ab095a22e412684f7011e0d1415a81c10d0a1a5412c88cf81da038c027810510811d6625584ad119e22fc32788c90eb20d443f9464f89560c4c32788dc919f0d341868759917a12a425688bf04120f9446a852504321d640738881011231cc405c0f9119e0f5420947598432149425484ad01da02bc6398255000e022434c88810a0203ac02a88b90ab313dc0e143e5895212ac2b440c183660c2c43183e50ab2030445e84a9095603b445f8759061a08240ef81e50d82043446a8881011231d23acc8bd095612b43ac87f3868e232a3acc21506b220222acc3e503660c2c45e84ab095a22fc60d8559068a232c1ac87d88ab30c3459d40c1917a12a425680e71102030410b88be818312a425584ad0fe6202c060875887cb06cc18583e50ab222f425584ad118e0d1c45f88cb06c2085419587f08ab322f425484ab095a0d3418681df03ca22fc10486c100a22354292821904ae1a541f1822f03d2220404180ea87cb06cc18588bd10c60f944698559040a2cee0ef88bf06ce090c122888111aa234604480f718e920162a384c68ab306cc43188d30616156445e4781868a232a2acc8bf040a2324463835b03be07940e4855901da0434440808918ea235417882451195156625684a90e9603dc440808f01c50f9625584ad0a760f94464830d117e156460d83448eaf0d8446345599196156435dc355118d15662278451095a0cac19287170fed))) (q (q (ReplayFast.packedGroup 6 0x294073c08707c61a1425484ad01da03c444480e7042207a425a85251272091c4718927057207020fec93703f623da07cc2710116320433b869703520c3405180930182082c08086770d2e03e44cc8259095612b41088347191225f410d88f081f312ac25682590422088c1a3897c818312ac25681fb0202030448c82590422088c1a389048183096425484ab095a08441a386c1120a086c470409384e2022c64086770d2e024c06082150119030605181a903ce082c0438c810cee1a5c0808c75095212ac4bf82590422084c36088e88127022c1388c810cee1a5c18684ab095a0d1c108808d82020962045c271095612b4060808b061a03e4049820503f2093433a868507c6089c08481fd10ae24544be808d068e2264114822f11e209144cc410991ee042449641fd840a093433b86970cfe195c33a83e303f207f4116852303d2022404184d704b2150407683bf017a003401782e9107908b6423808d04b203dc443422784e2093433b8697045a0bc4113424d8a0e06ac0d6802909a213641854227909224dc47b808d09ae148c44481ad16ca089a116c1fd109223dc046822d1111024e435824d0cea19dc342869705f221a41a4887305e20f940498878869312ac2568347068a084411e8237056a0f9a17cc86b089a113c2558451095a10fc17c8871068e084412b81a704b10be610a82f186b2095a174c4a9095a020c00180e3035603b45b54227845a1a0207cc0f910d603e413880c1003e06ac33a83e30d0a022c18684a9095a08140fc893711ee042449682e9045a084411388890c9e238a174c52309ae09c400f81ab0cfe195c33e865d0cea0f8c25481e9000e15041df82f9124a0a74452892702da0194030838f01da10142088932821312ac2568553068d03e613880c1003e06ac33b86970cea1a14045830d01f204241bf81fd895212ac2568211068e07f410a8221043619e20fec211095212b448282170426223c32788e88213113422784ab08a212b421f8869020a09641088215068e21c207cc1f901f221e41f2837e81f3024c1a4887704b2321c07a824110b9024e25584ad042232241a38865043621ca045c0c1036609c425484ab05d2022c07c801f035619d433b86850d2e0424049820f10f2093c43b8349042215a2049c1b301820ba404580f904e2007c0d586750d0a19dc34b8109095212b4049837f042207f407680f501ce15ac44d41fd85d2022c07c82710182007c0d586750d0a19dc34b81b302120dfc1eb81fc851f01240e24251872a14320fec2e9011603e413880c1003e06ac33b869712e20d7c12d41098412081c0fe828f04a20bc4127810904b203d444a8b291105042612c80ed021212b4254808f01c6011429384ab0ac613bc0e188ed07aa30ca178c4ab095a25c44798049037e0ad4178855b12fd094625484ad04a2023c02a80e301d603b4123824304aa25c41a8897e84a312ac256825112e2226c07a825505ee0bc41a6894f12fe0b041a2428f895212ac4808919049e244459488e10d8209141238905110e0d4407a825483fb017c25484ad04220a3c04780eb00aa0e9c10981fd12310e9e47981fd849e078207cc08b05d203040d98271095212b40fe8209040e03e4108828f011e0234075884700aa084c421428f842212a4255828f0d820e9c443821311050e9e10b821d11c10a3e48c8217113503e607c891912e22164046889b045223cc25584ad03b2265426881ad0cee1a5c17b82f1129e25fc160855a811b12a4256808c81f312a4256824f01f22444429828f011a2252147c24f0452094447740f9895212ac26881ad0cee1a5c07c8847109a0a3c41e822910860bc43608245109d0a3e25484ad04ae09641a880ed109e092407340f9895212b414780f9011b023c04640f989a206b433b869701f2095a147c4a907aa044c20940f989a206b433b869701f1094629384a90956140c2b140f981f209620fec08b05d20304138825103fa21e441d824f10ee13440d686750d0a0a3c1a4c34910ca08ec6444349895212b427981c3008a012c42e8099048203aa147c4a9095612b410886c110ca087442e80990691094604582e9018206cc138820f01260a3c33b869704a208441d383d710b20f2444d871b09eb0d6c4ae43d7812608442b543c9895212b41a443a7842212a42568971109a3224473821d111a0d2602780ea851f06b414784d712dd094612b8271095212ac256834d06b209441af896f12e2259c26b8533191215b41a481ad11ce13bc15a86750d0a0702128c35906be25c411f896681170ba40608271095212b42958571011607f404983a707ae188c12b825101ce038c11e804f109e0d44426425184e20304174852b0ae2022c0fe83a707ae095c1e4825106b213d42a8c8e7046e259a27ac55106be03dc12a425189ea09445b1828e8aa3220c11b825706a2223a128c551095612b40de84f70382094415a855b868a0d3412b43c981820ba429582710ae2022c0fe83a707ae0f2412b835f09e90a3e28381ab035a0a3c01484d10617135c18544f592de223426b823316c606b207cc35f111a03e44b643c981820ba429582710ae2022c0fe83a707ae095c12c82e9011603dc1e443eb86a20d544ac43d7812609c4108821f044a0f241eb883d113200bc26b852104b606b4076867f0cae2d1c2a043d78952) (ReplayFast.packedGroup 6 0x15fc40944399032160c41544378956106c25185f10129104e05780b500310fae235813917a902360d0808c87d32b8c57683c713b10dfe21e844b02ed04b60aa812c86bf112420e826d059d0d661ac835d06c22a9a1accaa306be2b6a1a9c35306ba0d5c1b08aa486a70d4c54f835f15ad0d4e1ac835315390c7618e837e87cf116c5d243e58e621adc17f406982823002033c067000201a21ebc5c7086e173a1eac15b17f90f2619e85b902b61c5a1d5c2b3055e15d413743a78be20d0431d40e98be218ec2ae844301d10e7618f83190f990e360b1833b03310dfe18c831f0ff90dee0d081a70e790dce23086e485f7119417d415d82ba064a1a8c461184d089e24a8226844b13a4112434f82c62fc21a4c02706e50d1e2bb84c50986159c2bc8640865f17bc18f870286170ffc1c183e885fb124404d86d280a7014c1ce838c85f7169c16e85ca85f3055c0be8b7f174d0bce2c282f285eb116424e857f05e71b5421442f1861a0daa15ec5ad0c8e0af2174c647054b0cdc1b4424f88e22e7a0b8c17108ad09364fa8a1904ea27f2104c6070411092661e8b12848b0c441b5423598c60822119c5b902b6115a118c16305a108be1998b76845b06cc0f2422983660ac2113c459095d0896216837c84470bf423a82fa840b14545fd41fd8076139c5a541fb833e1cfa0c6c19d1871057e33e865d00c10426228843f02f103e6197836681e306743b940e786461ffa071c52303d1024e3d0808b833a1dda042c19d0f49020e09b815e8047320433b8697014900160498023000a022c05182710366083c10380e701c6020c64086770d2e0214444834d014b040412d4085810a020c640867d0cca009407880a4810722fc46a8881044a020a071c18d01320f240ee4083917e0d345a786970cc203cc04187448127022c0028093014606cc1034093804608441a6808b04e207ac04981b301c608f411b823f01f222fc44488e3021224e207cc23f046e08f4108834d01f2040412a8699165614046408881046622e2071c92d095212b44658c810cee1a5c5a78255111e03b407e80e3009e213a07cc8d5113632045a18b4e81df2cfc5a74093862e00141b38022810702140798b590152006c00e8027077e2104466807d1825008e002809301de03e404981b3000a022c0518271040e020c11b823f047a008c0fd81fd06b6232444681090aa107f645f820516c632020fdc8c711162394084cc8116c608ca041c083012503e600282f30126020c077c3eb12560d3c49340e7849e11da060c1c90031024e228843f012606740cf877317fa1d2a049c4ad0f3102360d3874281070014496896706b6256a011c97109ea24e2002c1b3000a020c186808b095612b445f802311960d1c124823d11aa31ec45e4023810622fc1ac830d0106001445f80230116028c04688bd041631ec46a824f048e077a046c21103f607ac11c824111a622e446a852109ee095c38286990a020c940e040238d76008c10a8223043622f446a8c891171008e25584ad0fe20cac40440058116020c0d98881010a0c3413884ab095a22fc0498101011a00040028023113a1d5c155829d04aa236446186990d2a15bc34f866904c2031415a83230f01024e041830d0116220445f8085020202343ab8b44811b12ac256821104421fca041c08304e2022c64086770d2e06a418680a30416023404980c0811b09c4640867d0cca19d41f18685004a23dc08480e7010e0292041c08304e2022c64086750cd21a140d4830d011a03e40fe8939040a24b410f88e301de22240c6c239087103be042804701de0634062421f80921562102c4ab095a0d1c1a28237056a0bd447141fd895612b40fe892d047e0d1a0fec0f900be07f4120823b1112238c042804701de031419182f483fb321c64481e081f312a425584ad04220d1c496832101f224e4299856d191213bc14788e281f3084411a8231111210e4471408d810609c40458c810cee1a5c18684ab095a03f45b58211068e084412d831b011a25fc2b58c87191202644bd88e918e2223a046c211044a087c447843911d1020e138808b190219dc34b81a9061a028c07c853b03fa082c11382050106021404684ab095a08441a383c90ad6223c111889a844f19dc34b8227020208a45b5884f0422088c2b58858845312ac256834704220962113c4ab095a02640f5883d02020d1c116884e840b022c05181a901f214ec186802504e2320433e8665041607f433b8697095612b410281eb068e02ac1df83c5078e0404113822d12f225dc1d18228845b088412c42298952103a113c0990952224c44883a3081d08161388c810cfa199401280ab04e2320433b869708f210fc1df83c5078e08144c08c61006a263c113838f06f20dec25e84e903e22e44108813b04b2013c0798892844f31f463c899109e615ac11d88ec840b0f1c1df8205071e0eac1d1898318fa31e44c384f30ad608ec4754205895212ac25682a5082208440768111068e15ac12d831b111e08944bf41fd811600941388c810cfa199407c81fd0cea1a14254844d089e114421f884911ee081405583bf078a0f1c49989310746104407680a4840b020c003808511120f241088241047212e449c41fd8a7606a405181e7041503e604580f903fa021c0f38271190219f4332867507c61a14012830d0212)) (q (ReplayFast.packedGroup 6 0x14a430a432d84f20cb2147c46b085d0486090828e8a7b1b1429e48298956194240bc7470b021d4a406c07902fd1b8e06c86ea8d9f1c6c00c437189b60dc460b850688e701046284347868e09b21c6c0d30719115e5ef8456880316e416843ed80f204521c1c38308020fb222fc9290bfa24ea185c45f0aaa1b8c3678b7d08e60c2a0c2c47103091b2e0ab86ca8c530ca42aa85ef0c51200e252854d17d91fee1508b8e8017002c00382b704c212dc0e247f981f623423fac49d0afe2dd23f9c07f16251dfe0aa8137170908f606c823d0f211d8e12f82d504d22aca187c30f0ebb19241b5475b84ea2b42373c157032508ce25582328b0b1d6c373874c887310e441788290b0a205a39fc585106d1c660aa87f8896b12ac31584b48dcf15fc3ae46dd81aa319236cc6d904f20a2c51f46d994a209fc55946b988e23062166c5b105991ade2d085e28d130c341b3467386620d9a338c84d033119be2f7832507cb097c1f28bc48c2f123c1a7456f9092208a1d4c5a70751156e2f686b90bfd139e05980bb003112be0b18194881716b431f43eb89c20df2046c08d0342067c3a5408d811a1e621bdc02d0052287a196c56f04c10a3e15b828e86471a243498b5285ff0ce4505420982b203340c941fb83f60a2413e8ac083f7286c13a8a1282670484099418986f607ec3bf4153802a005c07240c1824a0622021c04300f611bc1ea8b1302ea05540a980b5015e053418682f103661cfc1b381dd066e030411b864b04120ac20a9c07b0dba010c0ba8b1302b2055435f8bcd08de0f5408a811f0c2e30f428d8323065a0bfc0ee824304720da40a9820a865b01ec237832c864701ec08a8b1302b205545e6817508de0f54188836706460cb639f840b001e0532191c24303ba0bfe0d9876285e70c1c179415389ce192a021c07b07d6010c3f98412817f118438c409b813207c2021c04300f6047c1fd8115017e0fac20d86dd162605d45e6845102b2056c0a0813f012e0064064809b013212bc180855b02a61f1c33987b682a71f1c17f880d0646054a17fc32d0fd6054e2f6818102a619c435b8c5905fd156e3d187fb0fea200c16b85a70b021b62257c853017e0d9c1b5820d0c5a156c24881d30926078c28487e50f8e169c23084af0dc61b9c33786e10b9a0b5c0a987f490a7192c1a58368808701ec08a83eb0622128c02180c916262f341b3836b02b619141a5465f83ca077c028c05103a50a3e342869d051e12dc13044cf899e0e4c033865f06dd212642481948e531ca4374822690a3055c32385ad1729213e2218848909b11c4424c17d02f2013c423c031012d210e20f841b029911363098b3c831f11ac09f844c82a706040a98323031d094626584f304a10a0e00780e484f709ec5268ac505062afa13dc27b14ba09d456c427b84e609ec52c484188e2178241fc9f705022962282c5050e550b961a682e50f1120f625185f10c2920ee5148af1051229ba41cc125028920ae20d841d0b410586069819b02322c3c0b08412904b16e4320482382ae066240cc26704d2005426181d2830b2ee40c282f8875311841d4415d830a057204fc537013d1e2e2518c148183049c060414388b6050a3c2c5af0bc90bce24c845905e509ae20f841d04d5119623084648d8f1b1c3c282d70f15204e24c8bb281430eec050480b90162092407c3e107ba0edc20a480b880e1d7a404c54d0c3910962c1842488cb12542324801883e107413744a989522eda3ffc1a10fa51ff606481148b8b171421447f9889605645ce47f382b22eaa3f8c07d0db91e0e5c8843508ce2cc2078c1a101e11e0600f84d703611d8e01e814c8eb3104c08a4225807e089235fc44317ed10de35f8688822f10dc08b4703894a02e42a687028817045408f840b01d5010e237813f00851b962c586e48dbb103436e4757825e300239fc1b30e391cf601b81468e131024384468d893a1a3239cc30106cd1c8e02780188e43116c60f471f98060f6a38ec07902fa07940ee815918391c6e03b8717827a05d2383c06b0826046a382c57f17111c0e1db840907bd0dd626881b080870dd43838c43189e010a372cb8b0d81071e0e385b9067a0b4236ec0b9023d1b6624c84610e710f5e2c183d68b3710c42cd8b9085cb0b6c17082e50f051b565d381748da7056c03f8b148d9b0db457146c785c60b7440746c18b720cf432046bb838e077234fc5b90c711a3609882f28b93169c16d85c88d03137428f406d80da00621c5c6530c7503462ca8b9080db05940e5806d01a20e2c02e4679823e0fbc08a4669838e07c22adc4bb0ab5193e27d851e8c471a340ee42c985a20b242da826c8c2f0e8c1d081e50c0f01045fc43778c2e0dda2e7cc5f0561172e093826c813f027c0f845c780da072c0ee457183ca077427f881e8adb06cc107456986d60d9c199864a8ac70e8438e44b5892214bc25a455b8982153a293c4450886149c167455986661c7a2a9c43f0921154625f84c50a9d14ae199836682d3286c0b489b887130e241d940cb81963012293c1cb003113be27781e4897312e439044f58652053a277cbf3010110962d38c0c8807100c1b68425095d13a619b836689cf299c391854e89732df45ee44b58ac20ef223cc5ef0806053a23bc4bd184511d6201876288cb160c214444d8e0e05da21cc4390b02) (ReplayFast.packedGroup 6 0x8c44f816d087a112c0bd8447120e0ec42678393078e1e1c489828d0016246a00ec845001222ec00f8023113e00ec43381d70039008e20d841f089610f401e82a70045007646f8049003a23d407e816d00c21964022806311f209dc0904063883a107c1364045803e002445d82710536048447c403b801222ec0ff801f803e00d600481b3117500a6225843d02f9007e20e841f04da007c47d88f911fe002445d8449089609cc167802903aa211200fc41d083e09b447c88ff001222ec00f884503aa237c47d82b704e61ec200fc41d083e09b447c88ff003e00a602f80091176112c21e88fb0052227c0bd816d0edd00a620d841f089610f401e802382fa052a00fc27311f5002647d802911ea0d84004802310cd002647a8361006a21140b78105108a007c47a80290352079400489130f0219f401d865d008a0182004c00911be13fc00f8029083607f426e890709b606c433d867d0d66197417680670b7a0e3c28f403b835206ac33d86770d661a5c1738255056a0844434403591ea0d84014800911be22bc44280f703b2243c2688b8d035900b6364850a80531074138828904ea227c2e588f8803700dc421400b8c1e1392004c1bd001209c41af82608013106c014867d0cba002426d84d709b2134448389131236243c0fe8c6910ce2114012804901f6018c030838f02da089444f400980120adc47c841d056a09ba004c00910ce00a433a8685037a06a40ee88f5003606fc025800a80370874005c8af110900260148035120e00b433e86650cf61acc33686750d3a1a1400d81a90076002400588f901fe0ad420d835d00ca0b9c44f81670062229207fc1a9003600a433a86850d3a19f43328035120e00b401d867b0cda0024005880111f101961ae888a80170adc0de8449089609741678065113e00c4005841b083e02ac3e2814700fe0db43e040658602107c09783ab0f61002647f80091236019447c80ff113e05ac09940ff80620aac421400991fe06f4224844b01fe227c09a82cf11f20adc1968009038a06fc27b8211122e24841b2861e826b107420f829d04d903fe0b584230269019620e841f053e09b201dc029006a241c016867d0cba03fc42240358cfa197401d8867006a19fc36f841b00ca057c4228c690746243c60484f31236086e2e0850a82bf009407fc0490ff100d601a803f108a227c02480fb02bd019601d8867004a242c0328035007e211444f804901fe057a032c90b10ce19fc36f867d0cba121420d847b00ca243c279850d071e1c7c1bc4065883631a41f58845071e0124456403b8cfe1b7c33e865d083600ec10d890f18d20fac422838f003e01240b780648437106c01d84f30a1a142c1c785c11812246a014c1ad083600a200dc1bd0836112422582d104c2086c3418677003600a626d84d7120e244c0fe8c8110cd006e10d86870d661a0c33b8449089606f4168826112060ae420d841f0362006c014889f06ae0b9c0b381468437112422581bd05a2098448182b90836086c34e867506ea2f640e2890f096206c4016801f120e31a442243758836000402481b106ea211426d890f18d2241a130c27104ea09ac47c421b92060ae4130821b0381098648182b9096e22e447c8261001222ca45cc449089606f4168880084df107c13748b3837e086e10d88f4915f00bc20f8723811e1c8a425c8a902da212a2a9c43d0aa5057e00f828902da057c0d8475b85161d6a418c6ef0de21a143308bd9000202aa272c4e510551fae203883087870f0c4ed8afb078a2bfa1e1c7eb16060f0c4f047eb87820f1c4ee473f8e7e1faa10fc5250456087c59a81e8915b03fc03148a5824e051a41fc1a5034e1cea3c5c08f021e0fbc02a883e899f00842674371805a0dc2200c15b08010ea616b83a88e3b135c5ae4403892e100a1afc41f06bd17161ea871c88b7116c2e246d188d61e2a1afc44b06bd109622d842487070a9c01e814480b71b441c14059984a074c02c805a906f12ec26185af0a2a20dc2d048a1836a079244ec4710ca5226e10b808901c51da614f812b0ed122665b6852e912b1ddc0d1874e91271dbc0d18746912326dc4d482771369223e4df89c104f226f2446c24116810b260b182c8911705ac17340f181e21e640d2876a911311c45fa4887829a00640ac86fa910706cc591488180f62c522b4c30d0ad113d62d284f490fb055c61544f588c217bc27a487986722f5a43bc70505961c8243ac163038d20fe12380e488071164201424d849a27d413c827f107d1b661a081f084f709ec14386d890e72ef45c24871891e185221dc15108762f122b6c25f06322ad213ec30d0ad909364fa824d04ee09f452c442f894610ba1cac5b10b721942083c107072a019a437c52315cd1ca624c872917610a0e0a6800d050505060a08bac90d70cd43d6486983ba30740f2486582ae2032431c4a50951206653c881915811abe19285a90d5e2f12430c14914351abe357815104be2e0a0a1c5830b4e0b5c0a14563807e158a411c34101a6208a42ec15700fe05fa42dc157032a064c06983428c4b058c2d886248a0b016c2824859883e30d2362c15902f9113e251841b18d6163c5cd85df16e6138401f844f0b5e16ac41c84c70bea1b1242bc33106d1214e0188be6909b023c58448498b6609a241bc4690bc920be18c8b868d8b)))) (q (q (ReplayFast.packedGroup 6 0x5c60b9884302e10cb600a800d02990c2606c8b18860b00dc01c824c85fb0adc06042ef972e1782176c09d03250ba6086819285cf128c21a41fb83f628145458281150d07ee0fd8a0704ee2a220fdc28d04f2280a090c1fb024227fa15bc00f14210aae13c88c0855300c40a2429b80c60a6a153c83b054e0a2c14689fe854f286c1498a5a80cf0a9c0338a0c854f09d413b89f8854b2aec13f8aea85371da4248429989762f42141c333080109ce252880884df16b4028863a84c3055c3388bd6843b1284607415382a60a0a10dc86b17ad039626a853d01c90826169856c837b09d413c8a6e831306240d181bc840b052445282b083fb0bf40cd41c5838a07f454c8275147107f61458279146907165508a3704fe2a52068c4a301a106f60c481a50e950266120804f07de044404c40e589aa009c1b74099813203920d8c4a507bd06b610b889b166609620cec45906a105ae4088148819f17dc2fc8b8b019d057e22e868c826700345f2412194b609dc52740ff84d22b1a07bc1cd05a103ce0078be280cb055c1048bd280a3019409987b701e6014407b87c707521f9207bc2bd0bee17e4102405180a21dda079c0510eee019419980f308d611bc22083690c5604cc3db848b0fc21f6c39483fb07fe0fd43ef40f38bee0ccc07f406580a204cc032848f0f661dcc07987d5024218b40af87bf0d5203da0afc0650242057c316805116ee1dca0afc0650bee123c134834f028f1ffc3cc412180ca1ecc09980f30faa160418380510ee617c418a85f708fe04842e5814702bd04862f8806502660c5402887730f660c1c07981210f661f542c0846b02bf167457b412180ca01443b987b30be204cc090825f0f7e2ddc19f83d5011904863d98307062a2b1a079c06500a21dcc090815f0bee03cc134415f8242019402887730f6604cc18385f1062a03cc0b587be8243019402887730f6604cc2f88315091e18b40af85f7024209a20afcb770f7e2b0c07bcbd70f310146028813300ca03dc18385f1062a059c2fb848f01e20d3c3b187be81ef03dc0af833302db191c1b440f780a203dc2fb826902da0ce43e382d504be1eb41908ab482f706743cb416d833a1e8207bc2e902bd01460af80650f66191c1528c3b02ce12ac0af80650f66191c2d6817b0672102c07b81490bee17e42f8848f069e1e9c13487b106422874565820502da0adc2ef89bb14f620dc028417b82be01943d98647033a1e5419c8adf033a1e540bd87a70642185c3d8417b833a1e5403287b302ce123c41a8892826304c43e8415f82ce04cc032848f02be1f543d983a90f7e0d3c078415f835a30ec30b81ad033a1e540d687b90f620b742d381670266057c2f4833902f615f439c86f6835b04cc0d6819d03620ea43e341b1891e0d3c3d041ad82ce123c0d682d50f920d3c62d41ad835a123c1a7816718b506b6099830702be12642fb85f1091e17a423f87c9033a1e8c19c81ad0afa0654222859b025e0a6435187270bfd06b60b3817b891e11fc0ca8791088a20420afc167026617dc2f881490b3a057c134817b035a1f2462c873f05aa2afa0d6c58105c604d455f81ab84be1f120bdc5f704d217c42ce81330bd21ee43da87b10b4e0b742bf86f715e22afc31682ef15b9057e247815f033a0d3c3ca415f8266118c24785e9060e1a340ce834f0f3d04d617181310b062862099c5f10fcd03de247847f08d22dcc2f284f90b19019e1448a4080cb17c403287bb00ca019c3d3813502be123c1a08bd680cf17c41a6831500ca0c1418d80f70422057c2fc848f00ce055c099862d15ea064c04d8a8f04322a9a0afc065034a1dba09ac06500cf06843ca4065826a019418485f1069a0c5403382e103562b5a033c5f1069a0c54032815f02f617dc247834f04d2019c3e441ab8c5a2b6a0bdc15f00ca0c242f8834d062a05ec31681a10f460b8456d417b82be04d403285f1069a0c5418481a10f460b8456b415f80ca0c242f8834d062a17dc0af80f102f60484134882f03421e5a0bdc34d01e2019418485f1062a17dc31680f304d20684563825f0f2d05ae12f8ac682bf17dc247834f04d2019418485f1069a0c540d281a702be20bc5eb877082bf123c1a7862d158e097c3b888650e91051e235859a826b0c5c099c5f1069a0c541a941218bee11c407fc15b16ee172c0bc40f78c6a18ac57940658be20c0c1a683150bee03dc13487cb05a6019207bc6170be206843d240f38bee17e41028bc280cf0b4c182806584be2aca022cc0101e100ee26a8521078e150201ac485083611ec303847d07420f7a011c0f318e1007e27884cd0435007628185e68017086424d4009801222ec00581db001222ec00f800b0046246c01a801d120e243c20d8449087a23ec2f185c100760a9c44f84230e9a01e40b587928077002445d801f0046246c48788fb0b8210f422485e30076219c00e8907090a11ec100891307c2018c1e388f904f2206a011c41d0836112421e84eb0552008a01ac03b10ce040447a40238b42167c30485e4803b002445d801f03fe106c00488bb08fa002c1d18607003e121423d820107bd002e47d801f001222ec00581ff10cd002e00e8845001222ec00f8023113e05b421e844b02f623d420d844701fa002c303847d076610343a0400b91ea211407e8035003a243c00488bb003e) (q (ReplayFast.packedGroup 6 0x58c07b8bef0b721c5443c831306ce1e446108b71091e1da413684bf06a2147c03b88a0831b06cc59041818aba1d0c0c6849905e20ccc0b687510e8a2ddc12e8181064e15a43a38817060e156a178c74f08b609bc17887c706421fa45ed81a30e6e1ddc374885d0fb6101c63342f188b6192c3e387e507520bc43db445b84de0ce40b687c70fca0ea434487b685331f8424e81b30fc20a642bf865f0a12116c266457b8af609a22f6c3a90ee1116e097845a82f70cdc344415f8bda057a042cc5b02f60ea4042463b8eee1f1c35787e882bf0c1c0af462b87521fb2314c3a90ea10ca619087a906521f3230fc7550e921d1c357873a86430c8419287ae859730ec3b7426f8f42067e0cf874e831b063416541b9866e09ba09ec13d03711656066811c897b0c540cdc65306b104de0ab8b7f026e1b5206cc0d90dc6066c24486c2801b003400a85f8839f21a431181e50ae207740e781930d022f1a11ac4bd04690a6626182990b290c7e0ab833103322e0418f8b6d18ad17ce587826c84df191c137448b894a122c22384a888ff11fc0f245cf89022e620dcc1b9056516ae05f88988b2b02fc2e742e585ca17ca120c2410b2915ee2d5857a8c3302fc5d04617817e2cda159c0bf05650ac605f82b0862b02fc18a45ff817e006a2fcc8870289133605f8882855f02fc157429f883e13320b8c03102e10a6e14f829a89ef018c44c420786622f2a072c3c701c906ee05f81bb056600dc10344a18172128427b8206862719cc05fc313017d15be0ab856e87ff11c41ff45278efa068c3aa40bf817e1f9a22ac3fb029d0c7e198807317950c363258856832f06943b840bf817e065c3f481a107ca1e8418f830d0fc90fe60d3874e863f06843d0831f06021fd40a087e0871705ec3b840bf832e14d405f819708aa0c360d381850e9d02fe05f87e485eb06943bc42cb8ed6068c3a14147810a1dea05fc14705960bd40d081a5034e1e943bd8753086a05043e587e30b4e0b6c24a81b300f207943118509017e047217ac2cb061a1f5a165c30d0602065c1c5808d01e21ffc2f682cb0f2e0fe417a879e85970c04165438b832e069c2f684550a4e17e41c587488bf30c0421a814105ea1f12293c1410b4e0b6c29387e088ab065c1f2c1a50eed0e2e19f8231026e072c1f242f58eae0bd20cbc30d0fa5051e0cb8147061a1ffc3d2419787160d042de830d0f22065c06e80d307ca20fa1c5c5bd061a0d0422a8157032e2f5c247884f071511562de830d032e034c2ac41978682065c0cc848f08aa0e2a0a3c5ff0bf20c340a38301011a0f243cb82cb85b6169c16580690f3d17fe0d08147861a051a2fcc30d01e10b6616c876f05a61dc2098c12f173604c216cc2d905be1ec218ec4f9073d0b2e2bf849d0e420b2c31e40e7863a039a02dc5a500b5152e064854a8bef060433745e98bd21e3a2f9c6c70f1117a641682e31029179e25e8c44865717a408081051345039e19580e710410cae19585e68bd326bc07d89cc80b313fc02c45e7864a1fda2efc34101a6177c05a8b188bbf034c08a45dd8252099a177c58705dd0f4e2a483d28acb140c11d85648b3717c461b459589f20fbc58e458d82ea03c22c4c84b12ad062625681888b0313cc285457b8b122dca22bc4ad08ad0d4e1a981e4815b17ec29f40a98152000c056456d8892121c31c455d833e1e822acc77303461d2a2abc97312d2108c45442538e9e1eb412987d28157021c055435986d60d643e945558a46084c39683228a6b06843d0447588ea10143f5452d842613cc28685258dbe0c8a23ac4750ec90e761ce87d9064a1efa18dc52506360c643d445258f560c843df44f78a5a027c35e81f089df027c29a443789f2078a1a9c02f09dd098e0938c5481ff0d4c07f421b84222de410d86cb1112037442342618662098207bc5bb01ed08ae2ca86e483fb12b40fe41c380de05d209bc13704c61ab2024c525009213dc11581c3086e155a111c2230e210e7e1cf851e8a971c1c08e436385b60d8c2e4453d8bda1b6c5d94527893a21da278c49d0e090a7614e8b8e88a3114438c44eb870e159a0a0c1570281033e1a080ce8453097411444e582ae302a074c34101d103462f884a301a21b945c840cf819e157226dcba70ff913665c98b8a895f04e4096446988d2163c5e042af855e0ac20acc0b9100501ae0ac806b02f908a61898228855f2efc157433b867612ba062c66b0189088e35386b5044513462a58804846316e419f8230899f0d04184c791061110062dc833f0c7e100432043d38e1e151438542ed8ad6223417643cb87960f4c24844cd802a055439542bb89861332111c2bb0426088a266c4c50acd12de2a68bba893700340da807510d1122e06a870888ff1774282445d8cf203aa21ac3d50882300403c815b16fe1c6c09b8bcb0a4e0064160840b819a0172200c5f10ca501ce039871687ff06cc2e240c380a2156202dc6290aaa030c02d43f58c960daa1f5c64b06d10f960ab8b710d9d0eae03b81dc874302e42a5820a816f02c405b4393865606042f7830707c902fe1fd80be86f301e45fa4375861a08d2098c1310ee50db65008a7486bf169c05f41bd837a2b04527828b15a90d765c782a6837b06f452d827f15e10d5e12f8ac086a7128c2f9858b0c310d462da801904ca15ea1a7c47107a9) (ReplayFast.packedGroup 6 0x106c23582330b7212ac0ad808b01a208ac19e86c10ac204e414782d10a0a014c12380d916b60e6408b826e81172e8c3e985f101162fac29a408b80da056c02d85970946106c23582330956022c3d0833f17de08c427b81cb0ace0fcc375408b97461ffa042c4ad011901ce1dd81b080db07340ad85bb0986165c16785cb175d01a603c808c80b7128c0ad818e80b3138c3b34043836601e40e7400580d2010c002830f0fc9010e002831100b219cc3d0808b00b600141888059174611842de804306ce03e418b80690b2e1f8424a87e90b4a1f6c3d680c306161c0c3ef405980da01cc0348005062230b41b3831700b21ddc3e38bc505ba05443c687330afa1aac11482be80e701a423085bd000a0c4402d82450086165c1b386450fc20c5c616849500e621ac3f480c30e061f7c18587da80e7001403485970fc2125402d82450c8a30b41888367062e01cc2de804308c20d2c02c808501871f7423c87da810b165c05c84a50a9a083c106847d03d605641f084db05460ab4246812c80db0bc400240698f6e001418880690ce60212034c06d0c4201a431d408580d2024a036c069000a1fa417f809280d30014188805b048a0d9c324831700d20cc40ab8b7f00b21f943e386fb17c20ac43f0406980b60014122864906220d9c18b805900d21f945f087310a2230041ea812f08d611943f0406980b2001412286490fca1e8458d87c680b3001412286450fd100163f3800500b202fc03687b680b301a402c8005017e016c2568331040e058c5c086dd0f222dc41648369061a0b342448769188216c423681b508fd01b6049806900b60d3c02c80850c960da418b806c80d31f9c00280bf0f6e1f1c03480850d5e1dda042c0590fd101a6002805900b601a405f887d0652219406e806d81ee1f92034c059000a02fc18080690fde1e943e585f70f7501a600280bf0f6e098402cc7e7000a02fc02d8069066601645f78791071a1b741a3405980b2024a034c059000a02fc02880690c8e16b461482cb0716097c3bb815f05aa1f842bd8ac080d3016402d806900da133c03a85de80db01b40428c5b0ed61aa43b8406980b2016c034849b01be016a034c06900db0014035c0bf0f6d01a60cf80850ef1016600280bf00a2016c02c864703722ffc238824f057a214403c817502fa05545ab847102fa05540ba806b017e14742e2820103fe06d433c811f022a0534207821d01d5016600280bf00a212ac02d80590666030c1178283104a018c1ea846b00d202d405c80af094e16ac03681d1096a04ac00c406d8a06016c2b38c01024e01b2034c005017e016c02c822f07aa11ac0288333104a0a0c281831f0b720f2402d80bf180201e438a83ed056e117202cc05b0086001405f805100d2016419b80790d7e19042b0855f081e2c9c586811c80b3016c00280bf180201e402c81ff015e0034434406980b6010c00280bf00a202e4034833700f20fb435f86410abe091c593406980b602e4002805980b6010c05f805100f20fb435f805906ca18e45868b270b22078a02cc641188e10dc59340058fce04ec002805b06d60d9c19c864b066a01a418b8331019201643bb87c708c617ac24c85a9029e0fec0c6811a80b300141b3833906d6192c034833100b104ee3f3805b000a0d9c19c833106d6192c03480b5015e016406487770f8e118c2f5849900b60d9c034831717b616a4398814f0a220fec0d981470b260acc0b6813b188216520a3c1b306d60d9c19a83310fc2106421d838103760abc2e885d91002115a064c00506ce0ce43f4405980b21fa2034c86500b501663bb87b70d5e1f1a002c09300b200140348139027e051c02d847100d6032420983ed00b5051e002847100b60dac323836707aa0d2a034c147000a089c02d814700e600143bf8367062e0dac32380f900d21f82113c3ff00b5051e3f08059025e00141b586470fd217bc3f382f30f6d016602c809280d3016c24a84590fd217bc3e385a908aa152a02ccc0100b500161fa836b00d2316c0348147044e15a4034836709d218b4318838b044e001402d85a703660a6420d8059046a12ec26083750942153a02cc41b0366016c233807d03ba01641164069844e13a43f287e700b601a42b487c70b4e0a62113c36b0c9614ac3db87e5033f1f1c1d487e680cf17d430d405b80ce0c443ae819f00ce0c4402d8367066a1e8202dc74f04de0c1c3f288950f5a16940ab86270e6e1ba43f987db080e016c27a82270fbe124c3f08c1108d6063c0bc817b17690c1e137806705fe1fa2178c64504890ac639a842480cf019c3f3427d898614542d786b6840b13bc0f841bb83660acc0b68c5d040a1cf40dd8b1f04f909863e387a107261fa211ac65f0a3e1a0411a425d8a2a1e1210dc99f131a108c45b41a380e20e220c0c0f50b0905ee03786c481ef12e440940dd8f9a18ac3de406781ee09bc06e80670c4a0c32033c0f704de0cd434480dd01ee09bc19a83eb0436187c29381a311261e443b8825f04ce0c241928a97036a2ad40808067006e274a06ec26f01ee21d407b817b01b905b615981270561037607b826f066a05b402880dd0302068c44985ed0ef106063a486290e8d037619a86cb02ae1e4406e86e30ade01dc0da844303ba2c3432040f785e203dc137830d04c2225207bc2f1066605b40c088950666))) (q (q (ReplayFast.packedGroup 6 0xf8c34d81e904ae001c16981be803f033c524852309a6170400f8a4b007628ac109858109e6149201dc509019e292401d80ed009606b44f1404b821a079201dc509019e292401d850f071e010c37c83e31136278c047824700aa025c586805701c207941a98171058e2f5a021c0cf1492001458885fb062900ee29186ef0de20f8c376889b0a82278c1df884c803f148c2698219003e1bbc37886df07c61bb434d889b0a8209644f183bf01da2132012c27b019e028c105800304f6033c5248a4d038a00945258043148e012c01d86570d36029201dc521149a134c126854100760efc1e28a430ac60342025c3610389010e00f86df005b1a6c1b080a4804b09ec0e28003149a033c52484d3000a009452385c1037a00b4068804303ca077c04c85650476278c319880704422902016c3c5020602a433186670de6195c0164025837a13e4299827b038a000c0678a49004a03441e2804b0087068416f80430eed012e0518005104e0f7427084c717260192012c5330482278c0128005015a08fc11d8a4114560d5402582b901de06fa056c5330482278c0128b4914820d543d54025842208845a48a408007000c08b827b019e1d6c13a828b1532040426b80250159000e13d800500060c52056c3611791000e145827504f6033c3ad81c503f20374001812d0a46135c056412d89ae1be437e83e31656226c63f89ed106626d2001c27b019e1d6c0fc80dd0a460714182824d09ae001413a828b025a0efc18a85fb094a1c7437c86fd07c62cac44d81af0a0e31fc4f68003159a26d402781e900160f3404b821515a61244564863500c905560aa828b04ea254a0aac8d904f2230a08bc0f7022d047e4b0827f118d032e0dc80cf017e0014078808d08e205ec600880d00f20f5460381cf02aa07fc0da8225029a00643fe811f043a032c20741cf8fe601fc0aa8b57049106e600280930372300404641b9800a0c540dc85150bb6175c28c80bf0b1e184430182ef05fa0194255852f17fd06e62e980bf000a03c4241844708962e140b8817e836f02fc2e5411b82c6177208bc9c304f2271a08ac05116dd033e067814681bf018c09c40cf819e080403580bf000a183c2a6860b0a8a0a9c0de85cb171e130c2da80df036e04540298064822b01ac307860b054e02fc0de85cb09862e3c2da80df0372056c03181270236045c15b814d006204541c383bd089a03040ddc2f904a506e6153846f02e604520dbc06b0c16183c0de82a7024e02fc01f8149028a119c01881158d020792067c115019d067e05f812b04cd039e07389fb14ca0a3452a40e781ce28841458a1481cf0a241498ae4819f051c067820100d6183c30581bc819f033c10080bf000a018c0db826704d2005c09585510af2184c305819f068a039a0dbc0cf040201ac00283150c1e181430582a7025e023407887ff02b62eac3ce879b0da2109c3cf419f89560f4c2b0819e81cf02fc5c78b5500d6312c0738af914be0a4c50e4187957229540c2c27f15c9033e0a385490c16033c0324141880a1d7a08ac54d028d032e238807902fe05ec24d815501961d62063cbdf08160062050c0c7014100ce0328033022a18cc18a8358822b06d45e54033836a2f2c0198141057601940d98051036e06d431b8633067e12dc1348115019a031c00c87f1083e1ab402b845708560524432859e822b0194319859b03e602e408a416d85b21dcc3d982d50f7d00ce03284cf0066177a08ac0a102ba310408a4141876e10241fb8065094a17c42458187016d04f626a8b5c826f2f7c0c940b18f7e1f643b986af0f6502860588187014102de2568859003202dc02083da81071e740d087ce80cb00143e981a70e9e05b40c287e902da1f94197873116f606943bb80650fce13c40d087e102821e82032c7e9034e1d3c0b687e50ca206943bb832f0e661b84398851108c2165c3f0849503421e84032857d0b9210a43e3812f026d019605f85cf10b6020c09e8064830b06943bb81850a6905b60d28777034e1edc0dc87e505c21fa42d2874f02da0cbc39986e107aa0f9c23587e082db069c0d087a10fca1edc3f4874f0f8e2f1439986e1084a05b20dcc1a70e9e06940d0877710ca1e820cfc4910a520ef20c7c005031b1ffc0bec04302bf00143e9404382be1fa43d08043069a22741bc83f880870634321817d0f6e069c3a78823179e02fc0ab8042831b05f43db843507f105f62f8827102fa0fe45f5833f02ae0e343c8819901aa0aec1368b7682fb190c3f284610f8e069c3a788230f5a0c64036816d89ca1f820afc621069a1e840ab81a70e9e203432840dd81ba28b45188279145d024604886e682b314cc263403f828a052401f842e82a30d740de414f907e15620a3c0050629046e08d8964827728ec5518275153504e609688c512be09fc4a0412d825a0aac46b412d84ea0a2c4a8411d92ca237413a89548237237414589a0822f28ec551828b156103e60ad80f081ef03dc4eb827f13a103de13a828b13a903ae4978b4d1145037e5b988410291037606e8a8b04ea2a2206ec28b04fe2a1a06cc0d901ba2aec1408aea81bb0364146827715a103665128a0f04f2285a068ca4514ca09e452a40c9895a1242061c4bb18990036009800c81170ee429483d880db0b4c12f83030b061094111836280a717c4036805b0946) (ReplayFast.packedGroup 6 0x1a2c57740a180d6051c3218bef00aa02844d38281136502860358583028e190c5f780550d5a188430481fb0c1a0db402487c50f0611cc5c881a70e92028422080c6809301ac104825f0d16012455e404380d6033c0a3860901b207cc0fd852303fe027404381db000a02d4058864317de1f543df804304be2a5455f89b301fa075c059836c816300143288005017e02d40ed85d502ea02c40b1870c816b076c002858c8167084c639409d813a223a010c1550041000e0028003015b051c054c64300c90186321831480070634001404787ae2ea42324003800612fc32886530c1a011c0db8bef01e1011e05f805109c2137c26e84e3097e01ac12680f102c62fac19f81c70a36030c2f983ef01aa0fc407383d908e900e603587c70fca050c3f04003800a14640014021823e250a001c06b09c6137c05f84bf018a2c2c0e284e109ba132428488290ca2194c02885fb0c1a146c01080390006010c62c403980d600e41528a56807301ac01c880f03f2037405d80b3077e04e429185430df21bf41f18b2b1136011c4f28061082a0f2c09280db0181018603580d107f2202a023c50700c100e6035841708ea061a010c0bf097e2c2c25d806b01da008401c80610a0e19f433282a5008e03740fc80e1078e02a2023c2a5038a079c023820a80c32b8413f8ab6808f141c33a867f07c6195c44d871d0782011c08780cc808f27bc13f89ea807303b403580bf097e2c2c0e28a5314ae00e406e820b0742148c05a80af008e320c4f2810f021a034431180d707f9011e03580ad017e068462c804704be1f0a023c06b017e0f0424b80d106be043c3cb815d0bf100e603580ad14ae296407680bf03f203841e38c590152160c01c8662804303b403581c5017e02dc172800300aa059c03c828f04ea07744d6832d14d6298401081d30422095434c86950cb60f8c0308007008e038c4f3823901b9031626f84e3097e0312066c1851571031603580bf04d2093205bc28b04f202b204ec09d13aa09dc4eb409d851a0a044e84071813a2c9202bc23d02b901063ff806b0f3e1e8c0a1879680732cb41a4403588e2097200dc1db0bc9002602b841b0036181c00481ff019e01c401a81e2801302dc00280090bf6006c020841b0c0e13b420e841f089206cc2d0846d00e200a401c4071890a107c23d83a300e2139c1ef40b7800a015c00485fb0036010420d860709da107420f843d0366151c26885a10a2e09f40f1807f0073052c01c84390bd2257a02bc00500360754020805706fe06cc4214009883e106c00480bf003601040a6860703fe121423d80cf016e0f7a033c4d90682092a004c41b0036181c276841d089600240628c69000a03342d08599055a019a066c01b0836181c2768487083a30dc2eb81b30b3d031600d841b0c0e121420f843d018a1f9c2a681b10346139a062c0090836006c30383a3089603141568b150199031600d841f16ae006c05bc0050836181c1d1844b162a02da033cb67016d002600481b300c5015e20d801b016e181a004c05703ee0024033895705ee2502033c447087a006c20d860700ae0f3c03380c5076611242f18005036601fc17240c58836006c303841d0a8e145a033c41b0036181c02b841d09a2112422581cd059d015e02b841b0036181c243827312ae250403380050036112421e80350bc6194c4b140578836006c303848704e60014224843d00ae00d42f1819a80af106c00d8607090e09cc002805707a207d405c8009018a0d6c3b082f70216252a062c973128a09e40d987b680af03144948923126a07dc02b40c58a760014243847b0c3a006c224843d1252248c49f8067006a178c329406783ea015e17b8008807b085c44d80f5008e0314348401b8366001400d807f00fa053a01cc7b7004a03944ab401b807a006c1c7805703e6002401c843d088e0ec4271841d083614742cf4057887a111c1d884e3083a106c23d8067007a0dfc02b80e50f6d019e415859f0bae144c03340e581ca22d4142895e81cb0a1c14888a680af106c2ab85890ee900e6067800500d6107420f831504da17ec01c805701d6148c07240eb90be21ec140886c80af22c44cd8281129900e64c488ab0502251a00dc01b000a080c01c80ef090e121420e8447087a03dc1d883af09c6145c0eb851d03ea07fc29c80eb021e02bc02b40eb98a6106c20e859f01d6121c23d861d0206041c20d899b112e060442a41078836267c10d89750bfa1f8a081c41d0c9a2e2c12940f7888e10f40ed83ad022601fc0a740eb890e11ec30e841b114624a449a845f01d624ec148881c81df06cc01e8005089610f405b807f02ed033600280b78912121c242844b08f6053c078840d16fe064c06680b6807b00f442140e1822e03dc4e240ad947a230c00140a584a21bd408340998542172a02bc44b088e107c02b4097805e00dc0ba407596fe0574620405d80ea2f2a02ac2e100a9015e02e801880ab0b4c3e4404b89f20562021c2e100770b5c3df402585c20b7c3bc401f86760812001c27b004a045c0fc80dd038a0c141268003149a09c400f8a4704f607e406e81c5149a033c52484d3007628ac0218219042e292c4f1878b161a03440ec82b513560d84085816f04b61a6434b86b10dda1c0417540438086195c34d8b508077033c52485230426010c37c86570d0a)) (q (ReplayFast.packedGroup 6 0x2fc5678c4b068206943ba806d0ed9005e05f814900d61f243b881350f89005605f8b55002a065c035802506ad005605f8b5500d600941ab87be800715f4001806b017e0c0428482e5001a06a400a87d50f7e1dcc17d87130d42097c14b4015817e0b945aa806b034a0d5c3b8400d802e000c00a8147004201ac0028b6901e204743018611025e033c05f808d001a01e40148071003e01046108570802f000c0358015028e00845b4811d0c06184400280bf003200dc2ff809517be00c40a48025084210b4215801709f60e3c40f403180d6000c00a814700422da400c813b0bfe04743088603012a00c400f804300de0772018c015003217fc001806b028e00845b4811d0c22180c04a84df017e167c62a84c30ae6049401881dd001205cc03f8863053d00c600a8021017e076401880610ae1014e62a81251612218c0a9403183b22fd200cc03f00a6000c0358015028e00845b4811d0c06184406780bf03ba00c4421807100aa0064037814480ab02fc01888430c061844092849100ae027a029c06b000600540a3802116d204ec05f8005023a180c30884df019e13fc0ec804300a6108420d858b085a01c4263801f0bce00941c7801680a70adc2cf847703e215cc1d386bb046e00ec1ce8ade808702fc002801502660cb40e484e504a500fe067820a80430054001806b037a049c05f8147019e172c2bc8615094605340188b8f04c60adc02c401f827e2ed200bca5b06e22b8a00ac00300d60a9c008c0050042137c05f857504d2167c5d780f1019e008426f80bf167218442ba82690ed212b42cf806304da04a45d78017003e082c301829b0022005401f843108ce010c0398080808702fc2ba826d025209a43b481dd0582065201fc3cd0b4631841cd82c503b90086001812100d5002603c8c308007008400185750c2d000e0028315004202fc01f8b8f0086008401f819f017e09ac0568009000a000c13382690bba005426185770ca220a41cf851f00fa220443480f106820582021c021007e02fc056800500062e3c13485dd0986147c033814e807f001400480550042010c02e803f0fe6053a021c00900a6001402a80850c021834305802100861314132805b00e30254038405b811601d402d80188117072c0ee806f029d016e02d814e80eb01d40a78097075619a41054075817e053400c81c3029d010e0048053000a0154300860d0c1600840568003017e172c1368043029e10cc00b801102560df40bc843f0aa6023403a80990116131a04cc4f908021942045c08b0a6e02f4105406782f20176237814e80ab18043058021015a00240028003017e014c02a806701e2010c03a805c80e301c41054073895a005c095801f05d2082a02ec4ad000a1804306860b004202b40048003017e19445f5833f09f213dc02e851f00e6145a03ac4ad0ca20e5418e8bea80ab001400480530c02183401080ad0006015432840738b8e131413284130416046435d809a80cf049c5b085cb01e60aa402cc20b098a1aec0f840558b7212ac05f807902b60f240ee84ff0582147c02a86d300c216ac275404b824a20e40bd84e68043051c300806b0012182409c80210c1a012c305820b049a02b4001806700b21fcc327851f02e613fc0ee40678006001400480ad028e182430686010096182c105806b0272008404a8305049a02fc0788bdf00ce147c27f81dd10a6043403a4067828e180403580090c1204e4010860d0096182c1058095017e0c1400280f117be02b4328824d16be0524030842f073618c43c8404b815a0014328806b028e182400481c5004204e412686010c1a02b40028003017e012c221870b03da14dc0f78491024a03040dd816a80972e4c025806b004204e412680bf0c82019c2f3853703de01842488125018206443f9816a80cf2e4c0358021049a02fc26384fd09fe019c0b881dc80cf01ac12680bf01e203cc36c406188de119c0a4403f825202fc02185dd02b600fa02cc06b060a1142029c06b017e037a021c06b049a02fc033400980120192012c0250faa0b8c3b94009800a018402986330c5e02fc02884ab036a075c02181ff019e076c002865300b218243068009013201cc168839b033e1fec1ee81fd162a03c2039c44508a617740b2815b075e312403986068133000c05f805309f2010c255800500b20024317839f00cf177408d80f880a702fc02884ab00860014001814700c6190c02a853100a602741cf84c30132019a04ec2c30bb9019e0028043017e075c0ed826904621632029c0050086051c32180bf00a20154298860d0c12075c0ff81db0006019c118805301321632029c043017e014400280550006076c0ff81d7028e182430686430a62019c11881b504ca16341c180530299019e05f805100c6051c25580cf00d6067c14e82690bba099c24884c3098a005c28f839b162a0b9c1ee82e501e20ef41d280d50fc20cac39d81350ea1015632088251091010e00283150152010c0eb812f03520014284818f0706048c03383e500d600ec18087d50f7e11842d3825f0b9a1a9414a403b80aa00ec3ea4067872a0b3a021c04300c9012601384d5078e2cba021c04303b6001400181d70b1a051c321862100d607cc30481fb03fe027404380bf17de0154033831b01620db40508c590f9201244d940b180d629dc56e8891043e) (ReplayFast.packedGroup 6 0x1034e057a000c74f02be0f9400887a100ca2f3c000815f001616f4002400182be000c2f88b6f000e18643db815f060600340004007801e17c45b787db02be1f1c3f082db0012001c36687dc801f002c0af400d84be1f1a005c7e5034e06943a788650eed001600284bc8003000407f40098002166a003c00106ed000e0d081a502fa1dda000c001000604bc0ba8013004202fc00c8003025e004c0c580cf000a0034000800f004201ac05f800705ca2a8c57689b9151a00544f880d302d21dc43b6825f04262062003c00703fe000c0098005001a008403580bf00ca16b402886390066051c2fd844f0262181c16c800b13b1001e0038003000a01ac004814707ca04c2001c013000a008405f80030012019408a814702da005a001c013004202fc0018019822a0192001c003000a01ac01d80130316033c002800d0002003c010839d15da26e45468adf0686034c55189f1002b022401e4003828e0014035803b0026033c00680bf0042286c5c78ac118b2006441e84e50006005200cc021000a003400981471436006418d8adf00d602fc5c78ac1000226e40678aed00a20524196816717ea110c31c801d14f206ac1b980a5008d006605f802101d2208c0a4401788d22182009c7a1002300143ff400d8e9e0004010800d020203ec4d8400d801a000401089a5020a273a006c89503fe0024003c001001a0792000c005002e053c00b8005000200440678007004201ac00c81bd011a049c0a3801300361b9a00cc017000a02340008019011e024200cc001002202fc0b98017005e2c240258001002202fc0b9856f000e002400680170bfe1b9c027801f0b3a180c029824303bd005e00280010022001c017802100d602fc08680b9015e17e4092812702ba06f407880830afa01ec25787ff0f36100c00c4011800e00040178005004201ac15381210ed2004408680af002e04dc0784017800e008403580010022043415381210ed21b9c01840118022001400b4011804201ac00382a7019e003c0088a8d12c6296c0118aec8023033c003802100d600445368289144d00460028025062a001c01089ff000228ec46d800f146601ac15381210ed2033c01785fb0c22180c14d8071017a0efc1e583cd1446298c01584d5027a1be437e83e3165a226c1b789e9071e0e445f48a6900120042012c021000e01ac153800f0512282445b80238a46051c30184d7004201ac0038121054e033c000802f0bf6184414d8071017a0efc1e6854306f600a200bc1090311001e0ff80018002003c010806b10fe272c4ec800703b6273c4ef80cf13c2005c0ea89c8802f132c291821309e6010c191855501c6195c36f83b5030614fc2c0849f0a79004e01787228017033c007802115da2a340128ae2800300040518007801e00fa000c0a3019e076c02f800f004201ac0ea801300162a4448f8a93150a29c426584f302020d8412d86990d2e1bcc28086610a16143416b85c30b7e2f640008007009a0e1405386d7078a0f1c1cb400b8146004c0ea80cf03b60084035800b155a29cc55784f30a46005c26580270a821be437e86ff0d0a1bcc332850b05ae2f6400080aa801700b410980cf010e028c00981db004201ac01a8b05004613cc4f9804303d2002c2598b0700720efc01b83c302220fbc208838f0a1a1bbc36f86850d360102021c68f07c6140434a804183820b4c12b403989e600e412b86550d320b5c379858080730b8416988310b0100de0678005004201ac1df8b3118ee01f403f8b030eee0b7c0a04035805a084c051801303aa076c010806b002e21bc347869307c6140432b869504ae0b4c0e084b1004e1b22016c0cf0146004c0ea81db00422a0454184cb0a46005c01385410cae00b2013c523077e0f145988c77071e2c0453f852d1555005e0ed802100d6075400b8aa915fa29f4265886f04261a3c1f186f30d2a16041708256802f148c26a8027078e150437f86650155004e007802115462a34067820b03b62ba457684cb0a46075453c84f30a5a15541c783bf16620fa2007c065006a00e40078157111a066411f82ec801f003c020803503e6001401b400f808200e4446823b0ad6004c0078017006a07cc002806903c9010601a800903e6003201cc0bf0042051c2f8869f0c7216cc13485b70ada12ac01a800903e6033c035800d037a0484308812f00e200e40ef865f0392007a01ac14703e6001401080bf012601942f88115006a2ffc0068014806b01040498021017e019408a803503e601ac2b580f3024101060a38093004202fc0328115006a07cc03580e90292048201ac1f3017e2d5401a4037811a01e40f04035804201ac05f815080630014022808c80371204438400980420024439800916f2032a004c0090b5a0192004c14700421ae423885e1044a00d405f8c6b0c22161c3078603056e006c62a85ff006e1144092817f00f2002425483b9082a0f6200dc47100421784301860f006a02fc2c386110d720894635803100f201dc00d8843029a082c00281250a6e03240464031804211c42f0847117ea032a014c7250df900960438523009100860c783e502bd00663cf81a10fa1005e397833f02c61baa00ac015017e033c0a3806b107a052400b87d50ee604d43f04017819e051c41e8017033a0bd418c806b04be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17871 : (runProg 6 (evenMask 217) (s17871,get4 s17871 0) p17871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h56 h64 h78 h81 h84 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4173 u14 14) u56 56) u78 78) u120 120)
  have u33 := (R (R (R (R Z4175 u14 14) u56 56) u78 78) u120 120)
  have u97 := (R (R (R (R Z4176 u14 14) u56 56) u78 78) u120 120)
  have u86 := (R (R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78) u120 120)
  have u29 := (R (R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93) u120 120)
  have u48 := (R (R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112) u120 120)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s17871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5297,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1139 86),(R Z7205 u92 92),(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z2056,Z3188⟩,⟨⟨Z189,Z6112,Z189,Z189⟩,⟨Z1317,(R Z7560 u64 64),Z1317,Z1317⟩,(R u109 Z2317 109),Z3498⟩,⟨⟨(R u16 Z367 16),Z6416,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1519,(R Z7836 u64 64),Z1519,Z1519⟩,(R u113 Z2613 113),Z3817⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6632,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1784,Z2959,(R (R Z4975 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5671,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1156,Z7281,Z1156,Z1156⟩,Z2155,Z3211⟩,⟨⟨Z244,Z6184,Z244,Z244⟩,⟨Z1341,(R (R Z7650 u88 88) u92 92),Z1341,Z1341⟩,(R u109 Z2360 109),Z3564⟩,⟨⟨(R u1 Z414 1),(R Z6446 u64 64),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 Z1583 29),(R u49 Z2682 49),Z3873⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(R Z6712 u64 64),(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,Z1875,Z2997,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5972,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z7436,Z1190,Z1190⟩,(R u107 Z2228 107),Z3263⟩,⟨⟨Z309,Z6306,Z309,Z309⟩,⟨Z1397,(R (R Z7696 u64 64) u92 92),Z1397,Z1397⟩,(R u113 Z2511 113),Z3616⟩,⟨⟨Z501,(R Z6494 u92 92),Z501,Z501⟩,Z1618,(R (R Z2757 u22 22) u56 56),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6915,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1955,Z3067,(R (R Z5129 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6036,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1278 u17 17),Z7472,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u48 (R u43 Z2248 43) 48),Z3373⟩,⟨⟨Z347,Z6352,Z347,Z347⟩,⟨Z1426,(R Z7752 u92 92),Z1426,Z1426⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨(R u107 Z556 107),(R Z6564 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u16 Z1642 16),Z2833,Z4866⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z7033 u64 64),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,Z1994,(R Z3101 u92 92),(R (R (R (R Z5179 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u86 Z1143 86) u88 88),(R Z7226 u64 64),(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,Z2079,Z3197⟩,⟨⟨(R u1 Z206 1),(R Z6124 u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1321,Z7586,Z1321,Z1321⟩,(R u109 Z2324 109),Z3506⟩,⟨⟨Z372,Z6424,Z372,Z372⟩,Z1532,Z2628,Z3825⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6646,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u107 Z1819 107),Z2975,Z4988⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1160,(R Z7292 u64 64),Z1160,Z1160⟩,Z2178,(R Z3237 u47 47)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z6198,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1351,(R (R Z7672 u64 64) u88 88),Z1351,Z1351⟩,(R u109 (R u107 Z2419 107) 109),Z3574⟩,⟨⟨(R u65 Z446 65),(R Z6458 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1587 29),(R u113 Z2712 113),Z3878⟩,⟨⟨Z883,Z6762,Z883,Z883⟩,Z1880,(R u43 Z3018 43),(R (R Z5103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5984 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,Z7440,Z1194,Z1194⟩,(R u107 Z2233 107),Z3303⟩,⟨⟨Z329,Z6316,Z329,Z329⟩,⟨(R Z1407 u92 92),Z7710,(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2522,Z3641⟩,⟨⟨(R Z508 u78 78),Z6508,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1623,(R u86 Z2778 86),(R (R Z4756 u14 14) u78 78)⟩,⟨⟨(R u84 Z968 84),(R Z6958 u64 64),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1967,(R Z3075 u64 64),(R (R Z5135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6052,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z7482 u64 64),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u107 Z2271 107),Z3382⟩,⟨⟨Z351,Z6372,Z351,Z351⟩,⟨(R Z1435 u20 20),(R (R Z7762 u64 64) u92 92),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u113 Z2556 113),Z3762⟩,⟨⟨(R u16 Z576 16),Z6574,(R u16 Z576 16),(R u16 Z576 16)⟩,(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z2837 u120 120),Z4901⟩,⟨⟨(R (R Z1065 u17 17) u22 22),(R Z7081 u64 64),(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,(R Z2017 u47 47),Z3105,(R (R (R (R Z5189 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z7246,Z1148,Z1148⟩,(R Z2097 u112 112),Z3203⟩,⟨⟨(R u65 Z225 65),Z6144,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1326,(R Z7626 u64 64),Z1326,Z1326⟩,(R u109 Z2328 109),Z3524⟩,⟨⟨Z386,Z6432,Z386,Z386⟩,(R u86 Z1560 86),(R (R Z2654 u20 20) u56 56),Z3858⟩,⟨⟨Z762,Z6664,Z762,Z762⟩,Z1849,Z2986,Z5018⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5792 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1166,Z7421,Z1166,Z1166⟩,Z2203,Z3244⟩,⟨⟨Z277,Z6218,Z277,Z277⟩,⟨(R Z1355 u92 92),(R (R Z7687 u64 64) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2490 49),Z3583⟩,⟨⟨Z475,(R Z6468 u88 88),Z475,Z475⟩,Z1604,(R u113 Z2719 113),Z3882⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z6828 u64 64) u88 88),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1887,(R u107 Z3035 107),(R (R Z5115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6008,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),(R Z7444 u92 92),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u107 Z2237 107),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z333,Z6332,Z333,Z333⟩,⟨(R Z1411 u92 92),Z7728,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2526 49),Z3684⟩,⟨⟨(R u43 Z522 43),Z6526,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1627,Z2787,(R (R Z4765 u14 14) u78 78)⟩,⟨⟨Z979,(R Z6982 u92 92),Z979,Z979⟩,Z1982,Z3079,(R (R Z5151 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z6070,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1307,(R Z7500 u64 64),Z1307,Z1307⟩,(R u107 Z2278 107),Z3462⟩,⟨⟨(R u16 Z355 16),Z6388,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 Z1468 29),(R (R Z7768 u64 64) u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2576 49),Z3794⟩,⟨⟨Z593,Z6592,Z593,Z593⟩,(R Z1755 u33 33),Z2916,(R (R Z4909 u14 14) u78 78)⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R (R Z7136 u64 64) u92 92),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,Z2038,(R u109 Z3134 109),Z5225⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5615,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1152,(R Z7255 u92 92),Z1152,Z1152⟩,(R u45 (R u43 Z2103 43) 45),Z3207⟩,⟨⟨(R u65 Z232 65),Z6156,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,(R Z7641 u88 88),Z1330,Z1330⟩,(R u48 (R u45 Z2332 45) 48),Z3547⟩,⟨⟨(R Z402 u88 88),Z6440,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u29 Z1573 29),(R u84 Z2669 84),Z3863⟩,⟨⟨(R Z775 u80 80),Z6692,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1864,Z2993,(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5906 u88 88),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1186,(R Z7432 u88 88),Z1186,Z1186⟩,(R u43 Z2224 43),Z3258⟩,⟨⟨(R u86 Z289 86),Z6296,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1365,(R Z7691 u92 92),Z1365,Z1365⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3596⟩,⟨⟨Z489,(R Z6484 u88 88),Z489,Z489⟩,Z1608,Z2731,Z3886⟩,⟨⟨(R u84 Z923 84),(R (R Z6847 u64 64) u92 92),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u109 Z1924 109),(R u107 Z3044 107),(R (R Z5124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6020,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R Z7451 u92 92),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,(R u48 (R u43 Z2243 43) 48),Z3351⟩,⟨⟨Z340,Z6344,Z340,Z340⟩,⟨Z1419,(R Z7739 u92 92),Z1419,Z1419⟩,(R u49 Z2531 49),Z3719⟩,⟨⟨(R u107 Z547 107),(R Z6536 u92 92),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u16 Z1633 16),(R Z2810 u56 56),Z4825⟩,⟨⟨(R u84 Z1025 84),(R (R Z7000 u64 64) u92 92),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1990,Z3090,(R (R Z5156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z6092,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1311,(R (R Z7530 u64 64) u92 92),Z1311,Z1311⟩,(R u109 Z2313 109),Z3491⟩,⟨⟨Z363,Z6406,Z363,Z363⟩,⟨(R u29 Z1477 29),(R Z7817 u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2602 113),Z3810⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6608,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,(R Z1779 u97 97),(R u113 Z2937 113),(R (R Z4918 u14 14) u78 78)⟩,⟨⟨(R u86 Z1129 86),Z7194,(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z2047,(R u109 Z3145 109),Z5251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5308 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1140 86),Z7216,(R u86 Z1140 86),(R u86 Z1140 86)⟩,(R u48 Z2060 48),Z3191⟩,⟨⟨Z194,Z6116,Z194,Z194⟩,⟨Z1318,(R Z7563 u64 64),Z1318,Z1318⟩,(R u109 Z2318 109),Z3500⟩,⟨⟨Z369,Z6418,Z369,Z369⟩,⟨(R u29 Z1520 29),(R Z7839 u64 64),(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u113 Z2614 113),Z3818⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6636,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u43 Z1789 43),Z2962,Z4979⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1157,(R Z7282 u64 64),Z1157,Z1157⟩,Z2175,Z3229⟩,⟨⟨Z247,(R Z6186 u88 88),Z247,Z247⟩,⟨Z1342,(R (R (R Z7651 u64 64) u88 88) u92 92),Z1342,Z1342⟩,(R u109 Z2361 109),Z3566⟩,⟨⟨(R u65 Z434 65),(R Z6450 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1584 29),(R u49 Z2688 49),Z3874⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z6721 u92 92),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,Z1876,Z2998,(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,Z5976,Z87,Z87⟩,⟨Z1191,Z7437,Z1191,Z1191⟩,(R u107 Z2229 107),Z3291⟩,⟨⟨Z310,Z6308,Z310,Z310⟩,⟨Z1398,Z7697,Z1398,Z1398⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨Z505,(R Z6496 u92 92),Z505,Z505⟩,(R Z1620 u93 93),(R Z2759 u22 22),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6935,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1956,Z3072,(R (R Z5130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6044,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,(R Z7473 u64 64),Z1283,Z1283⟩,(R u48 (R u43 Z2249 43) 48),Z3375⟩,⟨⟨Z348,(R Z6356 u88 88),Z348,Z348⟩,⟨Z1429,(R (R Z7753 u64 64) u92 92),Z1429,Z1429⟩,(R u113 Z2552 113),Z3758⟩,⟨⟨(R u107 Z557 107),(R (R Z6566 u64 64) u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,(R Z1647 u64 64),(R Z2834 u120 120),(R (R Z4872 u56 56) u120 120)⟩,⟨⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z7071,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,Z1995,(R Z3102 u92 92),(R (R Z5181 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5571,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u86 Z1144 86) u88 88),(R Z7238 u92 92),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,Z2082,Z3199⟩,⟨⟨(R u1 Z211 1),(R Z6132 u92 92),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1322,(R Z7595 u92 92),Z1322,Z1322⟩,(R u109 Z2325 109),Z3517⟩,⟨⟨(R u16 Z373 16),Z6426,(R u16 Z373 16),(R u16 Z373 16)⟩,(R (R Z1545 u14 14) u22 22),(R (R Z2650 u20 20) u56 56),Z3830⟩,⟨⟨Z724,Z6648,Z724,Z724⟩,(R u107 Z1828 107),Z2978,Z4992⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5777,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,Z7400,Z1161,Z1161⟩,Z2197,Z3239⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z6206,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1352,(R (R Z7677 u64 64) u88 88),Z1352,Z1352⟩,(R u109 (R u107 Z2420 107) 109),Z3575⟩,⟨⟨(R u65 Z449 65),(R Z6460 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u29 Z1588 29),(R u113 Z2713 113),Z3879⟩,⟨⟨(R (R (R Z904 u17 17) u20 20) u22 22),Z6782,(R (R (R Z904 u17 17) u20 20) u22 22),(R (R (R Z904 u17 17) u20 20) u22 22)⟩,Z1882,(R u107 Z3028 107),(R (R Z5105 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5994,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),Z7441,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u107 Z2234 107),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z330,Z6320,Z330,Z330⟩,⟨(R Z1408 u92 92),(R Z7711 u64 64),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2523 49),Z3652⟩,⟨⟨Z509,Z6510,Z509,Z509⟩,(R Z1624 u93 93),(R u86 Z2779 86),(R (R Z4758 u14 14) u78 78)⟩,⟨⟨(R u84 Z970 84),(R Z6970 u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,Z1973,Z3076,(R (R Z5136 u14 14) u78 78)⟩⟩,⟨⟨⟨Z172,(R Z6056 u88 88),Z172,Z172⟩,⟨(R Z1304 u81 81),Z7484,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u107 Z2272 107),Z3388⟩,⟨⟨Z352,Z6376,Z352,Z352⟩,⟨(R Z1438 u20 20),(R Z7764 u92 92),(R Z1438 u20 20),(R Z1438 u20 20)⟩,(R u113 Z2557 113),Z3763⟩,⟨⟨(R u16 Z577 16),Z6576,(R u16 Z577 16),(R u16 Z577 16)⟩,(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z2838 u120 120),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R u86 Z1071 86),(R Z7118 u92 92),(R u86 Z1071 86),(R u86 Z1071 86)⟩,(R Z2018 u47 47),(R u45 Z3108 45),(R (R Z5190 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5611,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,(R Z7247 u64 64),Z1149,Z1149⟩,(R (R Z2099 u112 112) u120 120),Z3204⟩,⟨⟨(R u65 Z226 65),Z6148,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z7629 u64 64),Z1327,Z1327⟩,Z2329,Z3525⟩,⟨⟨Z392,Z6434,Z392,Z392⟩,(R u86 Z1563 86),Z2662,Z3859⟩,⟨⟨(R Z772 u80 80),Z6676,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1853,Z2988,Z5044⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5798 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,(R Z7422 u64 64),Z1167,Z1167⟩,Z2204,Z3246⟩,⟨⟨(R u86 Z283 86),Z6220,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R Z1359 u92 92),(R Z7688 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2491 49),Z3585⟩,⟨⟨(R Z480 u14 14),(R Z6472 u88 88),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1605,(R u113 Z2720 113),Z3883⟩,⟨⟨(R u86 (R u84 Z920 84) 86),(R Z6829 u92 92),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,Z1888,(R u107 Z3037 107),(R (R Z5117 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1209,(R Z7446 u92 92),Z1209,Z1209⟩,(R u107 Z2239 107),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z334,Z6336,Z334,Z334⟩,⟨Z1414,Z7730,Z1414,Z1414⟩,(R u49 Z2527 49),Z3708⟩,⟨⟨(R u43 Z531 43),Z6528,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u16 Z1628 16),Z2804,(R (R Z4766 u14 14) u78 78)⟩,⟨⟨(R Z988 u81 81),Z6984,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1984,Z3080,(R (R (R (R Z5153 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z178,Z6072,Z178,Z178⟩,⟨Z1308,(R (R Z7511 u64 64) u88 88),Z1308,Z1308⟩,(R u45 Z2309 45),Z3465⟩,⟨⟨Z356,Z6392,Z356,Z356⟩,⟨(R u29 Z1469 29),(R Z7775 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2579 49),Z3795⟩,⟨⟨Z606,Z6594,Z606,Z606⟩,(R Z1756 u33 33),(R u113 Z2921 113),(R (R Z4911 u14 14) u78 78)⟩,⟨⟨(R u86 Z1126 86),(R Z7169 u64 64),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2041,(R u109 Z3137 109),Z5234⟩⟩⟩,⟨⟨⟨⟨Z35,Z5629,Z35,Z35⟩,⟨Z1153,(R (R Z7256 u64 64) u92 92),Z1153,Z1153⟩,(R u109 (R u107 Z2129 107) 109),Z3208⟩,⟨⟨(R u65 Z233 65),Z6160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1338,(R (R Z7642 u64 64) u88 88),Z1338,Z1338⟩,(R u45 Z2334 45),Z3551⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6442,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R u29 Z1574 29),(R u84 Z2670 84),Z3864⟩,⟨⟨Z776,Z6694,Z776,Z776⟩,Z1866,Z2994,(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1187,(R (R Z7433 u64 64) u88 88),Z1187,Z1187⟩,(R (R u43 Z2225 43) u47 47),Z3260⟩,⟨⟨(R u86 Z292 86),Z6298,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1381,(R Z7693 u92 92),Z1381,Z1381⟩,(R u113 Z2506 113),Z3599⟩,⟨⟨Z495,(R Z6486 u88 88),Z495,Z495⟩,Z1615,Z2734,(R (R Z4733 u14 14) u78 78)⟩,⟨⟨(R u86 Z926 86),(R Z6862 u64 64),(R u86 Z926 86),(R u86 Z926 86)⟩,(R u109 Z1925 109),(R u107 Z3045 107),(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6024,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R Z7452 u64 64) u92 92),(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R (R Z1227 u20 20) u22 22) u56 56)⟩,(R u43 Z2245 43),Z3353⟩,⟨⟨Z341,(R Z6346 u64 64),Z341,Z341⟩,⟨Z1420,(R (R Z7740 u64 64) u92 92),Z1420,Z1420⟩,(R u49 Z2532 49),Z3733⟩,⟨⟨(R u107 Z548 107),(R Z6540 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1636,(R Z2811 u56 56),Z4835⟩,⟨⟨(R u84 Z1031 84),(R Z7021 u64 64),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1991,Z3092,(R (R (R (R Z5161 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z185,Z6094,Z185,Z185⟩,⟨Z1312,(R Z7545 u64 64),Z1312,Z1312⟩,(R u109 Z2314 109),Z3493⟩,⟨⟨(R u16 Z364 16),(R Z6410 u92 92),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1487 29),(R Z7822 u64 64),(R u29 Z1487 29),(R u29 Z1487 29)⟩,(R u113 Z2603 113),Z3811⟩,⟨⟨(R Z615 u92 92),Z6612,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1780 u97 97),Z2942,(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R u86 Z1130 86),Z7196,(R u86 Z1130 86),(R u86 Z1130 86)⟩,Z2049,Z3158,(R (R Z5254 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5309 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1141 86),(R Z7217 u92 92),(R u86 Z1141 86),(R u86 Z1141 86)⟩,(R u48 Z2064 48),Z3193⟩,⟨⟨(R u1 Z195 1),Z6118,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1319,(R (R Z7577 u64 64) u88 88),Z1319,Z1319⟩,(R u109 Z2322 109),Z3501⟩,⟨⟨(R u16 Z370 16),Z6420,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1523 29),(R Z7845 u64 64),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u113 Z2616 113),Z3821⟩,⟨⟨(R u109 Z657 109),Z6640,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z1793 43),Z2965,Z4981⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5757 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,Z7288,Z1158,Z1158⟩,Z2176,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z6188 u88 88),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1343,(R Z7652 u88 88),Z1343,Z1343⟩,(R u109 Z2363 109),Z3570⟩,⟨⟨(R u65 Z437 65),(R Z6452 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u29 Z1585 29),(R u49 Z2694 49),Z3875⟩,⟨⟨(R u48 (R u16 Z796 16) 48),(R Z6730 u64 64),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,Z1877,(R u43 Z3005 43),(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z5978,Z88,Z88⟩,⟨Z1192,Z7438,Z1192,Z1192⟩,(R u107 Z2230 107),Z3294⟩,⟨⟨Z321,(R Z6310 u92 92),Z321,Z321⟩,⟨Z1401,Z7703,Z1401,Z1401⟩,(R u113 Z2515 113),Z3635⟩,⟨⟨(R Z506 u78 78),Z6498,(R Z506 u78 78),(R Z506 u78 78)⟩,(R Z1621 u93 93),(R u86 Z2769 86),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6936 u92 92),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1959,(R Z3073 u64 64),(R (R Z5132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6048,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1296,Z7477,Z1296,Z1296⟩,(R u43 Z2252 43),Z3378⟩,⟨⟨Z349,(R Z6364 u92 92),Z349,Z349⟩,⟨Z1432,(R Z7757 u92 92),Z1432,Z1432⟩,(R u113 Z2553 113),Z3759⟩,⟨⟨(R u107 Z558 107),(R (R Z6568 u64 64) u92 92),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1655,(R Z2835 u120 120),(R (R Z4879 u56 56) u120 120)⟩,⟨⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R Z7072 u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,Z2006,(R Z3103 u92 92),(R (R (R (R Z5187 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5584,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u86 Z1145 86) u88 88),Z7240,(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,Z2088,Z3200⟩,⟨⟨(R u1 Z213 1),Z6136,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1323,(R (R Z7596 u64 64) u92 92),Z1323,Z1323⟩,(R u109 Z2326 109),Z3519⟩,⟨⟨Z380,Z6428,Z380,Z380⟩,(R u86 Z1556 86),(R (R Z2651 u20 20) u56 56),Z3837⟩,⟨⟨(R u16 Z732 16),(R Z6650 u64 64),(R u16 Z732 16),(R u16 Z732 16)⟩,(R Z1833 u97 97),Z2983,Z4999⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5783 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1162,Z7412,Z1162,Z1162⟩,Z2201,Z3241⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z6208,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1353,(R (R Z7681 u64 64) u88 88),Z1353,Z1353⟩,(R u109 (R u107 Z2421 107) 109),Z3578⟩,⟨⟨Z455,(R Z6464 u88 88),Z455,Z455⟩,Z1589,(R u113 Z2714 113),Z3880⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u22 22),Z6791,(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,Z1884,(R u107 Z3031 107),(R (R (R (R Z5111 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5996,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z7442,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u107 Z2235 107),(R Z3312 u120 120)⟩,⟨⟨Z331,Z6324,Z331,Z331⟩,⟨(R Z1409 u92 92),Z7716,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2524 49),Z3671⟩,⟨⟨(R Z510 u78 78),Z6518,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1625,(R u86 Z2780 86),(R (R Z4762 u14 14) u78 78)⟩,⟨⟨(R u84 Z971 84),(R (R Z6972 u88 88) u92 92),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1976,(R Z3077 u64 64),(R (R Z5137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6058,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z7485 u64 64),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u107 Z2276 107),Z3417⟩,⟨⟨Z353,Z6380,Z353,Z353⟩,⟨(R Z1439 u20 20),(R (R Z7765 u64 64) u92 92),(R Z1439 u20 20),(R Z1439 u20 20)⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨Z579,Z6580,Z579,Z579⟩,Z1742,Z2839,(R (R Z4907 u14 14) u78 78)⟩,⟨⟨(R u86 Z1072 86),Z7126,(R u86 Z1072 86),(R u86 Z1072 86)⟩,(R Z2021 u47 47),(R u45 (R u29 Z3115 29) 45),(R (R Z5191 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5613 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1150,(R Z7251 u92 92),Z1150,Z1150⟩,(R (R Z2100 u112 112) u120 120),Z3205⟩,⟨⟨(R u65 Z227 65),Z6152,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1328,(R (R Z7633 u88 88) u92 92),Z1328,Z1328⟩,(R u48 (R u45 Z2330 45) 48),Z3545⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6436,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,(R (R Z1568 u78 78) u93 93),(R u84 Z2663 84),Z3860⟩,⟨⟨(R Z773 u80 80),Z6680,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1856,Z2989,(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5819 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z7423 u88 88),Z1168,Z1168⟩,Z2206,Z3252⟩,⟨⟨(R u86 Z285 86),Z6226,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1360,(R Z7689 u92 92),Z1360,Z1360⟩,(R u49 Z2495 49),Z3589⟩,⟨⟨(R Z485 u14 14),(R Z6478 u88 88),(R Z485 u14 14),(R Z485 u14 14)⟩,Z1606,(R u113 Z2725 113),Z3884⟩,⟨⟨(R u86 (R u84 Z921 84) 86),Z6837,(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,(R u45 Z1899 45),(R u107 Z3041 107),(R (R Z5121 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6014,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z7447 u92 92),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,(R u107 Z2240 107),Z3322⟩,⟨⟨Z335,Z6340,Z335,Z335⟩,⟨Z1416,(R Z7732 u64 64),Z1416,Z1416⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨(R u107 Z542 107),(R Z6532 u64 64),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1630,Z2807,(R (R Z4767 u14 14) u78 78)⟩,⟨⟨(R u84 Z1018 84),Z6990,(R u84 Z1018 84),(R u84 Z1018 84)⟩,Z1985,Z3083,(R (R Z5154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6076,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1309,(R Z7512 u92 92),Z1309,Z1309⟩,(R u45 Z2311 45),Z3488⟩,⟨⟨Z359,(R Z6402 u88 88),Z359,Z359⟩,⟨(R u29 Z1470 29),(R Z7795 u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2587 49),Z3799⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6598 u64 64),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1772,(R u113 Z2928 113),(R (R Z4915 u14 14) u78 78)⟩,⟨⟨(R u86 Z1127 86),Z7191,(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2043,(R u109 Z3139 109),(R (R Z5243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z7271 u64 64),Z1154,Z1154⟩,(R u109 (R u107 Z2140 107) 109),Z3209⟩,⟨⟨(R u65 Z237 65),Z6176,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1339,(R (R Z7643 u88 88) u92 92),Z1339,Z1339⟩,(R u45 Z2335 45),Z3553⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6444,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u29 Z1575 29),(R u84 Z2674 84),Z3866⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z6696,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,Z1867,Z2995,(R (R Z5065 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5960,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1188,(R Z7434 u92 92),Z1188,Z1188⟩,(R u107 Z2226 107),Z3261⟩,⟨⟨(R Z295 u78 78),Z6300,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1382,(R Z7694 u92 92),Z1382,Z1382⟩,(R u113 Z2507 113),Z3601⟩,⟨⟨Z499,(R Z6488 u88 88),Z499,Z499⟩,Z1616,(R Z2755 u56 56),Z4734⟩,⟨⟨Z936,Z6906,Z936,Z936⟩,(R Z1939 u97 97),Z3052,(R (R Z5126 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z6032,Z139,Z139⟩,⟨Z1254,Z7459,Z1254,Z1254⟩,(R u43 Z2246 43),Z3357⟩,⟨⟨Z343,(R Z6348 u64 64),Z343,Z343⟩,⟨Z1423,(R Z7746 u92 92),Z1423,Z1423⟩,(R u113 Z2549 113),Z3737⟩,⟨⟨(R u107 Z551 107),(R Z6560 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u16 Z1637 16),Z2828,Z4836⟩,⟨⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R Z7026 u64 64),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,Z1992,Z3095,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z6096,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1315,(R Z7551 u64 64),Z1315,Z1315⟩,(R u109 Z2315 109),Z3495⟩,⟨⟨Z365,(R Z6412 u92 92),Z365,Z365⟩,⟨(R u29 Z1488 29),(R Z7826 u64 64),(R u29 Z1488 29),(R u29 Z1488 29)⟩,(R u113 Z2604 113),Z3813⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6616,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R Z1781 u97 97),Z2946,(R (R Z4920 u14 14) u78 78)⟩,⟨⟨(R u86 Z1131 86),Z7200,(R u86 Z1131 86),(R u86 Z1131 86)⟩,(R u48 Z2051 48),Z3176,Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5547 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u86 Z1142 86) u88 88),Z7225,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,(R u48 Z2067 48),Z3195⟩,⟨⟨(R u1 Z200 1),Z6120,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1320,(R Z7578 u92 92),Z1320,Z1320⟩,(R u109 Z2323 109),Z3503⟩,⟨⟨(R u16 Z371 16),Z6422,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u29 Z1526 29),(R Z7850 u64 64),(R u29 Z1526 29),(R u29 Z1526 29)⟩,(R u113 Z2617 113),Z3823⟩,⟨⟨(R u109 Z659 109),Z6644,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1815 107),Z2973,Z4982⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5764 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1159,(R Z7289 u64 64),Z1159,Z1159⟩,Z2177,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z270 u22 22),(R Z6194 u92 92),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1350,(R (R Z7659 u64 64) u88 88),Z1350,Z1350⟩,(R (R Z2381 u78 78) u112 112),Z3572⟩,⟨⟨(R u65 Z440 65),(R (R Z6456 u88 88) u92 92),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 Z1586 29),(R u113 Z2708 113),Z3876⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(R Z6754 u92 92),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,Z1879,(R u43 Z3009 43),(R (R Z5102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,Z7439,Z1193,Z1193⟩,(R u107 Z2232 107),Z3297⟩,⟨⟨Z328,(R Z6312 u92 92),Z328,Z328⟩,⟨Z1404,(R Z7704 u64 64),Z1404,Z1404⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3639⟩,⟨⟨(R Z507 u78 78),Z6506,(R Z507 u78 78),(R Z507 u78 78)⟩,(R Z1622 u93 93),(R u86 Z2770 86),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨(R u84 Z967 84),Z6944,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1962,(R Z3074 u64 64),(R (R (R (R Z5134 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6050,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z7478 u64 64),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u107 Z2270 107),Z3380⟩,⟨⟨Z350,Z6368,Z350,Z350⟩,⟨(R Z1434 u20 20),(R (R Z7758 u64 64) u92 92),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u113 Z2554 113),Z3760⟩,⟨⟨Z565,Z6572,Z565,Z565⟩,(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z2836 u120 120),Z4891⟩,⟨⟨Z1042,Z7080,Z1042,Z1042⟩,Z2012,(R Z3104 u92 92),(R (R (R (R Z5188 u14 14) u56 56) u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5588,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 Z1147 86) u88 88),Z7244,(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,(R (R Z2096 u112 112) u120 120),Z3202⟩,⟨⟨(R u65 Z221 65),Z6140,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1325,(R Z7604 u64 64),Z1325,Z1325⟩,(R u109 Z2327 109),Z3521⟩,⟨⟨Z383,Z6430,Z383,Z383⟩,Z1558,(R (R Z2653 u20 20) u56 56),Z3854⟩,⟨⟨(R Z750 u47 47),Z6656,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1837,Z2984,(R (R Z5017 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,(R Z7413 u92 92),Z1164,Z1164⟩,Z2202,Z3242⟩,⟨⟨(R u86 Z276 86),Z6216,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1354 u92 92),(R (R Z7684 u64 64) u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3579⟩,⟨⟨Z459,(R Z6466 u88 88),Z459,Z459⟩,Z1603,(R u113 Z2718 113),Z3881⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R (R Z6819 u88 88) u92 92),(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,Z1885,(R u107 Z3033 107),(R (R Z5114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6000,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R Z7443 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2236 107),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z332,Z6328,Z332,Z332⟩,⟨(R Z1410 u92 92),(R Z7726 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2525 49),Z3680⟩,⟨⟨(R Z511 u78 78),Z6524,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1626,(R Z2781 u120 120),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u84 Z972 84),(R (R Z6981 u64 64) u88 88),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1981,(R Z3078 u64 64),(R (R Z5149 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6068,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7488 u64 64),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u107 Z2277 107),Z3460⟩,⟨⟨Z354,Z6384,Z354,Z354⟩,⟨(R u29 Z1467 29),(R Z7766 u92 92),(R u29 Z1467 29),(R u29 Z1467 29)⟩,Z2575,Z3793⟩,⟨⟨(R u16 Z582 16),Z6588,(R u16 Z582 16),(R u16 Z582 16)⟩,(R Z1754 u33 33),(R u49 Z2902 49),(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R u86 Z1078 86),(R Z7135 u92 92),(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z2032,(R u45 (R u29 Z3121 29) 45),(R (R Z5192 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R Z7253 u92 92),Z1151,Z1151⟩,(R (R Z2101 u112 112) u120 120),Z3206⟩,⟨⟨(R u65 Z231 65),Z6154,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1329,(R Z7635 u88 88),Z1329,Z1329⟩,(R u48 (R u45 Z2331 45) 48),Z3546⟩,⟨⟨(R Z401 u80 80),Z6438,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1572,(R u84 Z2664 84),Z3861⟩,⟨⟨(R Z774 u80 80),Z6684,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1859,Z2991,(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5857 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1185,(R (R Z7424 u88 88) u92 92),Z1185,Z1185⟩,(R u43 Z2213 43),Z3255⟩,⟨⟨Z286,(R Z6230 u64 64),Z286,Z286⟩,⟨Z1362,(R Z7690 u92 92),Z1362,Z1362⟩,(R u49 Z2496 49),Z3591⟩,⟨⟨Z488,(R Z6480 u88 88),Z488,Z488⟩,Z1607,(R u113 Z2726 113),Z3885⟩,⟨⟨(R u86 (R u84 Z922 84) 86),(R Z6846 u92 92),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,(R u109 Z1918 109),(R u107 Z3042 107),(R (R (R (R Z5123 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6016,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),(R Z7449 u92 92),(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,(R u107 Z2241 107),Z3328⟩,⟨⟨Z336,Z6342,Z336,Z336⟩,⟨Z1417,(R Z7733 u92 92),Z1417,Z1417⟩,(R u49 Z2529 49),Z3716⟩,⟨⟨(R u107 Z545 107),(R Z6534 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u16 Z1631 16),(R Z2809 u56 56),(R (R Z4822 u56 56) u120 120)⟩,⟨⟨(R u84 Z1019 84),(R Z6999 u92 92),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1988,Z3089,(R (R Z5155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z6084,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1310,(R Z7529 u92 92),Z1310,Z1310⟩,(R (R u45 Z2312 45) u47 47),Z3489⟩,⟨⟨(R u16 Z361 16),(R Z6404 u88 88),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1471 29),(R Z7796 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2588 49),Z3800⟩,⟨⟨(R Z613 u80 80),Z6604,(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z1778 u97 97),(R u113 Z2934 113),(R (R (R (R Z4917 u14 14) u56 56) u78 78) u120 120)⟩,⟨⟨(R u86 Z1128 86),(R Z7192 u92 92),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2044,(R u109 Z3143 109),Z5248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5669,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,(R Z7277 u64 64),Z1155,Z1155⟩,(R u109 (R u107 Z2141 107) 109),Z3210⟩,⟨⟨(R u65 Z239 65),Z6182,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,(R (R Z7644 u88 88) u92 92),Z1340,Z1340⟩,(R u45 Z2337 45),Z3557⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z6445 u64 64),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u29 Z1576 29),(R Z2675 u120 120),Z3868⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z6710 u64 64),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,Z1869,Z2996,(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5964,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1189,Z7435,Z1189,Z1189⟩,(R u107 Z2227 107),Z3262⟩,⟨⟨Z300,(R Z6304 u88 88),Z300,Z300⟩,⟨Z1383,(R Z7695 u92 92),Z1383,Z1383⟩,(R u113 Z2508 113),Z3613⟩,⟨⟨Z500,(R (R Z6490 u64 64) u88 88),Z500,Z500⟩,Z1617,(R (R Z2756 u22 22) u56 56),Z4741⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6907 u92 92),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1943,Z3061,(R (R Z5128 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z6034,Z141,Z141⟩,⟨(R u29 Z1255 29),(R Z7467 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u48 (R u43 Z2247 43) 48),Z3359⟩,⟨⟨Z344,Z6350,Z344,Z344⟩,⟨Z1425,(R (R Z7747 u64 64) u92 92),Z1425,Z1425⟩,(R u113 Z2550 113),Z3739⟩,⟨⟨(R u107 Z554 107),(R Z6562 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u16 Z1639 16),Z2831,(R (R Z4864 u56 56) u120 120)⟩,⟨⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R Z7030 u64 64),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,Z1993,(R Z3100 u92 92),(R (R (R (R Z5174 u14 14) u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6097 u64 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1316,(R Z7556 u64 64),Z1316,Z1316⟩,(R u109 Z2316 109),Z3496⟩,⟨⟨Z366,Z6414,Z366,Z366⟩,⟨(R u29 Z1489 29),(R Z7829 u64 64),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u113 Z2605 113),Z3816⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6620,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R Z1782 u97 97),Z2958,Z4927⟩,⟨⟨(R u86 Z1138 86),(R Z7201 u64 64),(R u86 Z1138 86),(R u86 Z1138 86)⟩,(R u48 Z2054 48),(R Z3181 u64 64),Z5276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17871 ok17871)
