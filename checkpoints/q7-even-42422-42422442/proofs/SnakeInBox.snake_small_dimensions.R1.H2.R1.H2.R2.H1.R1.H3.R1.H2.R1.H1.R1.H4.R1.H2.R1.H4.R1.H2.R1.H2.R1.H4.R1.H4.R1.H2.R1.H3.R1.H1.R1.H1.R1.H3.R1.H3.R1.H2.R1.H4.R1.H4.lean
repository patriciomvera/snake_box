import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s31831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1008918473160097820) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939109294114947084) (lf 16376291444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 8707610890496253411364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11342585993) (lf 954870333990141982) (lf 11342585993) (lf 11342585993)) (node (lf 7449436199) (lf 9372062969021915398174) (lf 7449436199) (lf 7449436199)) (node (lf 123709085556881) (lf 747685508469276684) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389599349) (lf 7674692304856976687146) (lf 8389599349) (lf 8389599349))) (node (node (lf 10035389073414974177288) (lf 1117009268907638868) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120639529) (lf 1008918478931624012) (lf 8120639529) (lf 8120639529)) (node (lf 2040025) (lf 6272631653468280750094) (lf 2040025) (lf 2040025)) (node (lf 2056435) (lf 134155988795496) (lf 2056435) (lf 2056435))) (node (node (lf 972878684649324680) (lf 9150503874056812068880) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125907840344261) (lf 14966390792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 747687708834709540) (lf 1876163) (lf 1876163)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 13087719459) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1135043453861691420) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 81372987424776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 6936804524210208047140) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7453250302387237781643) (lf 1134999476013858856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 9150485872852442087464) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 6936714439023520940044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982748884) (lf 101167015591986) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 114909770817677) (lf 1144050657881211000) (lf 114909770817677) (lf 114909770817677)) (node (lf 16845889707) (lf 1135043457754038392) (lf 16845889707) (lf 16845889707)) (node (lf 1728715) (lf 8707709957593427836942) (lf 1728715) (lf 1728715)) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 116009483894820) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 936839992696242214) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 89620801110044) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 90169080578056) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 107763145932836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835717) (lf 136352529563768) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852236857) (lf 927841590339813420) (lf 7852236857) (lf 7852236857)) (node (lf 974871) (lf 8707664920497642422284) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 127555697705016) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 819742003263946768) (lf 14295408787) (lf 14295408787)) (node (lf 8389107741) (lf 9150512914241415659596) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1062937482922655764) (lf 6241755165) (lf 6241755165)) (lf 9408965512754617893054)) (node (node (lf 8191210140077751713934) (lf 927833887449874460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 134154579869812) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 1098976176351641650) (lf 7449944167) (lf 7449944167)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 123151745310748) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 9150503881753393463326) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395921) (lf 8781496930589865377800) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958121) (lf 7010609516003201613862) (lf 1958121) (lf 1958121))) (node (node (lf 113809185431687) (lf 1135019269370642508) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802505339063) (lf 8265096202707324796972) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 114358605185036) (lf 1777753) (lf 1777753)) (node (lf 9187586568371679461560) (lf 107764890763326) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10134659209) (lf 8264916043329066860560) (lf 10134659209) (lf 10134659209)) (node (lf 175926021685304) (lf 9150593980134220103758) (lf 175926021685304) (lf 175926021685304)) (node (lf 1826975) (lf 8560117993903508357140) (lf 1826975) (lf 1826975)) (lf 3440925)) (node (node (lf 88255274378863047984037892) (lf 112162400469020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 14966669354) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 1062957274937262148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 954876376337989660) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871749) (lf 6272523563778688778248) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 6936741473815424745508) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454313395251101828) (lf 1116999920575774750) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228177935) (lf 7527046293573482151976) (lf 4228177935) (lf 4228177935)) (node (lf 14027399313) (lf 855771899526365196) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028083) (lf 8707718980185845383210) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79724190736521) (lf 1144030864524427348) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 954876382914707534) (lf 16711622825) (lf 16711622825)) (node (lf 1007691) (lf 6936723447322287325198) (lf 1007691) (lf 1007691)) (lf 14020088513050675347548)) (node (node (lf 2080612379) (lf 9150512881256066826256) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 950373879980359692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 846766900637040676) (lf 1892547) (lf 1892547)) (lf 3162419))) (node (node (node (lf 2483101701) (lf 878288798419763216) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 819747501761691678) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 828750301493657608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 9002839860469435924516) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944059559941) (lf 1116987276527599660) (lf 15944059559941) (lf 15944059559941)) (node (lf 4094107699) (lf 9150512894450206359592) (lf 4094107699) (lf 4094107699)) (node (lf 134704470204565) (lf 8707601870102859120652) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800691) (lf 114361155321906) (lf 8523800691) (lf 8523800691))) (node (node (lf 14026940553) (lf 774698303697944592) (lf 14026940553) (lf 14026940553)) (node (lf 1126004373065187498) (lf 9150503904843137646664) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1663131) (lf 107761669537806) (lf 1663131) (lf 1663131)) (lf 9335178535360133824700)) (node (node (lf 10551960982613777399822) (lf 900806791724777500) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 122607493185586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 11141382182) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 107213926793244) (lf 13221798021) (lf 13221798021)) (node (lf 33538124898317) (lf 927841589400289310) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 6936741458422261956616) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291535) (lf 127554355527716) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891648401546) (lf 139651064447102) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4093943829) (lf 1144014372453990444) (lf 4093943829) (lf 4093943829)) (node (lf 2023641) (lf 8707691942095406694412) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466033208) (lf 7674728343549600366652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2080563219) (lf 9150296708473952649232) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 9298113888429124780108) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 6936714443421567451156) (lf 16980386013) (lf 16980386013)) (lf 3293449)) (node (node (lf 15100813457) (lf 1134999473395925020) (lf 15100813457) (lf 15100813457)) (node (lf 114912455598217) (lf 950352990869733412) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1062950677867495480) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 9740205138888510980100) (lf 136352529055772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12684992677) (lf 8265069173412979130398) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 8707745983091911983112) (lf 14027448525) (lf 14027448525)) (node (lf 1941713) (lf 104464745218086) (lf 1941713) (lf 1941713))) (node (node (lf 711647915559436422) (lf 1144026468625399884) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015642841239) (lf 9298167914032467279916) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 130851279847436) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 8707800059272789360708) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416376969) (lf 918834389206007824) (lf 12416376969) (lf 12416376969)) (node (lf 21475328056) (lf 9372062995410194464846) (lf 21475328056) (lf 21475328056)) (node (lf 1585320401457348688) (lf 7674692292762348781588) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007)) (node (node (lf 1026915284316102818) (lf 136351656640540) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893197963) (lf 14966784056) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 13959954512) (lf 136904835915977) (lf 136904835915977)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 1144027563506122780) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 8707493781512778776584) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 8707628904894762926116) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 1360147564766478350) (lf 9150359772062875484200) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1745107) (lf 1062937482385784844) (lf 1745107) (lf 1745107)) (node (lf 139104933028053) (lf 114360618450986) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956873) (lf 1135030259721961507) (lf 9731956873) (lf 9731956873)) (node (lf 12819341467) (lf 1144027567264612430) (lf 12819341467) (lf 12819341467)) (node (lf 1827037) (lf 7231889366900686536718) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276)) (node (node (lf 1302683) (lf 9150539902853831098384) (lf 1302683) (lf 1302683)) (node (lf 8412634141899923931268) (lf 122606285078542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1062939682751217700) (lf 1925283) (lf 1925283)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 918841536031588368) (lf 4630618117) (lf 4630618117)) (node (lf 15637749897) (lf 9371702681051725103134) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465414) (lf 1044923083607834632) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 8707709969688055742500) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 109964250497096) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094058533) (lf 9150593959243499175976) (lf 4094058533) (lf 4094058533)) (node (lf 9002984002601856041108) (lf 6567806579146423091212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 7010609525898806263864) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 927820693310242832) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372394033306) (lf 9150539933640156676168) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 88521357615247) (lf 1008893184392282140) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 122608164274236) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 882798996190953514) (lf 15638241477) (lf 15638241477)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 109964249595932) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 1135007172259708958) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 8560090965708674318344) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 130852890460196) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080514063) (lf 1144024267454660680) (lf 2080514063) (lf 2080514063)) (node (lf 11363716799950966112292) (lf 9298059827641410191404) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1728663) (lf 8707709956493916209164) (lf 1728663) (lf 1728663)) (node (lf 136905775554745) (lf 8560226102284798001212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237127) (lf 819747500822167568) (lf 1237127) (lf 1237127)) (node (lf 8523341855) (lf 9371954907919625748556) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 8560036929110215540756) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326221)) (node (node (lf 352291) (lf 918828887084204060) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 1004417077119418404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 882808891795603516) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 9740205152083120300036) (lf 139651063988252) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906349229) (lf 8265096195010743402526) (lf 15906349229) (lf 15906349229)) (node (lf 114912858284177) (lf 127552476479496) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846332147) (lf 129753513033766) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394321764486) (lf 1008919579315667022) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 738678309348737038) (lf 14564368585) (lf 14564368585)) (node (lf 8523833451) (lf 130855037943876) (lf 8523833451) (lf 8523833451))) (node (node (lf 14563844233) (lf 1135007171320184848) (lf 14563844233) (lf 14563844233)) (node (lf 1630403) (lf 9298276022413756923988) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 104463537258516) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522847)) (node (node (lf 1368103) (lf 927851479636181020) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 14161510460) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 1099008062188847212) (lf 15638241481) (lf 15638241481)) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 1144030862041055260) (lf 11342766245) (lf 11342766245)) (node (lf 130306960629957) (lf 78074452492296) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 6936777502612443775012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 954870334661230632) (lf 11476787339) (lf 11476787339)) (node (lf 1384593) (lf 1008906383364194344) (lf 1384593) (lf 1384593)) (node (lf 1744981) (lf 6125057699778824273932) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 130853293113386) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 1144037463741677664) (lf 88520417976457) (lf 88520417976457)) (node (lf 12684976283) (lf 1144030865799495764) (lf 12684976283) (lf 12684976283)) (node (lf 1810587) (lf 101164599672846) (lf 1810587) (lf 1810587)) (lf 139104664527069)) (node (node (lf 10478164980977407000588) (lf 9298167898639304491024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 116009215361044) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 765703206855852070) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 1116999919636250640) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 7600833264370896437278) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 6272631650169745866760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 8707718976887310499876) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 116561320263764) (lf 112711552835723) (lf 112711552835723)) (node (lf 7852154917) (lf 9372062974519473537064) (lf 7852154917) (lf 7852154917)) (node (lf 729111) (lf 7674611223571009454092) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 8560145035292481929272) (lf 17114783975) (lf 17114783975))) (node (node (lf 1946329107) (lf 1134986279256293392) (lf 1946329107) (lf 1946329107)) (node (lf 1024061) (lf 9371954905720602493000) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 765699907515662356) (lf 6241820749) (lf 6241820749)) (lf 1148555360443678942)) (node (node (lf 8191075032088930599054) (lf 774711497837576220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877768) (lf 122609506451536) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 11409817642) (lf 15906676901) (lf 15906676901)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 116559171977244) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 9150485867354883948574) (lf 11611234469) (lf 11611234469)) (node (lf 44535523123217) (lf 7231970428395444469768) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960233) (lf 8560090982201348735014) (lf 16040960233) (lf 16040960233))) (node (node (lf 5301854223) (lf 954875284275494988) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957927) (lf 9298077842039919706156) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 7674728317161321299980) (lf 2023623) (lf 2023623)) (node (lf 136904835801273) (lf 127555966140476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671546503) (lf 7379472327789397770256) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 8265096221399022469198) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 6936777493816350752788) (lf 778271) (lf 778271)) (lf 3490065)) (node (node (lf 1400995) (lf 1116987273641295900) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 1004406082405629994) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1098981673909780540) (lf 1908841) (lf 1908841)) (lf 3473761))) (node (node (node (lf 110512261111943) (lf 900827138461597726) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304812884109) (lf 9150593953745941037086) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085556937) (lf 78074720927756) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 97867943788586) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 1008922871206674467) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 1117002670965456968) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 1062937482520002574) (lf 16711950553) (lf 16711950553)) (node (lf 2072827) (lf 129756331606096) (lf 2072827) (lf 2072827))) (node (node (lf 14564139169) (lf 9150485859658302554128) (lf 14564139169) (lf 14564139169)) (node (lf 97926681079912863791333380) (lf 9372063005305799114848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 127553281785876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 819747502366670982) (lf 1135017065582231580) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 59928551661581) (lf 15570985064) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 6272640672762163413028) (lf 128108474212521) (lf 128108474212521)) (lf 3408249))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117004865827602460) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114897932) (lf 16376389748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150634525732254580904) (lf 91270471270436) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490069641) (lf 1008895937332641822) (lf 13490069641) (lf 13490069641)) (node (lf 4228210703) (lf 9372080983420424912926) (lf 4228210703) (lf 4228210703)) (node (lf 14027432081) (lf 765699906978791436) (lf 14027432081) (lf 14027432081)) (node (lf 8121131109) (lf 8560136020396645777450) (lf 8121131109) (lf 8121131109))) (node (node (lf 1225023080250851340) (lf 1135023662652096547) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12416639145) (lf 1117004869988712524) (lf 12416639145) (lf 12416639145)) (node (lf 761931) (lf 6936714440123032567822) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 130857722298476) (lf 2056427) (lf 2056427))) (node (node (lf 972878685320429704) (lf 9371864802941729341456) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 112713432342661) (lf 116009215295500) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 765702107344224292) (lf 1876131) (lf 1876131)) (lf 3457325))) (node (node (node (lf 1089541) (lf 139651063988259) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1144050653250650140) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 738678308946083848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 7010591500505180471332) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 1135014319756378152) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 7822338313941447966760) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 7010501415318493364236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 9002857882564526833714) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1144052856904466556) (lf 14026940557) (lf 14026940557)) (node (lf 12013887643) (lf 1144050657008795768) (lf 12013887643) (lf 12013887643)) (node (lf 2056403) (lf 103363622961166) (lf 2056403) (lf 2056403)) (lf 1139548161054703804)) (node (node (lf 17044242358287) (lf 756691601501437980) (lf 17044242358287) (lf 17044242358287)) (node (lf 15503843527) (lf 122606553661476) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1044926383753330726) (lf 7852630117) (lf 7852630117)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 107212987154460) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 9371720695450234617886) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 6567788562548890320904) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 8707800041680603316260) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774698310208405636) (lf 138550680248444) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3825508373) (lf 1008906383632629804) (lf 3825508373) (lf 3825508373)) (node (lf 1777875) (lf 9002812825677532119052) (lf 1777875) (lf 1777875)) (node (lf 66528306077753) (lf 129754720993336) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295408773) (lf 7379409277394614468624) (lf 14295408773) (lf 14295408773)) (node (lf 68723570745373) (lf 9371873843126332932172) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389369885) (lf 10738630676) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 10805829777) (lf 954855485616750620) (lf 10805829777) (lf 10805829777)) (node (lf 128106595147913) (lf 134155385176180) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 11946688562) (lf 7047274535) (lf 7047274535)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 123158389325852) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 9298077834343338311710) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 103363220307976) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958097) (lf 8560136018197622521894) (lf 1958097) (lf 1958097))) (node (node (lf 113810124972175) (lf 1144026463994478627) (lf 113810124972175) (lf 113810124972175)) (node (lf 101717107859607) (lf 9298113870836938735660) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 8707908114877520871436) (lf 6510288981) (lf 6510288981)) (node (lf 1121531562716496056) (lf 114361960628286) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416376981) (lf 9150359758868735950864) (lf 12416376981) (lf 12416376981)) (node (lf 175926021685304) (lf 9298167932724164952142) (lf 175926021685304) (lf 175926021685304)) (node (lf 1843297) (lf 9002839851673342902292) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 125905692598437) (lf 113261912113180) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 14161428530) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 13154648132) (lf 16712016103) (lf 16712016103)) (lf 3309923)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 1008919572671741980) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 6936606350433440595976) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 7010528450110397169700) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 7449600039) (lf 7600833269868454576168) (lf 7449600039) (lf 7449600039)) (node (lf 15101206673) (lf 882793497290637324) (lf 15101206673) (lf 15101206673)) (node (lf 136905641320661) (lf 8560172049193664806954) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88520417992845) (lf 1144030866671910996) (lf 88520417992845) (lf 88520417992845)) (node (lf 136351858475176) (lf 1008919578443251790) (lf 136351858475176) (lf 136351858475176)) (node (lf 614427) (lf 7231871352502177021966) (lf 614427) (lf 614427)) (lf 14020088513050675347516)) (node (node (lf 1946378259) (lf 9298086833846011674640) (lf 1946378259) (lf 1946378259)) (node (lf 117111747289221) (lf 1004417075508805644) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 855774099891798052) (lf 1892515) (lf 1892515)) (lf 3391797))) (node (node (node (lf 4630585349) (lf 100066498052112) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 846764700003172360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 101166076067876) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957921293) (lf 1135001675037114412) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825623077) (lf 8265096200508301541416) (lf 3825623077) (lf 3825623077)) (node (lf 9003002018649834406084) (lf 9002749775282748817420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 9003074055346641010738) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 100065222033424) (lf 14027071633) (lf 14027071633)) (node (lf 1126004373065187482) (lf 7822347338732888768584) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056347) (lf 8560226076996030562318) (lf 2056347) (lf 2056347)) (lf 1139544861982818492)) (node (node (lf 10551960982613777367054) (lf 918821190502694940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 116010826072120) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 801734202898137130) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 12215148572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59927477723179) (lf 954863187164561438) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 7231889363602151653384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 8781713118765142343716) (lf 8523735119) (lf 8523735119))) (node (node (lf 918828891447050372) (lf 918844288233209928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852236837) (lf 7527172396562072010796) (lf 7852236837) (lf 7852236837)) (node (lf 1777815) (lf 101164465455116) (lf 1777815) (lf 1777815)) (node (lf 13872496543862660726840) (lf 8560172059089269456956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2080563207) (lf 9297870661063897497616) (lf 2080563207) (lf 2080563207)) (node (lf 516127) (lf 9371900864724097204300) (lf 516127) (lf 516127)) (node (lf 14832804045) (lf 9002749779680795328532) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 123156108132496) (lf 1144006672784883740) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 950362886474530852) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1098979474886524984) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 79791760605864921497911300) (lf 138549404860444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 9150512888952648220702) (lf 11611185293) (lf 11611185293)) (node (lf 114912858316945) (lf 107761266884616) (lf 114912858316945) (lf 114912858316945)) (node (lf 1908945) (lf 107763280150566) (lf 1908945) (lf 1908945))) (node (node (lf 7600770206283894702214) (lf 954876381639639118) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 135802505322675) (lf 9371954890327439704108) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120967257) (lf 134149814779916) (lf 8120967257) (lf 8120967257)) (node (lf 8389615731) (lf 114362363281476) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805747849) (lf 954863186225037328) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8707709960891962720276) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159)) (node (node (lf 8412490009117514285188) (lf 138550679928860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772246155) (lf 950363987596787772) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915945) (lf 1062977066146562152) (lf 136904835915945) (lf 136904835915945)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 1008922871206674460) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 76974940848136) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 774711505823563816) (lf 10403029131) (lf 10403029131)) (node (lf 11611218065) (lf 9297933724652820332584) (lf 11611218065) (lf 11611218065)) (node (lf 1728707) (lf 1071944681640542220) (lf 1728707) (lf 1728707)) (node (lf 136905641205973) (lf 8707908131370195288106) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10805715087) (lf 1135030259721961539) (lf 10805715087) (lf 10805715087)) (node (lf 12685041835) (lf 1008922876978135124) (lf 12685041835) (lf 12685041835)) (node (lf 1810643) (lf 8707628892800135020558) (lf 1810643) (lf 1810643)) (lf 14020088509751603462204)) (node (node (lf 1269907) (lf 9298113855443775946768) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 1071979316391034894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1071946882005975076) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 1008895936393117712) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 819749700784979998) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 1062937482117349384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 9002857874867945439268) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 112162401181772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094058517) (lf 9298167911833444024360) (lf 4094058517) (lf 4094058517)) (node (lf 9003002017000365523092) (lf 6789167508031340363788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 8560136028093227171896) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 954842291477118992) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 9298113886230101524552) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 134149948997646) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 105014166282395) (lf 1116979577059786780) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874249) (lf 122608298491966) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1044928582776586282) (lf 15638241445) (lf 15638241445)) (lf 3457353))) (node (node (node (lf 9597689991) (lf 112163272884252) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1144014371514466334) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 97865662087176) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 134151425392676) (lf 16040911055) (lf 16040911055))) (node (node (lf 43432789811215) (lf 1144024269602144328) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966112276) (lf 9371846803936382615596) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1827015) (lf 103363488743436) (lf 1827015) (lf 1827015)) (node (lf 136905775456441) (lf 8707800054874742849596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1499287) (lf 7822176171160722800656) (lf 1499287) (lf 1499287)) (node (lf 12819292319) (lf 9298276018015710412876) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 9002776801278559600660) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 417827) (lf 927836086473162780) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 1062965521542905892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 936852087324147772) (lf 16577781927) (lf 16577781927)) (lf 3375457))) (node (node (node (lf 9731907719) (lf 878296495940796446) (lf 9731907719) (lf 9731907719)) (node (lf 15906218125) (lf 9150539910550412492830) (lf 15906218125) (lf 15906218125)) (node (lf 15101206735) (lf 129751499767816) (lf 15101206735) (lf 15101206735)) (node (lf 16443662515) (lf 134151559610406) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394254614662) (lf 1117005970372755534) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9076626847213796245654) (lf 927851486615552072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 747685508603494414) (lf 16711885013) (lf 16711885013)) (node (lf 17114833147) (lf 134153572876356) (lf 17114833147) (lf 17114833147))) (node (node (lf 14564139157) (lf 1144014370574942224) (lf 14564139157) (lf 14564139157)) (node (lf 1663171) (lf 9372062998708729348180) (lf 1663171) (lf 1663171)) (node (lf 1013431976714764448) (lf 9002893894868871446548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178789)) (node (node (lf 10847144904496058220550) (lf 954873077803057180) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 14966816828) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 15839002732) (lf 15638241449) (lf 15638241449)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 1117015860944044060) (lf 11342766217) (lf 11342766217)) (node (lf 121509793800333) (lf 720657313366704136) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8707664933691781955620) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 1008898681950502947) (lf 13624270987) (lf 13624270987)) (node (lf 11544101008) (lf 1116992774421282856) (lf 11544101008) (lf 11544101008)) (node (lf 64327135043605) (lf 6272631652368769122316) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 134151828045866) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9731940489) (lf 1135043456478969976) (lf 9731940489) (lf 9731940489)) (node (lf 16845873323) (lf 1117015865104990304) (lf 16845873323) (lf 16845873323)) (node (lf 1827019) (lf 7010609502809062080526) (lf 1827019) (lf 1827019)) (lf 139104664527037)) (node (node (lf 10478164998020038606868) (lf 9371954874934276915216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 6912860231) (lf 122606285127700) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 801732003874881574) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 1135014318145765392) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 7822194193255813709854) (lf 15772000427) (lf 15772000427)) (node (lf 114912858267791) (lf 6936714436824497684488) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590605) (lf 104464611000356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743109) (lf 123157517459552) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852154901) (lf 9372080988917983051816) (lf 7852154901) (lf 7852154901)) (node (lf 778263) (lf 8560054939110678544396) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 104465953177656) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946329093) (lf 1143993478645252112) (lf 1946329093) (lf 1946329093)) (node (lf 4094009373) (lf 9372062992111659581512) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 846764700808478740) (lf 8389369941) (lf 8389369941)) (lf 1148555360443547838)) (node (node (lf 8191210140627843104918) (lf 100066832744476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 127558315409512) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 846774597218435122) (lf 16443547845) (lf 16443547845)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 116561319460892) (lf 11208351879) (lf 11208351879)) (node (lf 12684992683) (lf 9298059819944828796958) (lf 12684992683) (lf 12684992683)) (node (lf 53331750412305) (lf 7674692286165279014920) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960209) (lf 6936804525309719674918) (lf 16040960209) (lf 16040960209))) (node (node (lf 87420906365067) (lf 1008918477656555596) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957911) (lf 9371864818334892130348) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 107761535320076) (lf 1630359) (lf 1630359)) (node (lf 1121531563521933528) (lf 129754989428796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12282224791) (lf 7527046280379342618640) (lf 12282224791) (lf 12282224791)) (node (lf 139650796011678) (lf 9150539936938691559502) (lf 139650796011678) (lf 139650796011678)) (node (lf 1843423) (lf 9002812830075578630164) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 1466531) (lf 1135001672419213340) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 1062965521945559082) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 12617777212) (lf 66527500509225) (lf 66527500509225)) (lf 3490145))) (node (node (node (lf 9731907717) (lf 918841536971112478) (lf 9731907717) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 9298167906335885885470) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 9002677717688710758412) (lf 14027432137) (lf 14027432137)) (node (lf 8121131123) (lf 8707691958588081111082) (lf 8121131123) (lf 8121131123))) (node (node (lf 44531361898505) (lf 1008922875703066708) (lf 44531361898505) (lf 44531361898505)) (node (lf 466985) (lf 1135017069474971720) (lf 466985) (lf 466985)) (node (lf 1843417) (lf 1071944681774759950) (lf 1843417) (lf 1843417)) (node (lf 17114816755) (lf 130855843250256) (lf 17114816755) (lf 17114816755))) (node (node (lf 828750302433935496) (lf 9371846788543219826704) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 97926681115941660810297348) (lf 9372081019704308629600) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 9003074038853966594068) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 1035927981128999074) (lf 1144024264971190300) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947140) (lf 15571083368) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016073) (lf 6789149506826970382372) (lf 16712016073) (lf 16712016073)) (lf 3424633))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1135019264605519900) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724082885) (lf 720652915320127496) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449976939) (lf 6567806592340562624548) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261177481) (lf 1008913529518686238) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449600043) (lf 819749701456068648) (lf 7449600043) (lf 7449600043)) (node (lf 15101206729) (lf 828750301762093068) (lf 15101206729) (lf 15101206729)) (node (lf 8121131093) (lf 8707709972986590625834) (lf 8121131093) (lf 8121131093))) (node (node (lf 1225023080250851336) (lf 1135023662652096579) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 136901614297257) (lf 1135019268498227276) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007709) (lf 8707601871202370748430) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 134156257230956) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320413320) (lf 7822347307946563190800) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377215173) (lf 122606285062156) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 801730904363253796) (lf 1925351) (lf 1925351)) (lf 3359023))) (node (node (node (lf 872488965) (lf 89619861569552) (lf 872488965) (lf 872488965)) (node (lf 11342749833) (lf 1144052852273938460) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 747685508200841224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 8707691955289546227748) (lf 15906726093) (lf 15906726093))) (node (node (lf 15944059559947) (lf 1008900885470511148) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308920467) (lf 8265060171711282511912) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 7674584201973245181964) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 103366038880306) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 711647907975233552) (lf 10805715081) (lf 10805715081)) (node (lf 16845791403) (lf 1144052856032051324) (lf 16845791403) (lf 16845791403)) (node (lf 1728667) (lf 104463134605326) (lf 1728667) (lf 1728667)) (lf 1139548161054572732)) (node (node (lf 10551960965571011592206) (lf 774706000279355420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 122606687879206) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1062940782262845478) (lf 7315693637) (lf 7315693637)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 92369915805724) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 900819991636017182) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 7010510420318724866056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 114360215797796) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 138551552819324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852204069) (lf 1116992774689718316) (lf 7852204069) (lf 7852204069)) (node (lf 1827033) (lf 97865930522636) (lf 1827033) (lf 1827033)) (node (lf 13872496543863466164312) (lf 134152767569976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 116558232961156) (lf 7526983229984559317008) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091053) (lf 8265096220299510841420) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 6567779561946705330196) (lf 15101305045) (lf 15101305045)) (lf 3326211)) (node (node (lf 15100813471) (lf 1008898681950502940) (lf 15100813471) (lf 15100813471)) (node (lf 119311039013061) (lf 1728672) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 846777895753318456) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 1122313) (lf 136347495194652) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 9371864810638310735902) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858317001) (lf 8560145008904202862600) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906709713) (lf 103365233573926) (lf 15906709713) (lf 15906709713))) (node (node (lf 113810124955787) (lf 1144026466477916236) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802102669479) (lf 9371900847131911159852) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385289) (lf 127552744914956) (lf 5973385289) (lf 5973385289)) (node (lf 1121530463204868280) (lf 127556100358206) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10805764233) (lf 9297933711458680799248) (lf 10805764233) (lf 10805764233)) (node (lf 21475344444) (lf 9371954909019137376334) (lf 21475344444) (lf 21475344444)) (node (lf 12986944728738600517712) (lf 101165002326036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077)) (node (node (lf 125905692565637) (lf 116560447045660) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980235) (lf 14966734898) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 1044949473497514064) (lf 15638257865) (lf 15638257865)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 1117005965339246620) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871693) (lf 7231754255613330292744) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 7674611236765148987428) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 1135014319085289502) (lf 1006739467) (lf 1006739467)) (node (lf 7449403407) (lf 7822194198753371848744) (lf 7449403407) (lf 7449403407)) (node (lf 8265082710607389065360) (lf 936836692819181580) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 139104664576213) (lf 107763548586026) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956877) (lf 1117015863829921888) (lf 9731956877) (lf 9731956877)) (node (lf 12819341491) (lf 1117005969500340302) (lf 12819341491) (lf 12819341491)) (node (lf 1007643) (lf 91268994875406) (lf 1007643) (lf 1007643)) (lf 14020088513050675216444)) (node (node (lf 10671579283) (lf 9371873810140984098832) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 14161117196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 936838893184614436) (lf 1990891) (lf 1990891)) (lf 3424565))) (node (node (node (lf 1409392645) (lf 107214598701072) (lf 1409392645) (lf 1409392645)) (node (lf 12416524425) (lf 8264898036627138740254) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 855771899257929736) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 7674692301558441803812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143965709) (lf 1144008874291871788) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825623061) (lf 9298113868637915480104) (lf 3825623061) (lf 3825623061)) (node (lf 8117540287063797563540) (lf 90169349013516) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 129754318340146) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674566190327676371080) (lf 900799095143366672) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004373065121946) (lf 9150512912042392404040) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 9224371956932425629850) (lf 114358739402766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 86441664369572064459407374) (lf 927828389891653660) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874309) (lf 122607895838776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 828755800662409258) (lf 15906709733) (lf 15906709733)) (lf 3375433))) (node (node (node (lf 1105927) (lf 13087719452) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 1008906382693105694) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 8707628889501600137224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 9003074047650059616292) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891648401540) (lf 927851487487967304) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852236821) (lf 7600959372857044434988) (lf 7852236821) (lf 7852236821)) (node (lf 1728711) (lf 7674692288364302270476) (lf 1728711) (lf 1728711)) (node (lf 13872496542763149099064) (lf 8707746011679214305340) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1237139) (lf 9371657637358869921808) (lf 1237139) (lf 1237139)) (node (lf 1040447) (lf 9150593979034708475980) (lf 1040447) (lf 1040447)) (node (lf 16980353237) (lf 90169885884436) (lf 16980353237) (lf 16980353237)) (lf 3178765)) (node (node (lf 303139) (lf 100067101212700) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 1004406082002976804) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 12349341752) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 9740205152082650513412) (lf 138551552344092) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906218149) (lf 9298086841542593069086) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573321) (lf 8707800026287440527368) (lf 123709085573321) (lf 123709085573321)) (node (lf 130857723298000) (lf 114360350015526) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 927820697673220230) (lf 954876383787122766) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7010591510958326464662) (lf 9298276000423524368428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 720657313769357326) (lf 8120901705) (lf 8120901705)) (node (lf 8389615723) (lf 8707908145663846449220) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416458901) (lf 1008906381753581584) (lf 12416458901) (lf 12416458901)) (node (lf 565315) (lf 9298167936022699835476) (lf 565315) (lf 565315)) (node (lf 123709622460577) (lf 9002857866071852417044) (lf 123709622460577) (lf 123709622460577)) (lf 3473695)) (node (node (lf 1026913085091496068) (lf 139650191573020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634004080183119200394) (lf 1062965523153518652) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 1099005863165591656) (lf 128108608430249) (lf 128108608430249)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 1117009263874179100) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301325) (lf 720654014831771656) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846250155) (lf 93469494558756) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 878296496611885096) (lf 11476770955) (lf 11476770955)) (node (lf 1417385) (lf 9371720700947792756776) (lf 1417385) (lf 1417385)) (node (lf 1990867) (lf 1098966279404814348) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 127554758180906) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114909770817679) (lf 1135030264486920288) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685041819) (lf 1117009268035223636) (lf 12685041819) (lf 12685041819)) (node (lf 1810635) (lf 93468018163726) (lf 1810635) (lf 1810635)) (lf 139105067245757)) (node (node (lf 1269899) (lf 9371900831738748370960) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 14161133582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1098968479770247204) (lf 1990819) (lf 1990819)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1098966279136378888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 103365099356196) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136196747268) (lf 112163273752652) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7852236851) (lf 9371954888128416448552) (lf 7852236851) (lf 7852236851)) (node (lf 729159) (lf 6936741460621285212172) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 9002857885863061717048) (lf 17114783987) (lf 17114783987))) (node (node (lf 7748434236364146507923) (lf 1008885487810871312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499757) (lf 9371900862525073948744) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 738678309751390228) (lf 8389402717) (lf 8389402717)) (lf 14093884494345342271550)) (node (node (lf 88521357582479) (lf 1134993975837704220) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485877828) (lf 116011631378500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1062942981286101034) (lf 16443613413) (lf 16443613413)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 113260637044764) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 7822320294045380313118) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523155985) (lf 6936804508817045258248) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 6936741474914936373286) (lf 17114718415) (lf 17114718415))) (node (node (lf 5301739535) (lf 927853686511222860) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950965997588) (lf 7600977387255553949740) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 2023647) (lf 8707718963693170966540) (lf 2023647) (lf 2023647)) (node (lf 136905641238745) (lf 114361826410556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671546515) (lf 9371702673355143708688) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 778319) (lf 93468420816916) (lf 778319) (lf 778319)) (lf 3408145)) (node (node (lf 1351843) (lf 954857684640038940) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 14161313828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1044938478381236284) (lf 15503777959) (lf 15503777959)) (lf 3408225))) (node (node (node (lf 11342520455) (lf 100066498166814) (lf 11342520455) (lf 11342520455)) (node (lf 103915460010125) (lf 9298113863140357341214) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573265) (lf 134149546344456) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 8707664936990316838954) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1135020368882270286) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 954873084379824200) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 801728704132038670) (lf 1777877) (lf 1777877)) (node (lf 16980599027) (lf 8707908152260916215888) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458889) (lf 7527172381168909221904) (lf 12416458889) (lf 12416458889)) (node (lf 1613893) (lf 9372081013107238862932) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 107762072190996) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227941)) (node (node (lf 100616656707719) (lf 1008916274136809500) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625501773) (lf 14161526846) (lf 59929625501773) (lf 59929625501773)) (node (lf 136904835899593) (lf 15973220462) (lf 136904835899593) (lf 136904835899593)) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 1135030259721961500) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 6124985639985762959368) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 9002812838871671652388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476885643) (lf 1008898681950724136) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1144014372185554984) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 6567779557548658819084) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1117027414004498644) (lf 6936804531906789441586) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 114908697043081) (lf 1135043458626453624) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819259563) (lf 1135030263614505056) (lf 12819259563) (lf 12819259563)) (node (lf 2056415) (lf 7231970431693979353102) (lf 2056415) (lf 2056415)) (lf 139104664395965)) (node (node (lf 10478164998020038606860) (lf 9298275985030361579536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13893181639) (lf 14161182740) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 828753601639153702) (lf 7852597349) (lf 7852597349)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 1144003925214478352) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 8264916051025648255006) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967695) (lf 7010501413119470108680) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 8560172045895129923620) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787525) (lf 123158390030432) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094107685) (lf 900819992575541292) (lf 4094107685) (lf 4094107685)) (node (lf 974919) (lf 8707628891700623392780) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 107764488110136) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 6198817656675055681552) (lf 5704491029) (lf 5704491029)) (node (lf 8389107757) (lf 9372081006510169096264) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 855771900063236116) (lf 6241820701) (lf 6241820701)) (lf 1148555359906676926)) (node (node (lf 8191210140627843104910) (lf 900812289282998300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 129756533358700) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1044932980823097394) (lf 16443547813) (lf 16443547813)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 123151745048604) (lf 13355835527) (lf 13355835527)) (node (lf 11611234445) (lf 9371846796239801221150) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395977) (lf 8560136001704948105224) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 7010591501604692099110) (lf 1958125) (lf 1958125))) (node (node (lf 113809185431691) (lf 1117004868713644108) (lf 113809185431691) (lf 113809185431691)) (node (lf 135802102669491) (lf 8265069181109560524844) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023575) (lf 8560226075896518934540) (lf 2023575) (lf 2023575)) (node (lf 1121531563521933496) (lf 130854501072956) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159239) (lf 7600833256674315042832) (lf 12282159239) (lf 12282159239)) (node (lf 4228358201) (lf 9298113889528636407886) (lf 4228358201) (lf 4228358201)) (node (lf 1827023) (lf 97866467393556) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 1351717) (lf 1144008871808172060) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1062972119015325738) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 12751994942) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3514795))) (node (node (node (lf 11342520453) (lf 927848736225869854) (lf 11342520453) (lf 11342520453)) (node (lf 4228210727) (lf 9371954882630858309662) (lf 4228210727) (lf 4228210727)) (node (lf 114912724066449) (lf 81373255860236) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415253) (lf 101166478721066) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 1008922871206674499) (lf 44531361882121) (lf 44531361882121)) (node (lf 991289) (lf 1144024268729729096) (lf 991289) (lf 991289)) (node (lf 16711885001) (lf 10738581518) (lf 16711885001) (lf 16711885001)) (node (lf 17114816747) (lf 134154378182736) (lf 17114816747) (lf 17114816747))) (node (node (lf 972865490509791368) (lf 7822338300747308433424) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 97926681115943859833552900) (lf 9372081032898448162936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 129752305074196) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 1035920284480454790) (lf 927853678659469340) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344237589254090412032012) (lf 15839518828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016041) (lf 6936723459416915230756) (lf 16712016041) (lf 16712016041)) (lf 3449251))))) (node (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1144026463994478620) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 6051162634893771505672) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 6789167521225479897124) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490266249) (lf 1116982328389730334) (lf 13490266249) (lf 13490266249)) (node (lf 7449436175) (lf 7379472340983537303592) (lf 7449436175) (lf 7449436175)) (node (lf 123709085524113) (lf 846764700271607820) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 103365502009386) (lf 8389566549) (lf 8389566549))) (node (node (lf 1225023080250834952) (lf 1135023667417153620) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16711622839) (lf 1144026467752984652) (lf 16711622839) (lf 16711622839)) (node (lf 761883) (lf 90169483231246) (lf 761883) (lf 761883)) (node (lf 68727329366077) (lf 134156391448686) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 8265069165716397735952) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 846753701330124812) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 828752502127525924) (lf 1990887) (lf 1990887)) (lf 3522863))) (node (node (node (lf 1409359877) (lf 107212047613968) (lf 1409359877) (lf 1409359877)) (node (lf 15637749925) (lf 6346436652957855711262) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 765699906710355976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 8781478931584518651940) (lf 15906726061) (lf 15906726061))) (node (node (lf 42333143932939) (lf 1008913530458210348) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089971177395601554) (lf 7822347321140702724136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 8560027917512914272268) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147495) (lf 9002893911361545863218) (lf 8121147495) (lf 8121147495))) (node (node (lf 114909770817673) (lf 756683904920027152) (lf 114909770817673) (lf 114909770817673)) (node (lf 855787295240175770) (lf 7822338331533634011208) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056395) (lf 7674728318260832927758) (lf 2056395) (lf 2056395)) (lf 1139548160517701820)) (node (node (lf 10551960982613777399830) (lf 100066161573916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503777927) (lf 116010423418930) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 1098969579281874982) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 94568939094044) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964965) (lf 918834390145531934) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 91268592222216) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438324303) (lf 8707908128071660404772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046280383705464964) (lf 139650191876222) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852204053) (lf 1135007173199233068) (lf 7852204053) (lf 7852204053)) (node (lf 1777863) (lf 6936804511016068513804) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164280) (lf 104466221613116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 7822131135164449013776) (lf 1237015) (lf 1237015)) (node (lf 16912982188) (lf 9150539935839179931724) (lf 16912982188) (lf 16912982188)) (node (lf 15101305037) (lf 6789140490831622602772) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 123705863954577) (lf 1116985074618007580) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035269) (lf 1826976) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1044936279357980728) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 136350381572124) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 7822347315643144585246) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 104462731952136) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941737) (lf 8560145025396877279270) (lf 1941737) (lf 1941737))) (node (node (lf 113810124955783) (lf 1144026463994478659) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642841255) (lf 9150593961442522431532) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 129751768203276) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 134153170223166) (lf 2056315) (lf 2056315))) (node (node (lf 12416458903) (lf 9371720687753653223440) (lf 12416458903) (lf 12416458903)) (node (lf 21475344440) (lf 9298276019115222040654) (lf 21475344440) (lf 21475344440)) (node (lf 1585320401457348696) (lf 7231970434992514236436) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522845)) (node (node (lf 774711505958748292) (lf 123157516910620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15772278987) (lf 950363987328352312) (lf 15772278987) (lf 15772278987)) (node (lf 15638257833) (lf 1062963872007028816) (lf 15638257833) (lf 15638257833)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1135020364117164060) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 7674476113383164837896) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846282987) (lf 8560054952304818077732) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 1144003926154002462) (lf 2885787659) (lf 2885787659)) (node (lf 1360147564766511118) (lf 8264916056523206393896) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 696403) (lf 1044923083876270092) (lf 696403) (lf 696403)) (node (lf 139104933028069) (lf 8707800044979138199594) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88520417992841) (lf 1117015865977405536) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819341483) (lf 1135020368009855054) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608356753915930) (lf 6936741461720796839950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088513050138345532)) (node (node (lf 10671579275) (lf 8265096187314162008080) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 14966423564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1044925284241702948) (lf 1925315) (lf 1925315)) (lf 3506485))) (node (node (node (lf 2483134469) (lf 900827137522073616) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 9297915704756752678942) (lf 15637881001) (lf 15637881001)) (node (lf 61028331806735) (lf 936836692550746120) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 8560136017098110894116) (lf 16980484325) (lf 16980484325))) (node (node (lf 42334217707533) (lf 109963377926216) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852204083) (lf 9371900844932887904296) (lf 7852204083) (lf 7852204083)) (node (lf 9003002018649834406036) (lf 91268860657676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114800375) (lf 134152364916786) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 918813493921284112) (lf 10403094675) (lf 10403094675)) (node (lf 1126003272882405530) (lf 8265096218100487585864) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810525) (lf 129751902421006) (lf 1810525) (lf 1810525)) (lf 14093884496544902529118)) (node (node (lf 88521357615255) (lf 954849988058529820) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535120437257) (lf 116011094507580) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 846770199171924010) (lf 16443580645) (lf 16443580645)) (lf 3408201))) (node (node (node (lf 1006706695) (lf 109962102112284) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 1116992773750194206) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 93467615510536) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 129753378816036) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 1117002671837872200) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8265042159511796252716) (lf 7852040213) (lf 7852040213)) (node (lf 2023635) (lf 8560136003903971360780) (lf 2023635) (lf 2023635)) (node (lf 136905775554793) (lf 107764756545596) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302679) (lf 6346436645261274316816) (lf 1302679) (lf 1302679)) (node (lf 8523341855) (lf 9298167931624653324364) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 6789149498030877360148) (lf 16980353229) (lf 16980353229)) (lf 3293453)) (node (node (lf 319523) (lf 900814488306286620) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 950373881590972452) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 855787294031331388) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 139648916504604) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12684992653) (lf 9371873817837565493278) (lf 12684992653) (lf 12684992653)) (node (lf 14027448521) (lf 114358336749576) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 127554489745446) (lf 16577896691) (lf 16577896691))) (node (node (lf 927828394321764490) (lf 1008919577168183374) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 6936642382528994508814) (lf 15101272277) (lf 15101272277)) (node (lf 8523833459) (lf 129755526299716) (lf 8523833459) (lf 8523833459))) (node (node (lf 12416360585) (lf 1116992772810670096) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 9371954912317672259668) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 103364025614356) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490079)) (node (node (lf 1026915284114751620) (lf 918844280247222300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1062972120223285308) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 15570567272) (lf 16712016101) (lf 16712016101)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 1135023662652096540) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323533) (lf 7674485120582419595272) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 6789203550022498926628) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 100066833752104) (lf 13624254603) (lf 13624254603)) (node (lf 1417361) (lf 954863187835650088) (lf 1417361) (lf 1417361)) (node (lf 1728659) (lf 10738565132) (lf 1728659) (lf 1728659)) (node (lf 9298276040563618513108) (lf 129753781469226) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14026940559) (lf 1144037461594194016) (lf 14026940559) (lf 14026940559)) (node (lf 16845873331) (lf 1135023666544738388) (lf 16845873331) (lf 16845873331)) (node (lf 2056413) (lf 6936804512115580141582) (lf 2056413) (lf 2056413)) (lf 139105067180221)) (node (node (lf 10478020865789331144716) (lf 9150593946049359642640) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 14966439950) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 11007164452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 1116982327450206224) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 7527046288075924013086) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929432590) (lf 10738532360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 8560145024297365651492) (lf 16980484269) (lf 16980484269))) (node (node (lf 112709673787531) (lf 113262785380430) (lf 112709673787531) (lf 112709673787531)) (node (lf 3422855189) (lf 9298275998224501112872) (lf 3422855189) (lf 3422855189)) (node (lf 974937) (lf 7010528436916257636364) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 103366441533496) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 1116971880478375952) (lf 1220629) (lf 1220629)) (node (lf 499741) (lf 9150593976835685220424) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 747685509006147604) (lf 6510321693) (lf 6510321693)) (lf 115457101795695841518534718)) (node (node (lf 105014166282383) (lf 1144001175226662940) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 116012436684880) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1098971778305130538) (lf 15906676933) (lf 15906676933)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 113262784528412) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856010252) (lf 8265042151815214858270) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750412361) (lf 101164197019656) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 93469628776486) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43432789794827) (lf 954875282128011340) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091763) (lf 8265060173910305767468) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 104463000387596) (lf 1826967) (lf 1826967)) (node (lf 136905641238713) (lf 8707908141265799938108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 819749699845455888) (lf 12282159251) (lf 12282159251)) (node (lf 17114325151) (lf 9372081008709192351820) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 6789203541226405904404) (lf 1040479) (lf 1040479)) (lf 3457297)) (node (node (lf 1368227) (lf 1008900880973791260) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 14966620196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 1062952876890751036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993))) (node (node (node (lf 13490004103) (lf 107214598815774) (lf 13490004103) (lf 13490004103)) (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 720654015100207116) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 9002812842170206535722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 1144027568137027662) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 1008916279908368456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 936836692953399310) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 127557308317776) (lf 16980599019) (lf 16980599019))) (node (node (lf 14563942537) (lf 7822320286348798918672) (lf 14563942537) (lf 14563942537)) (node (lf 46734412161093) (lf 9298276029010826690656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976446263456) (lf 114359142055956) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326245)) (node (node (lf 127005875314855) (lf 1117002666804314140) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 14966980688) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 16375873652) (lf 136904835899561) (lf 136904835899561)) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 1144037459110920220) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629901) (lf 6936642379230459625480) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590572) (lf 97867541135396) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624500363) (lf 1116999921246863400) (lf 13624500363) (lf 13624500363)) (node (lf 1378164161560985618) (lf 7527172394363048755240) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 102762089264516544363790356) (lf 6789140486433576091660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980628) (lf 9002839868166017318962) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10805715085) (lf 1144050655733727352) (lf 10805715085) (lf 10805715085)) (node (lf 12819194011) (lf 1144037462869262432) (lf 12819194011) (lf 12819194011)) (node (lf 1826971) (lf 7674692289463813898254) (lf 1826971) (lf 1826971)) (lf 139104127525053)) (node (node (lf 10478164998020038557708) (lf 9372062961325334003728) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 15503794375) (lf 14966489108) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 855775199403425830) (lf 7047258181) (lf 7047258181)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 1144021517400522768) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 9150359766565317345310) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 113813078204559) (lf 8707601867903835865096) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 9002893903664964468772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552868493) (lf 136351656992888) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094107669) (lf 918834391085056044) (lf 4094107669) (lf 4094107669)) (node (lf 581655) (lf 93467883945996) (lf 581655) (lf 581655)) (node (lf 9372063017957968363702) (lf 114361557975096) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5704425477) (lf 6346391609265000529936) (lf 5704425477) (lf 5704425477)) (node (lf 8389107741) (lf 7822347340931912024140) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1044923084413141012) (lf 8389369933) (lf 8389369933)) (lf 1148553160883421374)) (node (node (lf 8191210140627843072142) (lf 918826688060915740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 129757338665068) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1062947379332612146) (lf 15369543845) (lf 15369543845)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 123156241842204) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 7822338308443889827870) (lf 15906218155) (lf 15906218155)) (node (lf 44535388905489) (lf 8707709954294892953608) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 101166210285606) (lf 16040927441) (lf 16040927441))) (node (node (lf 87420906365063) (lf 1117004870861127756) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015777091751) (lf 9298086849239174463532) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002143725928598) (lf 8707800028486463782924) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1121531563521802424) (lf 134153036005436) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805764245) (lf 7822194185559232315408) (lf 10805764245) (lf 10805764245)) (node (lf 175926021685304) (lf 9371900865823608832078) (lf 175926021685304) (lf 175926021685304)) (node (lf 2089183) (lf 6936804515414115024916) (lf 2089183) (lf 2089183)) (lf 3391773)) (node (node (lf 3020234789) (lf 109963377180700) (lf 3020234789) (lf 3020234789)) (node (lf 5302231115) (lf 14161362986) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 936856485370658884) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539297))) (node (node (node (lf 13490004101) (lf 954852741804097566) (lf 13490004101) (lf 13490004101)) (node (lf 2886000655) (lf 9298275992726942973982) (lf 2886000655) (lf 2886000655)) (node (lf 15101206733) (lf 738678309214519308) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867093) (lf 7010609518202224869418) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224988445433233416) (lf 1008922877850550356) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120639529) (lf 954875283403079756) (lf 8120639529) (lf 8120639529)) (node (lf 1777865) (lf 6125057700878335901710) (lf 1777865) (lf 1777865)) (node (lf 2089211) (lf 129757942218856) (lf 2089211) (lf 2089211))) (node (node (lf 972878685320429716) (lf 8265060158517142978576) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 117111747322053) (lf 14161084424) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 134150351650836) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 8486322021408760414342) (lf 954875276826345500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 15973736558) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638012073) (lf 7010510435711887654948) (lf 15638012073) (lf 15638012073)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p31831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40062b387d3102a3ff63b488131ff93fc62808ff09fff155c80f418f8fba1d940cd40db831e036c0dc489391260cdc4dc48939ffe289c4498a8d200226e281ccf1706c640de3ed90358fba1e72819c3391fa540c627e85fb0dc5400e80187c4a05f1f4c816c815102540ae37c900b8a9e18d43934fff950e3ffc8055023867e3f4a7ffc893151a19e47ff500d8322158478f832b02aa056c1534fff93723fbe09e900e950f2a1c2b08f1f02b62a12544c7d31e2d2a1e1a98a849127155c33c869115261ba444985110a5e152c2a289b915122a3c1a0870d1012202c3b587d5102e4084513902b03863fbc2b448938d222a4c33c8893030e064451389b9112b150c1a08ffe91271a445499023151e14d4349868b09e612442ab900d0cf2224c44a83391fa640844048a85144e202c359856106a6056c3ea84df0ace13a4543839f1ea2165c29686170659408e3488a930cf2156c4dc8341150a40b48118a2706a6056c78f502d8682150c0e28a2703123ffe1a78ffea01b40345468691068d40ae2ab85690ace113c25c84b709d21cc43978a87069219147e68a2703120694067842f1e5e2a2a814c731204f204c40a90258f2a0d8a811d0211eb62a3a810c34f0ab2407e29a8fd3200a202425b880b0faa159a80ec55b1ff1406e1ce83d8a033202c4045017901a1f1c25050158f961f74407870ca02712142bb47af8f8a202c3d750118e1a3cf478b47c78ffa1f1a806cffb152a26e41999001144e1584542833313723fec54a9001144e0d4c0ad8f1f066626e47fd8a952002289c33c900ca0030d3c800500f8a7a4022806c13d0a7a4024805c1c5151d402624784e30942401e7a38f16a00b155c3748fd30e622024801c80b102d40062ab853d091e19e40c4813d03361d7c3b0880b0ffa1dac3e381a7097212827ffc5570dd23f4c404880b0ed6205c7fec1a709821cc27fdc6ff0d5e157c39d835515093fe627c8fe29fef12843e387fd0ec2066a7fac70d0ace3cf679e88089fe71abc2af85e30b2e1bf432687389fe3054c0bf4fef88c2253a7f6c50d0e193fae33c870c9fd31a2434785969fcf1f743b74fe590161d7a7f1c5490ae53f8626e86de9fbf1b247eec7db0fba1ffa7edc3631fb31da47ebc8150f293f562af86af0e753f4e374870c9fa31da47e7c8150eb93f360a78f1e9edb156c7b64fcb89e61b7a0f0c03503c13f262a5837f09593f1e1f48f2c9f8b02547b845d38baa174c26f4fc38dfe3ede35d873a8dcb075c37282e509be17547db46e583ae07ec18586b10dc93e8601f80ca9eab16c47aa860284f3043406140cd84f23e82064c0c9000e03327e0c4dd03013efe2dd86989f7b172c10e8f9680b303a402c84de8adb131c264856c9f7715142574fb98d6613f430086e09f6f01840fe4fb5813208fa7d9c36d07f20df27d0c03f01963e841a34fb1800a03a27d7c1db0ce60a9a3d4c7d10f511dce3bc8772883f103420f852c9f5b1c6c1a34fab8b8e165a7d4c3a100413e9e27884de9f4b011c25481448dcb175426f4611808e184236ec6dd09921b927d1c195032600823fac7f50fdd3e8638f87171e250e561b7841d072916a61b685a909360df2787c1d51e1d3e7e20c84090a591e2640187888c3f18142e0861f0e5715e43f688030fc11c8e39185170e553e761b783949f37018426f4f9983aa010413a81e69f2f016c0fe4f95802205123bcc8030ef13e4e04783f91ede08da7c8c1d5009216fc0f64f8f8fda1882305c37100ba110c2e783a88c131824305852c9f1b0e9c0104f8b83aa16f433981ef00120a9a7c0c21903aa3e240f5857b0afa3e027c4c005000e07f42c2823e9f0f183411f4f8586de01242df83909f070dbc02485bf07251dfe401877e9f0307f4007823e8857132c17a4425885614542124f7f87ca109a7bec0b51ef71fc43a7c7d10e9d3de63fa87a69eef075402485bf03d53dd63f787758fea1dd23a6c74d0f4602d409e837c9ee702647b8c613047d3dbe310877f10061fb27b6c54509de15c27b5c7531ed320543b440f18b6e1c82077c0ef001e03c27b3c6730d393d9604f852c9ec71a943658f6186ce3d7e3fd87fd0f3115b62ad856d0e72149c22247b38fe61eca7aec55b09ee121c2b84f5b8ab613e42b94f2f8aba3cba7acc1cf039a07446fc4f57812a09740614f5587960ef426f46158c2a08fa7a9c32f1ea31c0c38085969e9f18ec0e08f4d831e00821edc39f074208021eac3db098e0f52308c36f095216ec1ca460f8c22183c2964f4b89fe06027a4c4ff03053d1e3ea8f4590161f120ccc53d093e06647a1c7c70ffa1d827a0c5370332159479fc75f1e7b202c3ea4f3b866e3ce617e835e9e6f0f7c1fe4f3587d21132799c4f70ab611b479685150add12ee26084bb0e613cc62ad846d1e5f0e742254f2d873a156c23684469e571bfc39e4f298ab611e42a3856e9e4f1be43944f2587c21082791c3070a02060a790c7310c7b1dbc3ee881c8653137c35e8596830b185c296417b830a132c0bd4327865214ac193463b82aa06340e046298c5218ec2cb462b8c5618f42cb4f1f832206ea78ec4d90992021c1eb4f1b82fa05fc78cc08106153c5e2a984e30a62159a78ac53308c20ff2789c093012e14b2788c5910afa3c3e02281ee9e1b04c41534f0b839a0782784c03f0189392e2d285ab1c95) (ReplayFast.packedGroup 6 0x12dc2b4844f0f2a205440987350c8a3f6c0db8a94a0c712448314fdb8ede0bec0a7856103723f6c14d50db88b614dc2a983df21ae1d4c3ab88150fe61eec3ec8433096a159286cc48f09ce04f4342853d0941413e248904ea1af02b422a81029f9312447e450d58bb613b4033839908b20ee27e1c56106a63f0a869c79f06d142e62a990b8a1a341dc867c7db0fba1e741b44fe189963f82861c54f0c6a1c82843c6b10bc61b6a7c4c4df0db617ec1d44f738a9e1c82456c8ad0abe3dcc8528a329373154c4dc44ab870a12aa7b9c6f906ae0644513c32b065a076c2af819106ae053c0e08099047e184c79547418d763dcc3a048ad944e421c5778a43032222b437c814f15920d4c86486b3060e0cac19682f505423e22843ca27210e430c51f50cd8fb61f743ce90cb869a0d9a861c76f05f6430c28083371d6e2fc40b68d6f027a28ec831c69120c5430e19b8dda9f13026402d8f891f2e16240105087a10e1584547ca8f1f99421e1a99087158542263ca8366a10f0d4c0c8876f05f60d24843829a952b2a547978abca10f053c29b8561038606e47edc0e3152b155c560864b06ce1e543ce88150fba204c3ed8735096e159a543c54f0e4d1e1e3d08786944f1dbc5138aeb0602154c83b87db0fba1e7419b8368944f1dbc513834d0aae2a1c51e4a9386020d9a513ca2715233fec547c1c30535289e1a68a26950f0c044dc4a8588de3cba513c5570ede0c041b3879d0fba1f6c83b8ac29373422483b494f8c6a153c394476f93722a4c3b78346912715647ed476f8ede224c5488a9305fa2a3c2ad9087144e06242ac8333150e2a147e18a950d4a0d3c75d8363151605d43ca87970a0a072463388151016253c3b4875f035203dc0ce476f950a0d543b78a9490131a94374834d15150bbe36482ef1011421e54781c5150d41362ac80d1209a0d92549ca851526430a7b9c6ff06aa06447b990c89e43155c7904a93952626e2814d0990d912a2e2ab90288edf2a141a48353144e0624547854911262a4435285570ab62a1c0e484fb129e03440d4876f0fba207439a864b151611cc2b74a9391262a443528a8f150e0cdc8438a930a861a04802834f038a289a843c337210e42d61a68ec6a10f1be4547854911262a4417e86a50aae2a141a483531e76289c3ca8799102a1ff485a87fb0972421a864c56102b606440e050c786821a047fa50c587c214b2861d0bf152943062948428a17f157c85250b382820082547ca85151e157c8598fc2a17b1a342cb50bb89d63c5c3428fde951f2a541a6889315222a3c2a989b9217341dc3ed87dd0f3a3cea85bc33706c542ce1a48a8506a642ca83ac5530a6a1ba483a50b58ed2204c0d3850d0e6142ce513889315222a3c2a989b90a6e06248218f3aa16304f429e86851fed0bbe40587f885db0bb426e82ee8ecb1d943ee880ea15f156c27d8fe29e433c840d350ad82a613d40bf50ab8a2e146419550a9891e19fc25050a586aa3f0a84fc1a71fb33f641b34a8d8ab6426a543ca870ab62a3484dc4fb0ae5424e7eb8364950f26e45478a87144e0624542815311262a442a990770faa202c3af853721260cdc0cd90a911262a442a99077066e4292849c8931522154c83b87d510161d7c29b8137213d3fee0a985611ff52a362978893152226e484d90930a8a15245138a8d15260624273867f214f0cfc850c13d1fed407e28c8511203d426e4498a9113722a3c2a990770faa202c3af852f150a054c84d8a2703124284549833f033604dc85390a982fe13d409e8a8ca14f26e4549833f11262a44547855320ee2a140a9909b144e42963ed87dd0f3a0be4851c34b06c5428654281532136289c0c4852f0a9a2a3409e88931522154c83b87d510161d7c84fc337033542760418f48a13714447fd8a84a0e7156c83950999e8a1fe284bc07b00e6008284ac6850d91424e542815b0ac2224c54885190a5e15142a481bb151a2a4c1a48359067e19fc54a90918d4a40127fac55309d614d47fa508f891e0ddc24e508da05a1fda845c6b50d72165a844d03706cd12be27a84aea10f1c94842c6790d91420e2ad848509ee15ba3cfc7a10f3d420640d87bf8fe61efa83fc6350906109a83ec0c920f702b464b50798d021b2283bc4eb0a6e159a83ac731205e159a839c48b0ae93dce7b9832c9e3f15841ab8f1ea0e31254296506f9e260082836c477089541ae2a3847f0add41a631186f70e413ff62d981e89f9f066c7e78ffca0cf066c7e78812a0cb13a42318564a0c7153425750438f2a1e7440a87dd0ed21f6c82181a69f7712447dd47718f421dc2830cdc51bb20b146c444818a8e12042b8505f868e376a7fdc3531e3d224e7fd88930a021b7c3598a84a0bb0b2c70f505b8d621ab42cb4fdb9fb6069a82cc7950f3a20543ee87690fb6069c28385669faf3f5c409503ba0761da282bc6fd0df6165a82ac4950df619da81ac76f206a0d923a0c55f0dfe0d5c3a050538922152c2575051892212ba827c37f095541363ce8fe70351412e24884aaa0931f743ed50478a921c927f9c5ef1fe541162ac80d10355410e25c85669ff70c1c542489391263fec54a50418d5e157c344868f0de641027fbc48f1fed410639c903f8c9a19442cb503d8a0205fa808c339202140062ab9000a07720543e94ffd8aae3ff280fc15b0375)) (q (ReplayFast.packedGroup 6 0x154c82c47e38aa6410a247c5611e9d066624781988fc3154c7a047dd8a6240223e8c2cd22191f3e2ae906c8f43154c83241e18b560782398c543204515ae2a990768aab16947d941a98ab206a214fc5530ad5074e0e9829e846f074411b437986da0de21bdc36d06f50df61b6837c8867155421944a1891e128224ec48f0939128e24784a28ad3154c2b445578aae1cc20d6c559035906962ac81a4835715640d547338aae1cca397c5570e5d1cde2ab87368873155421c44378aaa10da218c555086110d62aa84348f231e843c847598fba1d623d2c8050f491ee63f987b88f071fcc3c147578fe61d5a3dbc7fd0ff51e363fe878c8f57202c3db478b90161e2a287c8150a1d1e1640a87848f271e4c3f547498f261eaa3a2c7d10e9115e640187e10af115963f185788a1f1f3c28740038e8a000a0f9c5c3039f073c0f941a78ab2069a16dc5530ac904ce339813305b60a9a827c4f10a96413a891c14f03751cd62ab87348957153425544818ab6120285bc501216d43be27f90ee9fe30c1c7f84fcd8ac23f322d4c0330b513ed60ec8fb49f730c147dc4f9783ae3e5a7e2c1d91f893d9e2de8f6687b7075c1ed461583b21852795c55f1e553cd62ae8f3483df07540f741ed83aa07b21c6c36f07190e4e1b783928cef125433b4135892e04d20f4c1d503d107ae0ea81ea83cf07540f341ff83ae07fa100c1d7040115d62ad85748ae7156c2b945718ab615c22b7c55b0add07f60eb81fc83f7075c0fd41f983ae07e2259c491096512b624884ac8963124425843ed86e60fb21c7c36f071d0e461b78390888f157422345778ab615da1d4c371075108fe0ec823e8893157422444458aba1112225c55d089511362ae844c8e73157c39c473d8abe1cf2153c1db054d3c360ed8f0c9e47054c79141bf8ac206fa0dcc561037106ee2b081ba837b15840de473b8abe1cea39fc55f0e7d43261a990c8a2431bcc7ea4fbd83ae3ef27c0c2591f013ca627b8f288c77158431d511f829a05f2876c4fd21d907062b081c0a23b0e7c26f511b873a11c41ec511987c2109a88bc4fd222b17ec36d508da11a1b2280fc359203d12ae24886950955444e34a868d207d3ede3798fb6a223188c845510f8aba0e7426f510d858e0b3c71050a782fe060c0a0909681b7158406d43c38786137a809c35302b60bc21a0c68706811fd62ad84fd20251e9e3fa87a6a02f1a1c8534341891e150c1a09016a2171f2c407506b8ab641aa884c56106923f32883c1530301405e386813d202d429e2a190a69e3f053c78f45678aa6159a882c1c502fd440e0e28ffaa203156c0e28fcca1ff1fe43624ffd83aa3ff287ecfd706cd43ee09b9050a1f304dc0bf50f78f2a0d9237bc6f70dea165a3d8c7fd0f6143c631790f0a1eb2b4c1af47678f421d9a879c3330e4943c63118596a1df053c0e1808302f943ae2a49082a1cf114456b50018d961fdc409c8150aae204c3984fe38ab63f8a7fbc53d09ca3fda790d001097212dc79050b78d660c1c3714fb78ac20d647db47ad8f761eb284fc0bd0041127e247849ea0c702b40ce4f5d8ab2427a3b4c55906ce1e543cc88150ffa1da43fd81a709821b2a569cfe50f2d1d7e3af84fb0ab615242b981c905352a563dd87528f8b07247ae47b589e6418a3afc7b50f8a1dbc5698501152a0cdc17d8189158642fc575834f216e224c3cb84c110162a2c3af8fdaa1c714f47fb4ad38f8a1ed43b790eb09c613a428090e321ce1acc18390bf15a62b9434890ed8bf61b82875c7c50a021ed43b790e70d660c1c85f853703120cdc87186df0cf21a448508ae4a1cb439436d50e98d5e1b7a873c53703120bec19b90e30ab21be45648fd50692410c1af50e58cb20c3439150e38a6e06242ac90e4a14b04f40cd4a3585760ad40cd47c5a1c61f142af90a515851f163b787b521c62b9c1808aeb069e1a940c483371e762a2c44987970f32141425c880b0ffa1d7c3e287fb033628d4364813715c219e4257474380061f443a150e3a1c6439c577855f214a2b12873c5370f6a06242ac876f21cb0d3c82190b785f642da7b8c1d91ee112be248854d095d438e3da876f060226e61a589b8a1c312a41ea50df826e066a84dc21718813fe617f86ca947705ec0be8153061528d6247813d21351f6e26d817c8f6b1dbc3ed855b0a9228f43da8ff909f215bc19b81c9127e28ec227908308fe28d451b80670a8202b4083819f21ab3f943aa4a3b826e04f451d47b58fb628f42a487b48f971f743e5509b8d0a12823daca3f0ab61dbc27d85730ade072449f844f210611cc23f8a35147228dc03390d5015a1ed4083875b8f421d6a547c55b151d1eee40a87ba9f0f00dc0614a9183b23e1a547c1c51ff128f62a488ad8ab6071484d47db8df222b45478a3d15221dbc17d83330a0243847ea8a430a6e154c1a690cb0f2e1e7440587dd0ebe1f6c86f4a3ba0c628ea870c8ad06922a3c51e8a910a021dbc17d85370aa60ccc1af87970f3a202c3ee875f0fb628cc1aa8a4321bf159c78b84b714762a2c83190dd826e3f6a868c6af2082415636d90551fe52a463b782fb0aa60ccc8688a3e951f22b42b08a91151d3f6e286850503352a5609b813d20c62b82548ca9106a62b0a548ca910ac22a3c0c88357159214dc2a983330ede0bec1a483630f3a1f743ed856709d2) (ReplayFast.packedGroup 6 0x1c9a955c6990b7612b2954c5170a320cb2953c489254b17fc1ec506587d200827e4c4f11f913d3627883d8837f00fc02184ac837b1bcc888906482b305540df81bd02b23d3293bc04124ed4a8e04880ec8eef1e4c3bb52a18a4e108294fc19103794a761d280e1088d4a6e3428df6a507163434e5129810a4a0a0aac18d02aa06ea893d21706f11f860c691288803153c32087268153138c29e8461015a0b6c3f087d50a161eac7a28401224e1282001c0a900054a662ef806b0e8a1fa294bc03701894a56229929387be10d28bdc4e722f54a4631b8726a51f1be4195513f82b244fa946c68716414a2e35289eca4b7151c92d448789ee121c2bb52898f6e1b2a943c6370e4548f61bb8de2835b036491e81aca02b405425047cb89421f2c16952858c3a1c3a941c5ff09120f52940c5870d3949fe022927d8b7a07ba93dc5050acd40be81782daa4f317242e384dea4bf14c4250523f8b5e48fa6e0cdc120bb497c82e8ea4a4bf0ad415c8e349b83394c92f8ede9b7736ec6e0524da49a0b6a6ddcdbb24c30ad493052778b7209dc0f7526581c606e26e0cdd924ca370293acbfd0e0e300a939c377093d442e8858fd2a4e31a04846c6e9211a155a937c6c91fbb3f7416d526d8cea3c32935c6731e1949a61958615064d499e003823ea4cb0ac46ca5261859636126ddd2611b75498e2398574a4c30ae46c4426784ce2a4292fc2b11d5d497611d85968f971f2c3c7525b88fe15d292cc3b11bc5495e1ce846f07b1495629b856b1e7e477a7a4c0870606054c7a45253a46a0f42928c6351e49493e2ed8c70a49b204c3e9524b8a9e18d42105249a36a10da923c4fd0bf60f42922c2a30d3d449e33c9126814b41dc78b4003815a02941bc87490005490e02080c2a4830264010523f8b5a1c8a91ed18b086d48ee28a856ea473025411f523788d2112291ac03d1f3948ce1b9852ca463412478b522f80ce0412822c351208948b629882daa4571954222522981a20412874c4dd03811bf639d873f21d21b8c37e86fb0b8a16bc2cb5227a0ae1ce2912c52d065a488e30b809f047d488602081ee8f531a9436445f98bda17e42cb45658aca1ea41bc521f8dfe0caa8d6c0d3235a10d290ec6010dc5486e0698100a43307ac00281fca42f1d243bb5215a0a2412c3908143242716dc1c8520b8e721cec3228349241610da908c189034d483e1d484dea41b034c8ad51478a723cdc8a3849ca4171f043b881a8a4131d747b487bb236346c40d2520788fe429a902cf130185480e06881a8a4033da40d451ff8b0e1a628fec5bb071947ee1f28428a3f3477c8fbcf3f0acd47d63ff91f3a092159a338c6710d3147c63ad8810a3df18d43178390a3db024406151eb8f6e1b228f4c4d907b1479e0a98182a3cb0e7422251e38dee1c8289bcfe5203244da8f0c5090801477e0c4819aa22318bc88851dd899213740be51db80860e3a8ecc5010612473c8ebc4dd02fd47562948426a3a7010c2dd8392a3a30e6482c51cf8a0217f418486e2a39b14c4271845d06ee450a8e5c5fd06121b728e4c3930b6e109a6e4c6c31b91471e8ce87289f1f03240568cca9e4b11a479245798af23e3a8e2c6af0dc5470e37991c18d5e1ce28dfc2a30ced46f60568cd8a377131c26d8180a373140418481809bcb16fc7ce4da19bca36841048d8ca36f13740c151b58f7e1f628d9c14f030546c625f8432a35f114c82c51ad8a1606927a7c4ef1e9d46ae27b84850aed45fe278854d0c6a11ec7e4837f22fd46a61ba84b0a34f17f436e5029a05212828d2c043072145be8b7881aa347024406351a19e8a12828b1c46f22c5467e3d883b6a33b149c214519b819e07028ccc7b90ec5465e3428cea8bef18042fb8390a32b1be4390519386ae463a8c8c6e90681463e37f873aa31b1cec39c83490c8a06ac21a918b8f7e1db28c4c6f70a59461e37c852ca30b13043645183807a00dc21251818a9215ba8bfc421084a0f948bec03f018545ee86c8685205145e6284872ea2ef14342ab5175870e0f4a8b9c59722e30f9c3278444a2df1efc21a516d8dd21a94397516b864a14b28b4cf4509391ebe3d7849ca2cf02647b851658d4a155a87dc67921f51106307844107d9458e1ce8446a2c3421c37b8724a2bf0f94211515d8d4a41d28adc3990865456601e838ea2af0f8c296415782ba055a8aac81d1fcf3f9c0d5515389f215ba8a8c6a52175453e0c881c09e8f3d1c24e514d8e2e14b28a5c7d31ed206928a4c49f1e8a1f542b351478f721f228a2c43721021cca8a1c49f1e8a1f5416d5141825e06e289fc155004144f6352913b8dd2155a89cc191037144de7ed870ca26b16ec1c85099a1321272899c3e108891a862a485748d371a842bf869aa26313e42bb512f87be10ca896c50b086544ae16d8f47094144a60aa8134a24f186c39151258de61cf23a1c7430ac944362d88390a0ef1f547a290d88d8b41dc36250a78a8a13bc2b750a1809216fc0f75077897a0ed2836c6f30e7141968898738a0b30f7c218504389b21b8a811c047072140462a3856ea01316c41c64fb38d661b827c9c39d07a13d3e2a285729e8300e401e84ac902b057402bc05709bd202e1c4904a900b0e741e9415782ae0082401c3eb0b2d1d361b6874c8ffb13d485347fb8b4a3e4a3f9c53d21411fae29a90108aa7))) (q (q (ReplayFast.packedGroup 6 0x4eee002800701d14ee627b846d20353f66068834b1fb206aa9dbc34f1a4212e47b153b5a31610ca9d9c33506d14ec61a788930a1a2a2a8f0c50523c13486352834f06ce3d743ca850d1025344e7b4902d035214348b24d059a4234141218d12a75f0dc424984dea23f13d40a0911ea133139c84c53ad8992137435d8f1aa757053409a51d78992475a9d4d2cd03d216f439053a798ce3b9410a8e3aa74b076c0eb82f28fb7131c3ed538d8742018a65ec083271a32f284ac3d907a616c47ce47af89fe05f40bf808706151b362739094876b216442d802080e32134425802080df1ebc1da400180de000403846c78d8e12dc36653a38d4a14fc340833920094e8639a90812525426684c86cca73f054c040830303054e7643a88770041222e445888d00414e6e352834f20094e6635d86b5054d132e23a8571098e132c2238529037149ce29c9272a607094c98150638a82418a3f5c6870fd54e3e1a5904ca25714c48955309858e4c228efc53723bd22560c48894a5ab157c9c747138b761c4a969c54725a9327604a92d283c300ec64e41cd839a07822aac0310aa9450e271853122854d662779358a72f15248a944ab89e212aa8fcc13d23f14196374834f1e41415e81a81a8a02f112c22483a520c91ae635c86b520ae40fc39e4fa789223e9a218c457073210c2220c52d01361102177c6a505de3f4a1a0d0170a1a0d029cac1910ac21be42a7852ca727070c0a7818301b6425a8fcc53109c647e29c8c3df25f14e3e24983710a021abc26f538d8b1216049bc8602a7171a143408906a713135429650158d0e4052384c81720321c229c3c4ef0a8a412a9c2c47d26d14e0e1b785930b0213d434c904aa703058426f537f9aae358c1558d4aa6fb08940f5537b8a561c9a9bcc48926d132f61b7837109fe0f5a652cca519794dde2ab93758982069a9b9c483249507760ee8ca104a232a218fc31f0a594dc637c8726a6df157c249837126c31aec9b0536d88d2492a9b5c13711ab13d425648cd91aa114c22e88cc91ab235422b88caa4970dbc1b9924aa6d30dbc1b8808309fe0f4a9b3c47726cb0dcc1b8922aa48f0dbc1b89246a697089c9a553638a02124c1b886b326c3054c26f535f829e137a9aec8e911a60ddc48540dd81ba0fa4223535b88de3e4a9acc545095928de05580ad146d1c4e25483928dfb13e435786fc8e171c2c2828712a6af0364068895ca07715a481d81a8872b010c2db8394a433172c10c85b324314d561008232972703643258b92a6a72bc43258ade97df034406a8a6c977f2ec45df825117452f760ed81d9065d099e04a826697b32f745ec824717dd2f76121825117b94d4630c8596a69f0d9c7eb8734a5b7010496d534d823e072a9a5c5b3269301040f55347a19e3c5a9a2c05502594d0e5f08245171d4d0608980eea67f0b7c1ad533d8b9607ea99dc35b06554ce62e582df03f5228e1298bfc9143228c4509096a66f17440fd533580b607e2999c6050c414cc602a81fca65f01540fc532d80aa4cae2e581fca4eb49d45f953298a3a14449485327953a0d4451453258ab615840e553238dd23c82990c21b00aa4c7e2e881fca63b15742b0811101dd4c6e02881cea6330ecc2ef531781ea03ba98ac5c10bbd4c4e07a80c4a6232f841438b96a61f15a414f8503096a10ca916c4e324592a7e1f88a9ea61b17447cb530b8a021b8a984c2bf058638ca983c0291e154c16306825f1f694c0e2d393011eeb3dd43105301805e3c2a97fc7490e954bf627d81c909014bee3258732a5f30e6422b8432a56f00dc08492b6a5ef350c6cb82c31b994bd6279854d0d22412a979c65307461112978c54b07c211a43188389084146262a79188a5df0f3c2d8803d0725486e22a921aa5db13a422b82daa5d713a414f461f8b36187a974c4b5097e0b6c81d81a6a5cf46d421852e5903620743df9049086212d416d52e389ea01ec0a1817ca5c300f42d883cf07214b4e131804101953ec608c812708453a1613292cc9cb315342a78f9c9c6316dc2dd87229c233ec40624c5180120312621cc51042a08246214c519cb2081c6284d859b0a366c1048dbc9c13382470a8cbf049e3a1a704ccd10492090c6564cd1a5a638d2652cca51c5a09146664ca58492090c6524cbd9d0232e41278e0c996b325c1278d96994332f46688cb5048e3282668c24d1c1132f66688e31048a3a12654cca90492093c7084ca9997a090c65452df849a3b4a96ec14503014b6e2dc81eaa257138c89552d98eb61f7a96bc0ad020d4b56233856ea5a7334c1228e869fbb16f40f447918d0a1e4273ac0b1015625a2704c2531c11386e02081e681e3153434a80f120951e4686c813d0f9a1e4416a4e05857235fa660c2ab1b2d32c67ee86ca993b08940f3478f8f1e327412382451981327670d824d19391e3e73a8e0504a632c20c7c2d3031e1e3a968c01702894b3e78981bf0185355e6ab92cf1c3a0b1c6a252cf858a0b0c6ad4d579d3e355c1678e16a163139c85852cd8b7207a20cfc03f0289065e0cb8507033d4b2e2e386bea59313ac2b352c78a9a18bc34a8720a58b10d4961c50305b54b062ff9256a57f14cc16d52bd81ce4aee0728020a573010c95bc09101894ad6022804909594ace06c81aa837b1c9c0de8724a563076c0ec8326a55f16d434c52ad8c56) (ReplayFast.packedGroup 6 0x66aa41c68d237d4e3619a89d683eb07d49c654818ad63c5c50c547f9c623e72a3ed0bf13bd51ee4ef90bf13f551e637990c2a8ef0ceca2c547585320c2aa39c55d07c24bc49798f510a5a51c694e8fa2a8df0d440d443b7873211441db511fa23e0082a36c297068d51ae3e0877103494ffe26c84c90bfe4ffaa34c48907b128d689e90031469519e29d9014a8cb0e2c211546380a60082a30c36515a60672a2fca1713f20ddc502545da4f645928e4d1c90845516e281819ca8b31504058819ca8af0d6c6ee545589061092798cf3106c53dee7bd8620a1471f7c3cf90a2a8a71604010545187c211ac213544989f65122a27c54708fe15c2a21c189067e4e3aa14c0ef19f9502e055819ca78342fc4f0529b93be11444f151d1837e0312025c3871e8206fc95a804aa06b40d40d350a98ada195423985150a2e111426c8738967b11448e84abb89d6502251ac53b21511fe67c8842481af0bf436087f91b9a434c06b8abb069e28d434d8df70d0a50a494d8b48946b1fe455d834f05fa373486980d709322cf451a929b89d642e435289eb06062724a0586c90d9619e42ed9442946b0d3c6ee82fd0d4a28740c483371e76376c8f58a8b0f2e0c342828fe5146a370a59ec34f169e42e45024abb85fa1b049e087f91b9a434c06b8b5716f62aec34d929b16e92aee17e84f5144a0cdc2b59255164a1f5c09b83030f6e3f248298abb167a19e42ed86c68ff3496c86993c11e9e0bf406b8b4916ae1a9436687f91e8a4364502527185fa0d3c938544d899a14b2a25c2291f31511e7d1852ca887285c82789f8a33f467c3eb53c1a1a64f0485f8b1d069642e44f54f5f9ebe0d8a481c3630f32240c2a9542b8d36149c28b8671071216d4210541f8a12140c9de54098a6a159a973c5090732115c973526f89d649ba900d2010f294f0686980d724b642fc58250d386964612400d0d31001461619c868105fa0d8c3cc87b7230a4f042838892a30b12e48c24f319e62224a944c4c125113efe2568fbf20a1478630e80af23c250aa9c8c0d927214efe1a581a8a413034c1ef92090339035e06b834b06721a0417e940906c63cc63cc89038972507a06bc0d7120624161a590b89207035c29984eb0ace1f5c3db82fd0fbe1e7c3418dcd13d62894352834f0d920d8c6ee82b505ae370a341d0bf13d504ee1a5836681af035c7a7813a8cf706249c7413b85fa28744888913066e2c7485f8b7b014e12e49df40d781ae13ac29985670fbe1e7c09d82fd0672428a09dd44701ae14cc27585670fbe1e7c50b834b1e75035e360869b2886511c06b8b33120a240c50b84ed162e3cc4053c54103120cdc17e86a5069e47ac9df8f3b151619ec341814902961e543cb87990de240b47f287b70e6a066c0ce86cb0b8204ec0535449891615da053c0a70e85438e273868521c551161ba83d481af5114a238b6d142e150458b80d71e6342fc5ba40d7866e062417e8903120a1a941a791eb27620d8c545867b0d0605240a587950f2e1bc48168f311a263f9439a8b5d0336192406b813b0e85511e360869b2535438e0c4813d066e438aa22c6c10d36510e3408df6a25f114c89754418caa50d2a1fc377287d34861a78d20a83b0f7ca0e543f89ce14e424e543d870a0f42a1dc5db276d50e604392c09a431a9469084b91ec1447635e911c8f67034c1ef87b2a86f3d040c054358d760d5439f54338b6e0e32362c4ed0d8950c60a98303030150be06c8432a3d70d3c35293b106c612e48f58798a85b054c04383031e9550ae29f833d250950a6340868516d9509e33c8f60a84b11cc85343fb8f720fea798c6a5205a344c79887348f6706ac8c5941c8d8b12743e48f450f661fe43624f619ec21b22a11c61707d93cde22a8f36a8433d44296541f8f6e4612a0ec4550865483622f83df24193eee2778fbaa83712f482c541989ee0e7423683d29f530dc47d454178ea60412a0ac7530205504e09b93588c571bdc31553bf8d4a4ec2929c46d073a13dc92993b8a4c74efc3fc4f31819e1914798456d8caa11cc931856d0add50461ba83faa81f0d3c58f540d8d2a4142a05c34f1ec1502629f93c0a80f1a543178728a80b1eec21c540388e23cbaa00c6f3252118ae39387250d1a18aa9ffc08507b14ff62c185950d3147fe2bd91fea7f73ad41648e28a7f3148422646bf8b12164c35f93aea7ef02449f953f582a60bd29f9c05301d14fc65eb8b9f056e2f926f2c0491bc94fbe2ed806718e1196e32d8738a7db38c41c653eb808a07b29f4c04527a94f9e0fc81fb00be174a9f2c4ef1f7644d49ac440382ae137a1ffc3ff0a06100a9f1d02d22c944361e3910ca153139c85453e18afa163434c53df81a610ca384c6e90e114f762c68696a69316f4135934885d716ec0218f9c85d30bac17484de8e131c2489e44c5898a14b29edc3df08a6192c9728734a7b30e841ec53d789e24b0295fc453257d4f562dc81eea7a708e419653d1897e10e29e7c5bd03d949c635292709f4f15741ce8fa69a67035469953c78d6e16549e353cd8c4e165a215c4c908554f2e393861b23c14f260688102a49b1ba492640dd873a03727a3c45d06ee3d1c16d53c7873a443c06e8156a50715f494153c58a1a06a29e1cf4102f94f0619c836311261e5c28693bfa0324ef619c86810e1943f61a690fd2279)) (q (ReplayFast.packedGroup 6 0x46fa939c4e524e53e268438f88a42b124496750658a9a48523a6c0310e99403629a90649143020445047fba56240320e8c1d10ff5541629a87a0a58713a423180d32585540e1f18618aa031a4482754ff8ce61a7aa78c7d3278b0d449e254e981de34b2821c4c720854f167b493c529d14f7e1a78b18a317034c22d94f1053e141c28184b50352462c9ef546b897251aa9e2c0d1278953f62838568a8d7034ca358434a9f71954a2652c387324b0aa7cd2ef007a0e4c2dd86e0a9ef116ca6644bb835206ac28684baa9eb118c97554f385f60da2a78c45b0ad253343e954ef8c7211ec21354ed873e0f42a4ec0d9293953ae2fe86e29027204c3ca53759ed240b439987350a1a4dd22a9c34f0f2a1e742a9902d209249ec25d54e9a05a3da41a884bb2089539e35886e2a9cb1f4c2b454e38bd21b8aa70c2a105e11c3e374870ea9bb0d44a6e54df892e125415354c981b25322a6ec6e925f63f9c40e84b9209250227f3d2fb103a03647f354db8c9653663748732a9af46d421954d58bf60f52a69c35125f5534600a801b06e203a422354cf8bde1b72a66c7bb1ed2034c896c1ab035212fc896544d8aba0f84234944d2265532e068828ea837114ca0d54118c36504244dc4eb1135037623880dca98f17c4a6354c9869606aaa63c5e50b2d5316010807d2375530e1f280a0a467124c91954c18c72109aa54d4a9103952fe70a8e4f049a32b2a5ec5810b261a7203ac075286152ee31a847b084152e624a869ca7570a849d54815902a0222a5bc3e1089152d63208728a9670bf486754b18a62127283cc2fd20f152be1f08469084d52b619e8368a95701940c054a9a0920a7aa53c46928420dc4899523787c248daa10c4910aba0f8423492f3284143162ae90c487170e2c25654a59d6e3b0c1258e7c931703644c554a39daa1c1c77c54a18f4a1f9a8d6c0d3235a12fc21b43b980ce0ee2a4fc3e108ca4792961c76d1ed21efc3e992c30865527639c873b0c8a0d2496281a90a0e142c16d91b50869508697894208c6311a41f092f30aba0e748b890710c620e0479250718b2e3d44838549b8a0e0b6aa4cc3df2363034c8d852c58eda3da43df87d3258948ae1f084692455525e23b922aa92b0e8c3e744318a1210c283fc54f20fd467e22b919f25d941be268815120dd524e1d184de9ff3176c7fc5491a12a011c1e953db8a664f6a8dbc4c9236d52360518196a9173c4c06554878de64b1c35c545d8cf21ea235cc6b90e7547ae2db8f9c9b5f091c6d74d9f9516522c1b14bb3808a0512389c0470e252cbe616836295eb1e7482492ea954b1f8c1b2489d93ca0ddc4f0435d85320d7244dc7f728ba1ffa1aec2fd290e035c8398af51532521c06b907317662bd485f8ab5069e0d746cf8b2f026e13d482983370cf247aa1aecaf5290e035c83990bf156a226c44e8bb306ba13b40538aa4a90f24145d953e3895a44d48284bb395ea26ec06b8af505fa2ecc1a59073234227128d7c39925d61f4c3dd91ae976742fc4e54af597660624180835d0bb613b457a51f5a3ea0d8a9c6c5db1bdd2ece06b8bb306ba41cc18085db271a4edc50f538d86960c042ed84ed0ed2521c1b35289a3e61e728fac89325121e62365c6a520021b2c28291f4a0031a9480050df8a9e02fc3209450997b01140f34bb386021b045d94af586961da24dcc27f1b710d761ae907301ad0d7657a835d21be26e47a4940f0342515a4dcc4ff01061b0417e8a3b026e32f44dc938d069e52329c6d0e316dd3d763cb83689373062436082fd1372503c185909d028e3d724dcc0d70956153402581ed0106124436084ff147604dc17e8153213a0d2c6cf89b905be40a661b8d97040e36a26cfd48d156932f6360808309fe28ec09b82fd01ae287c352834f197a284c27386850d9a40a43fb850527c532f650f86a505fa1b0465e89e70a9a012c255849110be13fc0418489052e4e341b08795205a1cd4322864b1416446c9e391e50bca0f9c2cb4bb3a17e367a597d0e315550d7657a90df06ba2cbc5d989ed290330b4a3ac2fd06cd2ece1a789ec965f13fc0418153213a05f417c8137165e2ecc1a791a1a19630b62759490976713aca408a190faa14c434291a0965f054c84e82f906960d9c27587950f321e742a9902d0f6e412426086c90ace19e42828533209e459450349b997662cbc616435d937215ac3e98f690312020c17c909d02f6051c09b835ca1bf0bf46e690bf0d8251d2025c4ff0286012a6cfc30b1b992cbe6c586e5040e367a57ac0d715ea27d457b90bf1672437c8718b2ea1bf0d3c35281890a9a13d417e83371e7647ac54587970cf214147f29085a1be414257acaf5210a020448284eb13f626f41a782fb219652463ca879d28bb40b4824945ca10b2bd484289df15fa4eb61a790b8a10b2bd484293ad2172438c1a78b34a75b27cc4fd911385fa4542842c15315ea035c2a684f502fa060c09b82f9291213ac37c89fb0d4a0d3c86685670a0a14cc545916513de0ccc40c86350f6e42143944af5a17e444c4ef90e315e9444e06b86f9222604dca4489dea227035c27a854d0d8241449d684ad0e720dbc4579112a91f076c0eb82f6a91b0cdc79d86a51516522e3cb8fe51fb549561a78ddc86bb49541ae81a6a9130cdc92a54878f3a141c8f950738a9241caa42cfe50a82) (q (ReplayFast.packedGroup 6 0x5632ac9c09b01d95646ac78a7f0d0e29caac7c6810d0a29d2034c7490e9601a29b0c55f26c1015e0a88056ab1b2404343891ca0df0534837558b8d4a1b32826c189209956261a781890dd20cfc54595878982224aac2c0ad18f120567918153060e40f401c86b309f6156ca8b8f5b239e1fd42898814ab0713ec0e4939eab0330b41b253fb823e04340dc5141829e060c9c9811122811bee33086fa9d3b03242a78f129ac73b7c3618ed88fa3358c3e893fa9c2f0b2c70b42b5856a0aa270cce9d055e0b1470c4e9d9c420ae474e4ffd844e3ff29e9c0211f464f4aabfc64f23c9429629e90a4951b070c78f460b8a021abc0a78561038a2a3428985170a32137c8e0860b037155f60e28e32aaf71404184921ca68306dc9a054a1a9421782abcc17902ce137a3b9c02926361dcc785557784d20782372c6e527cd55d62d38253260145be32580d522de1cba32dc5490cb551663dd902d20b212f4397511182a60bc24cacff11e46264601c8144931f15ec2e5869f0dc125de1a19458835b0e640d6496ba22219748364933926625aa4a9c357224124ce4ca893312ee1f7c3cf898f132255b44a9957385f6432aab6c6b3239d263e287898f285f0d3485c4995a17e26524bbd5730a1e263c2b384eb132250bc4ca834d2ada25daab9c50f131e14dc49949778d660c1c287898f126614dc1b2879d2092159c274903112ed4576275915caae313a4944d28906c947ce25b91f2aad719e43984993897a10e24a3c0d9039633f2287c50f132650bc4ca956b128e204c499556f869e4612ab6c3371265143eab5850f128d196e32d9396aad7440c4b55569838a3c7aab3d1570b2d559603081fcaac71abc8c9465b8de61abc32d90410e413fce357951c8df73fcc37d91c0a85f42fc4b553cb892a137a2a9c7950aa61f8c8bbd02d096e45da2e3c7250dba1b7c2e386f6930b3b6c71a82471d0d25f62a4895f8c6e156637c83450e4d143e49985490ab2062427d906b0ade25f42278473130a0f7c19b895f0a1e4f2a4afd42f068a257aa17c97d07be43ac4bb839912660624a3b8b878eba1eeca17450f848202c428780c9170d4f2e4af86f92521143e058854128b21d743b1850f0f721b9c9e550f7869e4dd487b519f89d20e648cf4f419e824f8a2d6c5ad0db902e605c80c1004115961b68564a6a3124c24a85210a464d42ab0c5b10725557e1f883af06f13a8e1e3838c9c6713ec2bb4e1d82460322372c2e30dc9356e0478607046d356631c84249a8b44e41ad4ca9801e001c0444ca19a8a328465482cb0562356a6a2cd451ab238cc15d8e189ab30acc1668e1c9a8b35146a482b51a9532a66508d59057235b2650c2cf05920adc7514c9b994232a412a824b19354ae695c92b707a555760e38486a44f19548459226aab70724546541589fe3ea4010807707a54ed606991ad28294ba63dd8f6903125262265c4750995457e06c834b03524ba49da40df82a2070c06f81b888fb020c27f854b06fe3f2423e804b07a605047d480b722bd42261a793c521115566aac82c3056e3a82aaccd6505563572aabcd43056e370a752cea52aae35341598e1eaaaf0b241588d5c9d4b38d46b782b71d49555663183b11d9d554e1cf83d6aaa316bc3678698aa9f004400b80ecaa9b0fe4981554b8a6214cc29b89fea29706248a58568aa9318dc7934cb189d632c281dc1892075551e23080af2a8b54cc7f5d2d902051cfe7f58fba887b1bfc86283e1099e109c21e873ea5ff0d5c0c8918f1e5613748b381c08003167c1d8800125fe0de2aa1c16f2051514e0ea945303d9550601d953f8b6607b29e1c497092205128a6c71f22994b1e27a8143278542f62a692c7217a1c8298cc59b0b864c62874c45b2a0d3ad686c813d0f9a1d9e3b381969d3f001c0764441888243a25dcc06708be31ba154c2a91c3a3a8c15e8e9e85530aa471982ab1d690aa615482b11c512ede5db8bb90a59204e374834f03120cfc81a83650982204aa9ec4eb053d45e63dd902d22f14aae27a854b2556414aa67c6b10d5a165c7f494ceaa7719548e1541ba05a1eec325941b0e5d54e62228449074a03a2a9bc5010dbd54d66a382bb1c5146c62e9920e9f271eec7b491b088cb11947c955338a6611842b4443587be115406a8435152b2a5486b55318a9a1bcc390552f9afe3b141618e52aa571244a95552da21e3e9ca95c4950d3d54a60e29527829e44e2a92c601010e4ee237ec3550df945e621b8435097a45e239cc6af1eb644c428b86630e71132e07184cb038e145428c84472a47136c0dc54fd8e6a420421c534f8c960d349a7546b88b646b43e994fd28d51cde0d581a9097e1304285850d0872420439b552188b653dc962951f8fa6526aa8ec6ff0e711d362d283f90e99546e012859b07f254661d88378a7ab09949ea4d639abe358c1658d46aa2f122c89855158d5e473aa89d39f0edd544629d90158d0e4054a87c4b720093ed63068fb4aa1b14dc2b344bb869e12ea9d2c1530d664e92a85c5fb216d4e9618393a4aa134104a3c44bba05a3da425d549b835606a425c949aa35b1eec7b491aca58b1db496287bf096a10daa35c569053e140ca3555078a6a15a2a58c45b231753343e9918a90171a4c279880a8997071c265525f89c6497a9d5c19327554ffe27194b0a59f12249ff51bf8d6e) (ReplayFast.packedGroup 6 0x55dc1638c28822f55dc61a40c78236048c6174023804616640e78dad06ea186c12080c71f321094241829a818f09341208f990536031c64085c304fe31dc0888c05041e1de2063c5e11912031c63b828719261744331934503f9031e2ec8375266a044408b82df180a0f5464680c71909178613e828505063204649930d18ed031e10b8a9e8047073c1268c330482031c011802b184a178463f8c23023647b413f8cf08bc33094126822504fe3052063c0c70b86073c1268c33048234e42f0822304323674640804124fa369c16382af244234dc6cd857f02623c340a284f523cd178661981cf049a031c2f085c3184a013c10185a5048231fcaf783792abe0fbc70e8d8c8bc3365c2e18241043232043f28cf2818f36ac64182030b4a073c12682411b5a08646cc8c8119e617840208091021a1f9c06387a51bd536b66198d969b57080c2d281cf049a30cc120827f1b561f9c3f487a50e8a0de41f78c25009e01ac07a8dad0432032463f4dad819232026d5c2030b4a09042f08d971b33088c10c8d9d19021b0c020927d1b4d309669c8c250432308a69cc21b044a3602641c203039e0934619827f0ef230541128d96982b09046118c05182a1f9602082788ef31de43d1d31b0fc91de62d285de8b33073c1258dda86f7090485041cf9866360c12081cf214236c20e7c61b1866360caf881cf0406088c1138db30b3608646cc85c3184e0ec41ba8dad04821d1c6db95f50d8601142cc85e119061f9c3d2837a839f30cc6c18241039e3ff46d941cf9866360c1208cbd2be2309c6198d8304823ddc6d88d391c36320ca8d87a30ef2079c0048fdd03d236dc2bf95f5057636ac15382d91b3201442e1820f039d57d669c82c71b590dee01583b106f6167c24c83ef028a005c7d055f3848200ec0f355f19866360c0f0c24103c14816116829a9bd70fbc1bc4c8b8e2a1c749024279812209e2619c2471b711d1e1208fdd0b7a49f491082030046012401d8c8b18663ff410c95f12bca37ac6d285c300a201b43a3931b8ef24c6aaf8c24d1b6236cc6cc83b12a360144af7c7490e9601b2645c203048232446458c051ffa08642d28c8f19020ec42e1805100da1d2c3c985deabdb360c6c8824b1b1157ae24d8de29b5f57ac1288daeabd736d41218dd6986730cc1268c26a6fb00ec9be54a189b21b6a4bac3f301fa25d26e4c6db0d661ab41534599848249fc78785990b7237226f0c9ff015e24ca6e4c2411ffa00940228dc903ce080c10c94a1049a37ac6f095e51b4a170c02885e10fce1fa43d2874506f202bc03554a19b6a36cc6d88d992a360ec42e194a0abcb37ac1d88de09be313d48254dc9848237c46e455db9b6609246ea4dc9808a3c3c2d985b903ce088c6e44df1808a09041268db71e1e16cc0f38db304461b0c6d64dc99be237246f554ad9bee37bc3618dcc8c871634321545b848203227ecc0812bb53e4e2bc8a068d4f034c0c480ab02061d4c3aa8f931fca516a2bcc3370d4e15e45328b510cf6260a5a8c1c906b91a9e2bc8a65120a2d422bcca07066e15e45a894b30ad515e62bc8a3d16ad15e650387050af2035c353457985fa1a042bc48e783120cfc29b8aa491c719e4a9b47d78bf60e749ad8fa722e20e1482d46a7960e3fec53245798af2071453281c9130657947ec4579867e238c4738b5109d615ac7fa87d50fae1f7c37686eb20321edc3cf870b0d8e1b24a56859b0d4e15e2af4cf410301579e0e28f4eabcb12e426095e516a215ac3eb87b720f157963828189067e035c0e4938f13054dd61a79374abc713dc236923b23c944b63de876b2259578619b8364a43b13f435983052439485e90b81ccabbf072c0a7914eabbb44fc26f55db8a02576a1ffc0af0c3a0ffa21bc39908b210da8a2c64b2289264e2848992abb70c240c150558d5e415296cd2d9245d4a16325839907be53f257acaf506cd4236273867f0d4a423281ac189206a0d9426087950f2e40b47f28fdb0aad0d0e2a1834325093fae29b80ab1fd557662a684910f6a1a4497a8721008e3e7c90955d78d5e463a974d08120b145ae191916aa43702b497487532435575630095a4aba711648ad4f378a8202b479b541b8dd2506aae8c54d0a59573e0c4900cab9b0d2488047658eca1cc28e3c345238d478e27d85490ade1a4497a87b502865674a9b86dd0d6244342d8841123c5572e25c8566ab933da490855c78c9637d2ae2c1c92039570e0c8814f038606eaae0c14f038644e2adfc54f0c821562adec0d522f156ee0e48e32a9331154a4c55b980fa0602adbc0d128dd56d609e925eab670bf41b44feb9fd615a2ad8c369020a0be4a5553c9819e07041a483649ed7480c7b593c8a41306240568455241105fe17c817eab5f02040c052038696480a9edc34d27b51d663ac879cab5b12e4a0455ab8b621b6a887c4fd221d56a60a6903cab4f0cdc8fc51c78a9e19048e355a589fa0f629f5c5bd27d554660ed81d705d9167e2cf95189a57064437f835706592a561ef8a950865305e60b8d2a9a4f1a9439a4c17982e0ec46934cb18602176c3528cb0ab4739b41468d2cab43152c1bf8420ab3f3b7474382811cc9424629d867f212156767a7816d1f75566e35983070a0242dc36f85af29fd56661a4918eab2f004c00c80ecab2b076c0ec8330ab1b053c0dc538ba716))))) (q (q (q (ReplayFast.packedGroup 6 0x215c7fe88f7240a21f41a788f511e20dbc8718959282623b27fec371092623d447884fb26c222da47ac8b7233623cc280885706de124c1b886b326c23ff447b887d2b9e0cdc8fc88f525ea23b28cdd19b236e21f4902c8b700360054900cffb2192070c07651b7a1a623d28cdc8570df2466c8d8887d06de438ca44936b11d946c62b081912465466e42b856b0faa3d142a690d911d945862a293829c53355c9bf82ad056e38a2873c55b09f24eba85ac22b2a8136be6d795eca09b1acc7fec56102b64eba7ecc1371fe13e3e227936911993326291851d09bd32ce7cb82f4993f327c659824719913cfe28c937a9d3f06740808187233537ae4cf8d3995022d542cc8b6898f309a47ee4b3d8a9a41a4825836f0b2d2b662a6904a959f04840644ac1816202ac4c146338c664f3255fc4f90db52af62de94fe845308a49e74a95828a001474f47ad80a632a407643b787320ddc1ef83b70f5a10ca521ca4306de4bd2547d409096e44ea521c4f3159d28e60a78fd89467153c86249db9ff627324b1c81b0f7e2cf24aec6f92bb1255e49f8a3d02cd24fe4ae893f02ce255c27d8549139a43ac8358abd0ade2afc22f84731582256e1cc80d31529255e4ad893f0392255a4aec93f1465256e8578166927f059c49f90bf13ba256c3af958306060bf44ee896709f641ac7c7857892b7256c85f89dd1486062419b938f15b2259a4adcfb7151e2bba1c1c3d907aa0e0c7d449598d4a0bf44ed493f82ce15244b186a521d62ba427d8a3d0ade41ac1a6847301de28e449f895912b625749ab928494730d343528a39134a273c4e889d301a24a1251cc0c9069a28e48268333186719a49b84a39946e28e406a8c7895d31524aad4adf8c7a56da4b1c16715be0d34578896313b2440c5748a3e95e34e5c576c3070d6619ac9854ae9866e413256fc16715b3560cae28c32958f13e4544c6b30bfa0c143714a41869a3aea4edc3371b3d259669c95328ae702b4a998f3f032d059e2b98ae902ce2b1a482d375151115ce48281c90ae524164558ad912ca276c05680c9066e0d1c66948ab8a8e13ec23f856e82cf059c4ed4573a89213ec2b941679bd62bc40b38aed120a1a9457481c925fa2b2c5a88ad91482132cae0910115be033c1a4839907be4d4ca7e416782ce2ba429b88ab182b1f7c3cf8ae3866e2b461a68364915714040b38ae911563c5c2b3856915c613a4568808308fa2b642298c1515bd2b1e4ed8965158e3ff4520907d81a206241a5833720ad2b1e2b189db1156072c5638353068e0cdc3a090b515e12416576907d03862414520507d8ad61f4c816835d1482053c5468fcd22722bc41a480e326a6349a6f5d0bf158d120627c94ea82cf059c24081c912c912064ed80f520fa290427c848115a2439c56f84591bd641ac56c4deb831237aa873c48115a2276c07a907d1482062427c92d315b2117c6f5c0ad1ed5120607a89db1e5203242408adf2a4a0a6a240cf2915b202b422a848519c1059e27c857309f2120456c8acb07563d3c57183771bc630a48ac8deb1fe2059c0be45738ae6276a83ec1c509f215ce4b285730a8e41f456c4ffd9ff62b1a449c189066e224a7e8c3470e813e6e06790c89e1f115490d4acba3562b2a784c2fd2b152b2e27d8e3309162b2a70ed0930e652b2e4ac89cf289e41f45654ded838e545a6dbc4f9210612142fd90310a8a1b7426c8db69bd730a48ac817a88eb11d4add4dbda56a49f26dbc3d12b4a16ec91a4db189b21ab48b94dad9f3646c2037c4e506ee11441cc806e9b57429c7dd9387008e11fc8864d8d8bf636326d3c18923be3f440d34da3817a55826ccc6b309bd3636280930b09b21b741e883d90d221a3c91a4d399e7e418a69ac4d5099e183c296866d07ce0f8c14c8c77091906160c28330844308849964c9386ea32262a79250990b145c30c4c839b46084c6c04c8181a64b0ca7b951e98ff1ac42f186e298ef137478e80870c223d2a61ac0911e1130ce3af89d88b3f00ac2cf4c31830202040e5473d89ba1bcc97f819106ae2a348a7873d06621954aa79398834b06943e984b905b530be16f93369853011c1c74c258392545a60dc16f0c220f5a60ac5fb24ad30162a59420959f4bd4348854d1c62458254fc46f23c91f962d786970b0e180a3bcd2cd1fba1c8a3a3d20106bd17861fb93028b331504904416789f6059c7f18ac6837b153437981bc8adb121485341cf81aa0e6454a41ad8d1640fa063c56d0caa145c8e0406d80da115c873406d959e114c5654069831206b2020c64b0869008e6198d9700460dec6f14027804e01b2011c1cf049a30cc1208599004601046cb82231ffa3e64647404f809e00ac2d283af2abe03ec03440419866365c0638065004616640e7824d0482045c6478dc7008249f46f685e11e1e15fc7cc82190e8e0abc6de47479e1a0c348db93f48bc30904020927d1bda371c1638d3e822f09047fe40c7804616640e7824d048236b4abb8c05269630c2011c59906ea073c1268c330482008c1d583b1075a178408b80c704463e640f3803b1809031e63f8c23018e48122f0c5e118fe308c063803f018647b46548cf104fe30922f0d27f008a55dc6028c2f018e03240618415002e37c40a2411780460ec42cc8c33022e34d4abb8c1a822f30cc6cb80230762166430d8747022e) (ReplayFast.packedGroup 6 0x1cae32586498c924f6a387d17929c919262298533096e12f416d91b520b110c621891b7119910c6218956311d110c642b91b711964bac3e987bb205a192c1a6843125f5168e0418f4a86d7040408e81a510ae46dc466836b0b4619247f9864b1121192642b81a5023a04048db88cd06d63fcc8db870f09d2192495f87d30f764e42324c64711d1168e324872b09d246bc32385a28e5746dc7f9870f8c8e234a324d1b70c910dae8db88cd10ae19141b5864990f646bc43c436ba36e0dac46584e9119a215c2c785890b461cb432b45a391d21abc37f949c86d746dc46688570c8a14cc1ef91b70b4646bc4284101823a069442b836b0c92040406a872b0c8a215c22d870f0d5e463c1a4952110f6223494991b521d11c3e322885708b651ac43d888d11221ba4387472b88b61cac4468ff30c8e248a395c72b10423fcc448482188b60d2c8c5472b88b6191c374845b10f6192c387c53307be4b94a2c872f0fa612dc16d467da09243a2080c015003603ac1b5856310ae0dbc1b8867d091a13f42fd83d700ca0354382845b0e1e21ec445853309c6210c16d80ad0fbe1d6c080470f86de4bd4382845b0e1e23d478788d88e1f48b43ef875b020919f622d92470cfa034c67b8563039519f6382836f001a006c43d888b10f20ddc06291bd108519260d2811d0cfa0dbc97a836b2ac6192442b845b06e21c3c7fe88e910e248b43ea87df0f561d6c79b935d09fa17ec1eb806525ad1c3e0d2867d023a0dbc97a954b06d6215c22d85690fa6326cade467d834a04743249345118902a605480ad0666065a324c85706d6558c9a288b51192116c29a856928361f4a1b5c36b1061191e06c864b06a24b1439b436b90ae0dac41484530a660f7c41385a38312457a100c56126c504760d28201002a047400d85a301d620a42b1894710ad168e08e836b8ac24d8c4164201834a158c08e836b0396005408e801b06d603ac42b800d003e03545c893630402051c9ce885701aa116c2b1800d003e006c00a924b229601c2100c85706d6035400a811d003603ac2c48b9126c60804679858f25aa195c67d845b0c960a2c4488c810e1e234a1b5c11d10ae006c00a814f06d603b489c436b8a020dcc2499395209a23141b58501209a0e6e91a88c88067138c19f845b0ad21f7c3cf87d520323d143e987bb093a44ac386870b0066142437686eb0b4a4f2497c8433073615921b5c45b0ac6492c2b487d520321f4c81685610a02053c9d786a3209a0fbc37485570692577c067836b06de003400f801b002a01c445c854b2ad6412a1b5c6e908b6158c92585690fa640b439786490c8e1f5480c836b001a007c00d801500e2208444f87311fd6168c310867d0e551c3e23d9246823b158c42b8873249604749c2870f10e2214497687d30c964dd2387cda10d66158c925811d0a024d8c183851102a60dbc1b9870f273e04ac08f84228e1f06242c4801503fa0bd41a487e32bc1048606c946e823b368408e836f06e64d8c28884830845047609088c11b42215c1b9938526c63c8c43c85110a3a147c08e8457176d048643988c11122368442b870f270a4d8c090887908ae2fda387c8430ac6492c1b7800d06e6007c280938526c60c1c0a988790a22115c9758fb108521f540c0861b066e40640a2870f25ea22326d0cda126e623126d0cda110e6215ca6e88c89b432304006801f003600549ce48738dfe230442b836f0036162400a90bf238208040798d590cba515408f887319f3036467e48738036163c11f8873004633e2460c8570b1e16240e195630cae3fecae388c8913f0cfc38741a5834a230444481c3113d33e66da8da504fe043467c48c1a1ae069497e890f10d2230449095cf26e62472460c8c124b2569c480489f90ae069486b92fd121e4e14467845706de00342c48581002a4d5c44f86031ab2120c0f581fd1b414d5e14c81a4a1af237c0d2885721ae243c2ad84fb26f2233c22893571112053c8818a8d0d7d4d5e0d281c910ae4d5c00d8015034203cc2458cf6a1af21a40d290d71112062442b81a511be435c44485331f1e0f7c8af50d78386435a9abc0cf01b2570444453538916429a86bcffb1181069642b935321ae2224487883910d2069432288c1286a192c49041a58a6e062422d80d3258a46b40d250d790724d4c444885701a621a40c492030eda1d5c86b8f2911bd4d4e46093458036005499ac0ed21914c6e485867f124543fe33f90fea13b070c0a7909ca607393c67382451d2d4bfe1b790a71dd60ddc42d52c3848e2f826acc483017e3562942c54b27054966249837109ea4d828e4c47b0c72568287fc70d203243fa794c36f001a0dcc00d854720d63ca423f84ef2392108431c80c2a4a303b40e04f4789c63d1a714d04d1179355e7148d57055e0ae4a9a4c9b8c96215a0eec1dd1935385e15492511c2e3862928c2a905823862445c36f001a007c00d801511024bd4445524ba496218c2a1853d11ed492e29a924a9473070c51c524b8a6e14c447a5235829e4b5290dc00d003e006c00a8070a40b121492351f989f241aa8dbc489248d466e92c8dee9ffb0dbc48592f5124523de1b7891525ea23fa47ac36f001a007c00d8015076a4bd443648f38a9223c637c91b091db0d348b248b789e61acc9d7487d88fe492a42bc8b711ea23c42ad936311e6)) (q (ReplayFast.packedGroup 6 0x26465485ef04f646ec199830d05f231ecac8874706be06243ca8f69035612e466191851ec62892661ca210d0e285247ac1b7022619ac6a987011f7a16bc47a869b0dae1a7c2ca86730df6330c1ad42b5a14e072a154c2b51c320aa26a9c8510395330e0a982f2995717f42f385f30d36026e380809b01d254e400983e71955026e00c809901363d4430c8caba44e165c439835a98f732ac63d82b71d4e39dc7558c9b198531ee63d8d531ae6326c6bd4cab9c2638fc7268c9b1955385e008801701d10ad615a8e169a971f4498482bd0582352a190c00725a10c7e190831e9c0b1adc7d54de78322487a4c5c0d11315377e1c691fd2b5536969e280d1282d368629a84eb205e45b267dc67f287d31b61d88c6c8aa70d3c2a9400180560002365c4eb0d95073601a81cc80df14e40374cf797225422679c5331e8d326e12681d086fb16ac1be4abf8d5e2afa645c10927ed23fe1f3957e843f087c99c48f58cde5542380c37311fd07d638088f482bb05740fa40d78e0a035a114c03b04513206135934a84ef09dc96d4bf7813e508a405c54b10152ede9b2803297274d9c0194b91a6da00ca5c3c0331f110db624a93c680070db400149478a96529a49fc4f520c9248e2768ff883a3181c0e849158a9e52ea47fd4d10065021604292a691eb1adca4141f580f207d2478c549252123862a6940686fb00d41be48d58e5e420421b48cd8d62172c98548cb88c25512462c0ad0a7e3f9480c9063032e143409b873e91831d4c3ab8f690fb2526a44fd2d90f41223619d940a90fb00dc8f648738e0246fa0e6c5ab224e07321caceff1c9e085463940b380860e5420e8f4d242500be01783f701f202ca42bc2b70576394a1c5c54b071520c662b82071c5520be7028d4c9047379c1fc8dde8af3169c983450f99c23be41298e4487370cec1b240f3810246e2052c1c9289101a67b480ea8067215c034803301e602942b587d31ed20624075c0d9277d02960348033014a03cc0758915117a208cab7891881d7215c0348033014a03cc0d0801b002a2d440758b510d8245841cd90e30a1d0e6e5a886c122c213ec1cd833f0a86482441788d9116a19fc9b788950af120be5a88f2887373ca4069800d00360314ac288e083530d447f340f3814a00cc034886d01e655bc43840f3a17e2132052c7050066068442b80a510e621f4875818701e606a4428844f12fa24fc1cd8831105e0f7ca3b8399170d214627d918083532ba405240f3a1d621f4429885108a203cc413848b25fd03ce4398187001a007c00d801501a648343e0877100e206a485f834f10e10296019806910ae03cc0524829831214461ef845322bd0296414836f0a2221c40529489121604dc2a688d48a230d3c44f8511068a223244fc34f0c6e223617e90b9165e0cd44244511869e226c35284eb0df2144444f852f111a159a44fc6a506e6124c29681870349144635286f90a221ca433c82fd0d9120a648c86a510c606240d2c1210c7a222a079c01b0066068400a80f3217e215c4149373117a00cc42b800d003e006c00a8f8f034a01c2414c1a1128d208e92c90e311fd0dae22b81a58a6e03641a5903a806706942b080690d82053c411803309f6440c35f4033834a00cc1b58033034a070c00d8015266a22f2411c8290349208617c90f880670694414803300d21584360801b002a053c27a92010d7d08062a688f08067080401988f100d21a9442b8821113e21b2410c0690aa30d348ae4201806646c4373806911e220a4491931b040221c2019c52f105206442b180690d82215c006858f0b26007c00d85890b02005441086970aa20fbc01988c110da208c1da48c18d4a227e2b5888d8fa640b4445c64b10f70d3439a48238cfe195c3258f0690430dcc2499395105201a442b88231042214c05288d890470dcc249939509d6242c474887120ee4afa019c5930d82160434b88231216248c98d8871029e37dc01981c3107d21e6aef929e90530d5c0c8801b002a053c5469250834b007c006801500364e740d2888500d242fc4488829111a1ba48638842905320a41b788430ad61f547a2887921b237c444048798a9a43644404829a17e2244352867909d6210c17e8fdf0ad5080619f8ff4834b01a417e855b034a223442183370a9201a4360836f001a124c00d8015040252f49ac8f4f02da05acaad8eb718ae20a407583451916346407b8cca840321cc0c388430df215241b793870e4a220419990b0834b01a4360870522c201a40068493003e0dc400d80151102210c19f84fb273a4d844488101869a4242034c20100d20694080800d0036156c00f801526c64e72034c1a50202156c9b1806890e7156c1b984930a92461a034c1a50202215c8fc9205116a22c4228887311921abcacc951d21ce19140a38069109921ce8fc88b5240a22c4612882d069e034c90687c10ee22134218c18903510e6e19d86a6820304041cd891908620d5445e4431820206941cd95d712310e6e0808201110a1cb40d288570b1e006c2c48015117a4d8c079865717250806080839b034a080445e439b838a0e6c0d2843109f241347ad800d0036151c062921b20f622d2218c4f9209a20b21cdc1a51bda070c080836b9ff622f208ec547038e3d6a080c1a506d615840809363073504060d2811d02020dac218882190ae) (ReplayFast.packedGroup 6 0x1f3c5a586fd168a50bc4ff501f8dfe11060c8856106ae464c2208f2a969317ec59fc083223523664ff8aff0dfa2d143e78b4b0a6e154c1a788d9168e1acc19b90d71547473c55148d98dfa2d143e793ad1695235e1f384488f9f42fc57f46fd95fe1f3c49981c90df91f3e3e78a5f20fa27fa37ec4fb167e1f3c52f86fd22122d2a37ec7cf14be035c5a3830711b2235c37e47cf838a28f45a4901f0f9e2d2a59fcfe316911f3e59f87cf1265407e0e2901f11594b96a708994a213035c5a38b3f2a2e24ca3e7c7cf22112cfe1a686e925ca43d489b8e1d06ca2d1c5a2864b0f2a2cfc9e2907b038a297a972c33f13fd1f3e322864b0f9e2cfa884d109168a071c96dcffb15fd4b661a68732a21327fc19f86e903864424399915d103e2d1c3cf8a3906c60bec5514ccfa5b2333c7178255194d333e1288253199d4b666718e47049e3b5a8a2c35101b2451296ac31925a72fdc296521789f607140a7817c887f0174266852d087e564a1bed21706f94b463299494a58b1174975529999a63b6c1268e869cf73ebc7d84e25a53a0f8494c4e0783864b1244bc2fb112d327e7038e7b193e091471252c5829e038c89c47cf81c611dc22487cf0a52548a919c0330aba48ca959d201033d4a9e27a8ea1892206fca4542af855e3a8470f82c51d5d4a8e6fb82cf1a850abe1578e2b05723b1294fc62f0c6a4bd482d8047222e484a64dcdf3192e36e464d8de2a533001400780caa52301442e19298a4b3131c26485d6a4a71a7463f8596a4a31be4197521f86e6487a925c37106e6111401945e38b0e178c34e5247a2ce111291ac4c72941459e8b39223088d32ae4d992b3141907ae93381ea95ab1b5c3014acd8a7232aa036c06d15ba2b5422e8acca43f0dc48f98032a413226c3d452058a4e4bcc37b5201802e002406551fb8922574233bc71b0e2e19da8f9c477088d47b6005801d028919de33b90f0a37f140463f8fe9299e54da0b8c17127864e028dec011000a05128dcc4f51b7946de1f092f29b7b15348508dbd15b112ce2a684b2a09736f48254fb1aab23ec46a64dc7802e00240614d9daa5e367416282c71a9936766b282cf1c55361e2de92209907361c6418d9c9b0f361c6e382051b1d361e104820d1b0d46c62e99330a0c3568c77d4dcbab7e1be4139825d0e463cfc1978faf18a3005c6284d95a0c2365416582c11b0d36566e582bd1b2946be37c854f2969462e2a584f32095461e06a9144a2db152c8fd46b98dfe1ae288dc4ff22352a56aa78a94a2970c248a591b881531184916813d0faa3f94054515f8302452e0bd814f039544de1b287950f3a449e8169049151d43d61a68e89a12644f271ccdad05e5382e87a888c855f0aac1578e5299ab08fc91181950a5932de09781449947335465b8e0b049a328a65bc253048e32da66accd51c720914744511593760c044f44e07993e09341298e068883133c22050fb8a9a503287cc7e306c5439e27e86af2229435e17d835ea18f133c307905aa11f150c89b5081a70e408c7dd507b88e644c283bc337027a42947a1cf4324e5379e1ab8de6a0cb16940188378a0b30264076504d8cc2198c1ec503b869a0d2c52e4f0b8b420854785502f8a9e109a802c10d254536d6a9586da9923008c6488db5048a36427fcc4f309bd32362a591189047208c6464ff5a3da00149514fe78eba12e4ae44fdf817e109a7dfd3a511753ec671582ad1c3d3eae0fb82f49f13054c6d682f685533e241544f6b89e63daa661c37100662e4c661865508993dae7b586930db53e3e13e8da89f1305b4650446586fe119273bce7705ed3dae2d885af20953d8e3e9950c91874e944614f5b801202227a6c5370f413d2e19c8ec69e8f2dac0e28a729e6f425c0be4f298dc2060485a82b49e1f13d47df4f07829e07140dd4eab8a861b9c28b8fe52032066c87d870c9d4f0114a9f4ea38b322c3a73bc3030dc939ce1b18a8b23e61e72726c2c1057e1f7271fc5b11d45386629084910a2637947c183c7084d384e16c93369af7124426684c323d650cc01e83d89ae7124426684c307ae0f642098de49a9700fc9e14bdb8e36352a4c8c491092e26425e9c0370926125c048946297932f6c5e9824b17912f6e128824317b5131626184c49adb0cdc81a4d57867e40126a9c3391ffd2c9ea9994f5164d352e2da952a9a9339cc780820f18e9330e00a801b01d1026e9a0809b036e044c23981ca995713948474c7ba9e23c5a4bac4ff010e406a04dc09b036e044c9a090a903950ba622f8f6a85c31454222409b85c206dc1ad809b2682157408990b702a6072c42890a709f64b4c2b7851312ea060463d839d24a60ba41e885bb0b7e355a63dc05327760224112869b056a0c346ab47d18fa2336c77583f71ddd25d608981b70396429c70b93bb028923d61d78974887f1574266843f0a591f463e88ef907e6339a3e8c3f107f23382319cf9316a90b860db81130396429c0db835b05c2044c380809b2682157485b8179060621442b7829b0d36144c28a88732af24bcc02e844301d219b400c863281374d0408981b70cd6198404d9133098e41ac0e542b58fa2352c9848d49058a35b204dc1b702264d0433586610cce354c15a88f519560a6c9dd953f0bb2385c1a480cf0396051427d90a92bc615bc1c7851525e61114a9c809b0122))) (q (q (ReplayFast.packedGroup 6 0x38e2892d3571ffd3d6619f853d0d0e543c8c84d6b860e054c35992e48943442c2504739963e0d0459242d58d66054c183959b05e1062e1a68a5280070cdc16a818b2ad213ec00190a920d642fc39c8a4e9acf0d2c7f342d5814a062e0018d6705aa35ac09e90bf0fba062c33c8f2b868a4a1a6b5c003217e2c6a16ac337027a359c0018d6b1e563c5c3ee87d50fbe19e47f2879f214a065c0c3814f066e4f240558fb705aa46bc5624f2b8006359c7db8b1a9ad72a346b380031f6e25ba6b4c687211d359e85f8003251a3fbc58d4805a4e6127c59b837509fe020c2388804983f293c33d896e957f0d0c3cb4739961a25bc2cc8b028b570cec19f89568317062c19d8ac4831714f458d84e303164a221e0d36722490b5658d89771605062e1a58a4e818f0d5c795404d86ae0644198400389324d9437f91c10006160c2ca936b157e1a7c331939680071bfc8e0865d2a2a4d9424c83c10dfe47049b990b7266e1abc9858abf018e00cc32d865123f202942af87390cc60a6c0ba816d22a6144c28c957900062af41348259065d000e357930b05f219e4aeb83490a7a307c199830f06be3d643cb8fe50f163d1409e8fe7214a0b540cb84a10946062c2d584e5288a0ea402680031285307e357930b05f219e4aeb8349183e0f541ba83370a7a0d7c3cb8f4526d9307e28086af0932377c19b80ef027a359c6b48d6b19de013c60f5379806e32a40625373818e00cc37d536985f628a29b2d3690a021abc9b586db0cf2575c1a49364a6d31abc9b4936b2326575c19b85010db619e418382f906920d7c3cb8f452b6a29329b6c13d09454dae37f866123814da637f91c10d5e19849854cc386e6330a9b3c6550065297e52f9062a6cb0cdc7f3c189214a3f9c3f943c18a021abc2af814f0c160714abe88ad2aba11b4289851909be06e41e08a95242d297e52f875ca6bb19ec52653578cf22cd2169c29d05f60b4a9a5c13728610d661ac95d6a4170f7c06c920b097e46329a2c79706bd0d062718340a6831c1499ac97d12ad4c2623f94c0a60f035421b52ff96a241f449952dba17e2dba922c35710f1481621f84de9f2b0f9c30c4f27831256dc58c4da580723e540444da3a9e254ca4bbc0ad11950d0e80c8fe512ee14341a14c8988d232247189204966b0c1c3599536964f070c6ed490b85e64c1c00881fc921302aca30487b810e452a42dd3a5172221ea2c8c591004107c64858909004105c637e81f113ca216c0b889af166a28545938b5f869a520259ac35302a61acc183933482e324cc2b181a10696072c0b88a15217e28649e28c2d0fa62a4ca7a89c31e9227ca0b8c34b296228242ae90bf0d663c8c7f88a1900ca00e46d2846313e60e740b8485b93ca216c4d788d983863fea42dc9e5164e0d2c42d8a1509d64574616889b142e153c31a82fd0f520d8c33c83331e4d216e4f2885910b61404359830710f6285c29a855306960ce481090d70cf223644e1487b860e1acc81891bf1b4642da148c5630342477c0e58fd883e31bf4552887b03e20a4485f8b3496970cdcad94b35966a2dcc9848b74966b0d3485c92ed16e11dfe8678aba852342fc37c829103223fec1a981c32b2a24cc3bf8b730ad60cdca59477f9722153c1a690b90a6e0cdc1b2879d209253d42b48b3108b618c45ad429194ee0d3497f41f1a5b642fc18386b30a02054c3bf8ffb21920d4c80981c3019e0bd4151893303e2016c4c781fd0bfa1b8433c92450b760a441a68b75169653d48748b3526b62d7a5a5c33f02a61f543ef908f0f3e1d6c09b942d2b62118c59a429185222dd419f83650f2e1e748479049026e53d4a168b3485230a4419f8ffe85230cdc1b287950f3a1e14824829129ea19143258b4a8eff29dc1a6877ea5b74b6c815533998fe32ce8e790c906a632ca99ad01305ea0a84983c50118fe473c88d487b90f64c1a8d7c345235d4c1e9838b17162a4c2619b94b315754c1e98395bf0e7a292a983cb19285e2c5297fd0b914e51cf639e9192a4a711ec04395d4a26f0d3489b477f94ee4bb453a474d8efe1d3243dc87b24a62c641a68337226e2c5a976c33f226d494eab18a4a90f74bb437c90c30d121a3c5c8863510f656fc2a785010ac60a6c18485fd239e4bfc53b8909032234d492952ffa39e17f418486f90ac64bfc0c88d35237e076c005801d03aa05147d852ff86b6072c1a68ddc90f756fc29b82990ebe21ec976c95310fe33da43dc54f0df20a649d4887b25da373471581c303be28aa976c2fb152d21ee815833309061be4861863505f21b5c336864510f629dc0c8814f0386036c9fd8f71192121ee1b487950f3a40b48248567096e21ea6d1c3e31b454b7619f8b16a5b70c1c35993a5068a2e4481890b7237e473c1f1829b1b4718d42a7848320fe368c210511b83fa4cc400292dc954b0cdc0c4853706962a925a2d11b2bae2d1458c511b866e062429b910986922a9284fc44d00653ca609b86791e512d2e599949f16b92d1629b818906a23c843748b16964f42fc50c4aff8faa5432551d0bf14ed297e7b4920293ff02dc84f48d98bfa1b823e7c0ab032d1bf637e88d925b6297a37ecaff13fe0cdc88d9109168e1acc37e82fb15451bf635988d914be1bf45a287cf06c61e740e19049126640c459347cf8f9e0d345a5511b95fe44241838b46a213) (ReplayFast.packedGroup 6 0x33c5b0847725a2165c32788d685ab19ec4cf425786964a220ccc4ff287102a616a8501015206642ad91f9184a095c0c4834f027a0cdc7f390a51eb219e43ae8b35210e3da49088431028e033c39c93970a9211cc01986650d5a152487586f912fa1c844ab90f11cea22bc7a188b28e730cdc0c490a50eba1eec7b48971160a526483b8b0f1e662bea12bcc2523f2095c57890eb0e0a25f419b813d12ae119c51b8a471e862912233c945128602c47a142578932095c61291f9066e04f45288a470eca250212bcac72b36128a0ccc0a905aa095cad384670df2095c1a78189027a0cdc7f390a50cf21d747f28b351e56430c7b4879715862c0490880b120ee12e40cc8af706ea17ec88b8f1d15320d82353c5010612473c8ec84dd1861119e12b95a7069e0624280833708ce1acc1838fe7214a3d6433c8fe50dc21e5c2fe836305f62aca233c34f1eb22c7212bc49904ae080c23386b3060e40c459a867909460a747f7853d14ae04f419b82fb09ca1f2a251c3070a0231fc0a986b31215119e12b919114a229341018f170fbe1e7c659833b29e50fce04184892b49095e12b86b3166a473c33c8fef1459095e5148309239e469c33c82990396475c09b900f1499043e24091a70d4619e46ab40a985aa000c25180a9060e043c58f95c512fa25cc2d586a6821f02a418483070946043c19b818909c61be429e813d214a1fcc54e87610ec63f9433c87c70f061f548618f2b093e0b6c5838ac907e20fcc0ef8256821f02a41838a528153128c38280a92b8a4e5c4be89570b562bb4087423d861e0c4c178410f88ce25ca054c7390d662cd48188679015206243b384e3066e4db459a407380e6043c08c807b212e3e8c11e83eb01411d9e59c813d066e3fda054c0a914f91ce619b8b1f0152062439c90a5153a3f9417d936526891ce60c484e326da469a054c4a30df2223c44891bf027a0cdc31180a90a9e2bcc86183e3089e19e4213876724bd02a609e8a65239a02a452e894d09123632251c8e7060e128c592833f0d0e4d947f344a3860e1ce4612897323f214f4541833714ca04f434380ad032e3d0c3b08a5d0f8e1fd424285fb094605d4a2248e78a02126469a86b302a6239c2ad8ac7216e2cd4acd85ef198f0bcca9591ae91cf331c47395a716f5239e4738cc69a770204a184d35998e062439c91f91b6e4a3268bc189153a2c1c4b98afd21aa418a663ca83067e04f41a08a7d23f230946db8a65129a331c52e48e7867e359a46dd1af05e919de1a588e685ab000c16a867711b52bce271853d05b644ac8a187d50cf20dd47f293668cef0be468b8677219a3c5a33bcd1706120c1c57986769a2f0c2418382f90cee28f468b834d027a0cdc1af87971fca065c05580ad0ebe56fc5804d17947a2c7a46dc00311b60b52663c0ad1e8531de26c85fd24a631da62ac2fb1539236e33b895111b634d462a8f170fbe1e7c1a6839b19671d7c79586791fdd315607a8a3d069a2a646598345027a0cdc7588dc51abe06dc0b58dcb1a2e315407b8cc695330bec54c4d35a34e19e47f791cf0d5a469c2fe895103221be42808c7f147a22ec45e90f1237e04f419b8d350a9e2c0463b80ad1e862bda4a8c50118fe053c4a84cb381ea0a6a46dca3d0cee064446d8b1f15e703d40548b072b7e0a6a46dcb1f0df2473c8d384cf09b219e409e80a922562c1c231845b0a9e494c8628af28cef34ec51e867711b60be4183834d12da0cdc81c4b87816225fa46dc14f0a0231fc46d89518d6632ca46dca3d170e254446d8f2a92a31d7c19d896d1e2e1f7c3cf8951069a435a5c3d1a711b719e47f7896c8cef381c51c88d92b82570c1a4819101be053c0e180db147a14042b091b305f20a5c3af833b270240e43af833b05f20d2424c835f0f2e3f9409e8b87032e19dc05888da9a77053c2808d3b12e61acc18393389b130d1414d4d3b8322053c28081c314722364ae18e0701be0a5c3af833b01b606442b084990ebe4e0409e8b87118e19da5c3c30f15221de469d8d891bae4acc1298c868cef00cc7d086230c5e416c5c3830d0e36421c33b4b87a4a22ebc69d926b170d3e860118d411f4232f4648538183221be4815854f0c6a0c3c9d493fb192146ce0e18501022246ca16ac49905aa1eb60a781c5115a14640dc957d08e646ac6f68a95242e47643d6537f8f2e40649ab8730a1ab43549bd4f5d8a26148421442d585aa3d7295dc07d25750b5624c835305a93d7600187391eba305478b4f5da3222c726b4cd691eb9424e849888aa1b7035486d46658066421c36d85ef0cca1c8429186f700262e1a9bdc45f00ce4b5a3b2c687015a1d940cb4f439e86065a9b9c26f05354db633c87f2a6cf153c31a90c30e46149c19993668ecf1f340518766a6d717ec27e935aa6cf52342144993869a192c4c9888aa4cb0cec19f8166880f101c0644fd7a40a432271cc3611fae222a0c6c307029e158428081c3272638e40c692649327264c39953658696294a888c6b322214b968d782f28d4f1c144ab8a3d08ce4e5a236c6012af60c2463b4467889e294c0c486a71622119c236928d960e41dc57e5035869e40d26b6c34f027a35b28d7c4df0ba655926b3c6871acd46461a68f588f9f16ac3e789569ad304f46b4509d8392156c2658e39829e140435983071fe2265484e84970262)) (q (ReplayFast.packedGroup 6 0xd4c86488b7128520ae4618337069a14dc56892890f2a1e7425b902d20921cd484995330c8a2c3c4a38b048963230c0a784f3092206442b0883b12e21acc4a84343867e54cc1a185730faa0dd409b90192ad612c2405c33f226d1f5e448875c8c134e9441545918b221f7a1fec3dd09e612440c88561029e1f5c7df8e2907fa2c74359835321920c1c17884df05ea016c15082a30ba63e5c485875d169e1a4c0208f5116c610fc07284a729890ff67df87d7066e053c2798491032215841fe86b306a6432418382f50ba63e5c304875c87fb1ba42a1834d15a238743ca87970c9640b47f287ab20322c2c89d8731180a1a8c33c8b011f4e02b48318af7032e142c22f813723520ff23ebc14f09e612440c88561133220d4419896d0dd21acc1a990c9060e137c17a82f100b617541508f97069a1d7433c86930e623d44403843f205a129c97d94312576261a1eec93307ba19f60b88c152a650f760a7850116da0cfc58986b306a60c1c17a82f105420a8c4c783dd0c1319e439888110b231e7c56843dd829e140437085fd22350d0e056953312ca1f5428587ab1e290d0632a91c080fb0474001834100fa0cdc2b084910df206442a6852d07ba4bd41ba87b5026e254c279814f0c120d0c33e8590868706442b0834312e519f60568f152332065a2c8c69104021be44a990c311ca1642304c20112a6245c2c843438d663f5a03ec337000604741a0956312ba01f41a18461015a053c29b84f32a6615cc3ea87df026e3f943d590190eb6418c285850d07fa0dd425886790e1a2c941a986088687053c03e85372ac613cc2488561134225cc3eb86b306a60c1c3ea82f50686259c14a91ae80fb558c33e80cf107a053c27984910322158440586b306a622dca47830709be404c17a805d05420a8c2e9890b16ae20fc07291af004201f40a1914a907f124427985d31216137c1cb80cf168636b422d90ed1fd610cc3498adb0a2a145c25385970c4e08ec43d930d0c31202e279849111922c944638b071016152c45788d71622137c22d88e68cfb20f40a784f3092206442b090c910f2232459288c7160e0d24405854b115e0d94588867d0f3920f60a784f3092206442b0898312e620f441f86b306a60c1c80982f5054626362e9890a92bb0d04ab184f3092206442b08919122e2c7c359815b12a30d4c864894389be0174183901305ea0a842e991af0eba1a4c7a8843f094e21ec0c092bb1b59242e248880b0a963d44ab347d7907e20f427985670ad213a4227845312f61f5c4c648e7872e10ce29b85690fa610cc3ea48d78d62416c7a8915688671eec46884328f97114c3e5929491a3124428583dd1d5614b2459c5cf09bd22be86287031ea2416ca494897a49215a21a0c34112a62c641dbc30712a10d0649983b72ac60d045b78b190a8202b423085732a66056c1a981370faa1f7c7f2875b0a02182618394ab1d3d0ede19f956316e904766f6811d00060edc30448918cf20d347ff43b7876e0cdc4488537029e28e40e188d91c0e3f3406d80330692225c1b18e730f2a1e74374902d20922c3c2b384b71115225e17c88970ff9224619b88d91472070c7038fcd15320d241b18795205a2c74a6d8b0a911f14640c390848ebb1acc1828fca876f0804348875d209e0eda402c64b12c64bea304c8050dfa182446c8e070e562c22402c3ef02e2182646c8b12823b047430481c71e9d1826001811d2ac6427458c45918f6a1a442a684910ac2064437c87210c124a7a1dbc4910a9a1ed497a80470282053c0e180db0ac2064437c8e0701be14b42c883ec823b558c08e8003076d1d9e9d29363060e1ff21dbc191076e1d9c0a78a3903862364ae18e0701be036c971834900662c1c4638a9d1622008417d845302822bd48778afc8f9746d42b4476791b22c7a1dbc8d91631047608e83b68ebb15840c8895c876f0fbc00183b7172218d4ab183410d221ed4a8084f31016430c8438723026e149c37b833320fe245c46880a30a6e13a48fb8196876f070c14b926520bd0d060b88b6e85ab29840208a6a8153139422883b68007000c6b680a90e0a0b540018341027a0d344be87668153000c3e580a90eb91f2e0018341015244041a48f590f951fce14a83468f9f04dc0cb47cb94fe440c59047838a8e4c223b3c9570f9e2b4c1cd42d580060d0405482d512de440c6b6894885ab0cdc1a081c909f63f8c00182d5069e0624001834101523d648528b211fca560c3cb90d7156d0b561a081c909f63f8c00180a905aa1d768c88a7e85ab0d040e48003015223647e683491eb22c82001c337000602a43ae8a8105aa000c054875d150206248528fe50f2e2c8c1a0958329e62ae23aec0a900060d048818b2286830cdc3ae8341069a138c29e928886830d043ae80a90006569c5404341866e1d74271853d06820d3494443418eba02a4001813d06822df459188d9133e138c29e8f170fba15cc3ea867916aa3f947a28197093e028c0558375238e2bba3aec0a9000614f45bc813d066e0d347ac8b770ece29e40c490a50eba1d847b487c701d6480c9088b61132e12e4402849f19262d323b3c1910152000c5bc834d1eb22ddc37c8337027a2c6c46c899706ca1e543cb902d1fca065c7ed80ad25f61ccc5a68b610c8a1d962a7944c8e730d3c527466583122434487843101d6) (q (ReplayFast.packedGroup 6 0x292c0c483431e4e19e43b588951fca51dc831895712fa4b721a1cc2512660d0c19985ab250e4b721a1d1f90dfa1664584847310264e5c58b42d3984a24cc8fc86fd066e0b4c53b90a90dfe4704533864508690b4e2cc8b1921522c2214ed03f1fe506167a881850b2d0a4633e8796831f1514aad89710c1220b48f141279f46242a039c67b126501a603e806900e61a4459a87b5026e1a442a68127031e065c14888c703150a460c48537069e3c8441e86e721e5063e43a818ba5ea1a441b7811989e6421c2a6906902321ed2093c7b5026e1a448e5819715322934a07833705222c7a08cd29f0df242f2039c06900fa000c16986b3031e14dc0b883ef053a06242808153274a0c1c59a91cf18fe40c434491fd066e01cc1a78553031620f41b1813705f63fc40c08899024e046487887d080e70cdc16983430d66473c9d2829d03121c147fe8073155d0d0e59a93a50a024dbc820429d831e05c41f782d30d66220443f8337060e2cd48e791bf206228ac3118a5523fa0bec761845d1d7a373475b8ebf07f20d145678cca831f0b4c359870511ee29c447d83370312473c555807385f62cd433c8307237e1acc8e781530a02128c14e82a1132a072c42d86fd0a82063c09b807303010b4e589853714960b4c9ef83370686154c41e8363026e0bec3538a9686872c4c58c82d38a021abc89091c32a761934328803307ba3fa487290d085230624ac38d9e832f1a4427986af238654c432c86da80d301f40018069032e0a4483e800300fa01a40cb8343217e14dc0e5833705a60c1c2b98591145d15ce5418f4914b60d34ab842d380fa000c0348197066e0a441a18573217e072c18382d3226e28c42c8c2fb1b990b4e7f88137066e14dc3ae8f490cf2423c3ea881728121e8425b8a5d207644ea148c343217e14dc0e58591066e0b4c4d08ff105220d3c09b8fe511d50b4e19b86b32b9e054c1838ff1052204dc3b08fe50f1a1f54a0484b909d2369c4bd83491e9243b417889550cf20b4a2c8c3430ae642fc29b8337129a252c3748591107624f22c8c94b0fae25322b9c343039624cc19b81711fb215ca1a1c343217e41f44cd881313310d0e1a18337039629ec85f8a7d1fe204dc4158a7b14fa0cdc3ae8679211e16421a1ca710f5a2db20c5c18b1265065e034807d00060cdc0cb41ad8d5e3fcc0d690e6832f0d0c0cb88c30cf6202a1a1c197066e2c741a18813163d0d0ea8a8ff32bae2a6432a8349115d065e5268a4b0a6e0cdc280887b128221dc528887514a60d0c52388c90fa61f543dd8fe520323f4c33c9053209e462c4478137148a0dd4602819b032e118c524850b22b603dc8cf48c98f4243a45228a49116f17ec232487baa2a3fccaeb864d0ca20d24661887a901725ccae78970835b0fcc0d6418b92ca05c2034c07d1016062c4648069128e0c1c0a988b7274a13cc19b8299069e054c0c4881315660bec3a3903521ee033c06c81370c8a2d8c0c093ab08ee01ec80b4069954a01a419b830702a61acc0c484f309222dec1a5854305322ad417d874706be03643cb8b651fca15740cd84df026e3fc409291ba9193062c03e880b00d2239c464895d09ba03cc09b833711c9232619b88c911ae2c7a473c80b0316239c4a8895d928e2a64ac48b1c92a313cc18485fd0dc219e444a8b1d128f0cdc29b89438aa60d3c1b248e7831601f44058069066e0a64464cb1f1192239c17d932691d7369c3ea95ca91cf14dc0c4936521f123961a7883d0d460d3c0c48b1d0a86419c89d48d789ba4b3c079813723be2bf47f284e915fd232629b81890fc631541b14891806611dc92543f389e61a4c2f786da831701f4405818b11220fcc29b833705320d348928a2f05f6432c3ca9289205a12dc274888b14b62d2453648b78066157445b43f38a6e1acc183833700d2232451882fb219e159c2b484e9089e297404185fb07e6438487648c980d22a0c29b81530eba03cc33c84a9026e44a433e8a5d0faa13a42b34891866e01a453d8a7d053220ae51682fb069a4dfc1b1418b80fa202c0348a4d00fa0cdc4158a530316294429b86e926d239ca415c33709e60c24529834d14a217f47ff86790dc21a8c967882b20e90fce04185fb23760fca034d0bf11220cdc03488c38a6e062488495d680d306247f995152bae0d2432a8337153201a2457c18900d30d8c58580690f292246a8a95d706923fcc328864d17260cdc526853710f74da41b1879d2092159c2748a4521ce1a2c34988750b2d20fe32a8ff2905713a4522482982860e2a405c07d0006202c29b83370a0220a485f882b107e2dd41a7855306c60bec5568081286204dc41ed1df1b4e3f9441e483f831242fc29b83372b9e20fc557834b0fc6435a41fc3070d66140404085fd28621b8409b86790696369c33e883d89722bfa415c829217e14dc19b8a7514ee1ba44158a2b10770bec1a68e72905742fc53b83070d6614042fe88910dc120a65a28a4a90172db45388b130f5b204c96d467d867e423a1eec1710a6e21fc41488ea80fb0f7403e45918f2e2b42258c6451c390f76af387ac876f553c31d411d9fca40647f6906280fb01f408e800307ba0edc2a6869112be472c14d43b7926619f41db43fd8b2254ca1dbc3b716250f760c8807d023a158400183dd092213cc1fe814f1016230c258882b0d66) (ReplayFast.packedGroup 6 0x154c1b58337107a0d8c0c7813705f20bec2a685118302020455b436b8a6e13d4020854b066e20f41b1813705f20bec2568fc903020dd40328081233e2a8205fc1890a6e010405f836b0a222d521b5d0bf010902fe0c485370082021405f90bf15de0d2c3f1839a817f120c0b8854b085a00cc04284f5092201046ac80bf0c720e241bf84270a36149c294857306d62cea2b9c355286a1aecaca903f05460b4a251c085008242fc33b8b7c833703ac29b8041023202140b88949066e42fc540864b03361924530419b869a221c23e957114b103ae0208119010a05c427a890f121a265c53c833703120d2c0758b6128822de44098b770df207d41f98b4d0a8210cc573834511c219943b58f691fca1e540cd90d7026e34ec55844338a8202c4a3043f38a9a11dc31a90df2232301405e8e251f4503ae08c804114f2062404280d901d61db43b887bf103e264c85f8b78831f13d441e8363026e0be42d195e8828f1af487841198232021486480cf0ac2054c0b884f5092201040a38537031e0fcc21984a3069a25dc46e88df066e44dc9448b5309d207d4594911d0ad311bc47f84ab0b2d128e0208977168110ce1f9818f028e14dc08c819102e212442a584330f2a1e5c3ce902d1fca41242b38f4d096e128c86286e7069a155a251c041165a0d3419b8fc921ba155a219cae302310fce0c781470a6e046404290c9019e0ca622d864b0e1d063e0a385370232021486480cf06a623642b0815302e213d42488041106e20e40c78981053a2624194844f08ba25e488e8fa7073a23fc35b86a70b2d0ca608c81470a6e0d3419b85690fbe1e7c1b2429d8c961f2a0c7c839106e033c0c8854b180a0edc4c4864b0e1e113c22b897906fe012c3b094150122108a0a3c119010a432406788d90322054c0b88041121e24344cb8337069a2b443ca87970f361eec8168fe50eae264c5b08c05169a02b483181030a1a117c2ab8b370d463e9a08cc1190a6e021486480cf02e201040a38977010a05c4020829d031e51045aa418f832213d4248854b25e20f84234818f218a4bcc490891f1ea10a760208171010a046429b81472192033c27a8491053a2d545a0943526c2116c3228397112d0a7604288d92192565c01981710232010429b8147066e033c0c8856102a613d4248854b031e2da422d8feb15de0a745be86f903ea4e541a2843f07c62384194429d8082116c7f58aef0a9613d487484330fa61f541cc87bb0eaa2cec0a187612391063e86488d90322158437f843f26c1051e86480cf11b206442b084f50922267c37f943526c2191432a843f1312152c3e589808233021486488d9032215840b884f5092201045bc89970dfe50d49b086450caa10fc5b0854b07e502160208119010a293c83e896e8233063c396817109ea1584020814f0d7e06440428b1b117e25bc29b8337069a44dc5688b2125121e742a684b709d241248498af92a662c343188b02810b01040c7829d0e7205c427a81190a6e293c2a98337107a0d8c09b82f905f62a6c04081812376051c04292110ae62be214ec18f0e5a05c427a80410ac2053c0c881c301b60a7435f80df25c60504251418f8cb2063c19b8041183d19660c780410cb22c8a3b0c3e51f920dfc23d814128291d562a58fc911a24be459d465982e2491406781190cbe1964020897712dd1a9ea63943c8cbf064437f83572b2a0804a434659808249140b88b0303220d5c37f814f0ac213d4248854b29f610fc1db84df2732379c026825b068d182655f93b2831f05c402081190c12063a2c8d2d107ce489a0c7c041031e0d2c0c4853702e21f8c2c8854d12be0e6c562460989ea15840a7819103862a3406d829d0d7e037c971891f216505c6020800316d605c419b860912662c5432c83fd16e519660018171008250d432a90db16b518260208003066e2dac29b8171162a236453981890c12250c5b94609a86a19542888b5a8b3301041a692ed14fd16460208a4f0cee2c822b9cf6909d23d8a251c8bf004110d60a781c301b63cda1f9c43516990f764b58669176d0d0e1b88373213d0b4e0a98e7705e10a760a781c31e35063e0208a4e8233010458d407d8d220462034c6af07e61a2c14e4041800601f403482d3214e2bb417486910cf2429c23991f90686010444a818f066e043e7518b0480830d0c17486910cf2429c2278545210630948fc8941148e01042a08a4514a228a4033903323e24b5a020d1f905d21a441a18a470a823094853847312820c241a6810f008229b21a1c3370ab613e4251849105d20f7485384730a8a420c7a78c2523f20d0c368816d2af24f9400283a90b9e3fcc68b43438686345a251c3dd214e11cc61291f92a2a0cdc4b98b070b322c421eed0a708e6113c2a29083184a47e44a083dd0dfe198c8e043dd94ca29740e78a6e86871bfc8e0865f23890ba66d5959d0db90b4e61291f909f2156c37e8933015a0b4c54493a5060e4d8c59a90b71b6e31fc33c85ef06860f740c4889509460ccc2d5857305d22cca2b9c6f711e1128e0c491f90dfa418c2cc87630eae128c9cb8473154e4dec59544a3955a4dec59943dd86860b4c59a867923f20c1c6db84f915121bf46128933145629549bd875520321cc45788a74868747e41698c2512661bf419b8aa30312297a169d1f90dfa309449982d30e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f1c28680ad101a3e4c9de956914c5021603980410d3603d400186fd010a563c53b90a901de34cc5334085815a01cc020869b00060bf419b81c52ad22dd434086091bb232541378ae480e701cc87592072bce01cc37c870509de1514248855b26a650944be893f12ae16ac6de92a70cb202ac0588969128a42fc0428ac08cb31be46698cad0e36339c12392d5197d193e92e832c8c93165c35e92048c630d349d145e388c6227a2b5c2070ee503362c980cc8a6f492c80b40bf816e02fa288c57b0bc5128e2cd9332805f094c0174445841e4c62026c6ff009911060148f0a88670fe48324109821221f2201d1f91b6d0ea68718002873742e4001438b89ea20a21b6c46f11fd0b562b5800280831b0402042d3a3861934328953b00663fa2168c587131d074e3588db082ff05cc60d410f89ae41ba066c47106d901d66a580cc805f023401740739e9e01cc042800300e601d433c8fbb026e0d344ac407580ea0714528815300060bf403986a50a8a13bc360834d269e25647b08a6d026e13b49ac8fbb1e1e296c2dd866f2a5901d60398003067e43d2039c10f066e01cc0e28a8326a619ec4d0407380060bf400181c526a6043c03a8073169504e678991d080eb434c4a640738f321edc3cb90190f163f94039815300060cfc2a181c50d824584087854509de156c24888c50d024ef47c9867d0e161b1c28686eb0dda04dc09c861b0b361764446819d0c424d647dd8f0f1f92028c3f6838927fa47fc9f086730cde52bc3c4817f05a60e2c6d681d30692015c03a82d1230a310c5184073867e07149a9810f00e619ec529419b89b21adc8b94193869a4d920bfc19507ca41c2087c17f214e122c85484ef20d6071485f8971066e043c528417f8ada000c27790a920d61b04340817f026e19f43cb8b4a82ff1514277855b09224d647dd8f0f27c63e148ff86b50ce600147d883a92af102161a7800305fa256479d8893026e1e6425c8fbb0f6e5172039c941033625ca001c085000601040398b14810b0e6c201808509de10cc16a8fe321d650940c981c502fd10ce1cd86f9010a151416a8441066e100c03980410cf6293a1cdc33700e6010459082d50866100c039808500822c0c59180ad0dd20e6c568443385aa10cc0428545203d0dae06a836a8867100c0398041149e510c59044318c96258c4454403810a1514aad8073008225ba1f9c4911f923c3c3398f88871712447e4838b0752100a1cdc3f30f2d066e19f854303120d3c44a86e90cf23eec09b8fce831f05049d54073810a158c0208003031e066c5b884fb067e0e6c5a3944f25fa01cc7a3439b873601040cd8003010a158c7a38ffb14e50e6e0c780030082066c5b8833f03120e6c52f893287370294042436b8c960d3456890931c3a1e5425e85092809066e0cd82d5a40e02120cdc39b031e01040cd833f217e2df20cdc19b0736010421882d50cf60daa16ac04105a910c69a9808487370cdc1cd834d010a063c2189353086510c6020843116a6204c5304433831e01044ce8813129110c62a08085008202b433d836528c229fc3cb850d07e7150c7f290190f9e1cfa1cdd5e70109063e04285630082000c2a4818f21d613ec2b78fe320d6556c598844f08e63d1c37e893312b62d6a1b5d0bf1501064e0c98084831f0214277906b008202140c78a3d06d60cdc2a4839b284a42fc6f5436b866e0214277906b06d50e6e27795830f8a07247a08a3a86d70104042818f147a0d34396815309de152487594252ab63d040bf89890302252406c82f903121d1a16ad0bf133d066e8818084831f04dc04284ef0a9243aca12856f20d6556c456844f217e063c0c9c3330b561be4478418f808205fc4a4899f131226040c4834f01b25214896417f808234e41a6818f03120344218876b0eda3f943df9063165205fc5a0418f80820b520bfc64b260d05c631a811988f61d84ad040eb8fc210d205fc4831efd021605f907d023202fc07a81cb008202140a9817114f222244438537066e03ac535944115020d34568913725121e543ce8a7f096e13a481690490a9a296439a9533258e11bc1ce864514c21d8422240eb81ea10b406a9428817f010408c808502a605c427a80eb0a6e02fc0e58949066e06241a5883d0fc604dc0bf8362817f02fc0758537010a054c0b884f50336064c1b5944107360d342a983f30a9a0cdc0c743f38a6e154cae78041069a0cdc41e836321ae04dc17c85108737062429b8041066e0d2c3f1883d06c6435c09b82f92b5e2ae21b5c1890a6e0d2c3f184328327066c05f80eb0a6e0104042815302e213d41b5834d0aa6064c5c8843307e6437c1cd88a88867010419b883d06c6435c09b82f92b5e2aa20c9c0eb0a6e01040cd80bf06d6154cae7834d010a054c0b884f5066e4a145b3891b107a0d8c60290d7026e0be40ca8193114206021b5c08502e2010425190bf1722247c1f98b68833702fc0758041023202140a9817109ea1244444888714d60cdca208a81069a066c530836b0df207d42198a3f0c6e0d1447085730b2e1666327823b1f2915ce2ae86bd292510ce29b839b08664a248bb879486d7010408c808528821664540419b8232010404294411502221c444817107e6166205fc0eb023210b40cd80bf039603bc67c40bf8a6e0104042815302e213d405f834d2b9e) (ReplayFast.packedGroup 6 0x428482541cf88d60f84a3890c4833b05b4157419b8262067a08cc38b0231049e1c581268273124409c418380aa320a0abc311062a0bc20a5c10f030505267a8864e828f12444c6411d8d6e0a8c80940a788de066c7d3408d8c96115406a93a080e71af47d54041869a424a016c1571f4d000e19b802d05aa1f7c3cf95b3000500b6020811d00060bf419b80a7069e062400186a500e62a2c1b193b11b3e3cc428286f10dde1e543cb84b90292052c09b867926ea344c7f291f50b8206742ce802d011a12bc1d488f911fa1d0a053c34f1026062400180731222244c19b83a9112625647988b6d097204dc33c84f5014e414c5a740418736051c181811d00e601041a680030d4a0cdc17e917b14e213d419d81cb039e42b219dc0030d4a34ec0e7c1371b3d051e0398041028e28b20d3c1cb1b99051e0398041023a0d340a38a7b00060c041cd8153110a220c352833722f6435c53887950f32124427a81f5205a1edc445892314d2295c2b98568828f000c19f81ce823b0cdc19d90bf028e01cc4cd811d053201cc55a8003060201cc4cd818906961d1c1af80d90f2a2d947b481a709721da42ec85db167e2ce208ec33b008201cc08e433b8676051c1cd865900e625b40208cc300e60d2c00182fd0de6157c0c488bb07522c4c3a3849109ea15340789487037a033c06c83111616164429643f3823e046c0be433b87e60cea2a1c08328d10fce85f839b000601cc1a5918516390e6e039804114990cee0208073000629f48698b7a828f0cdc020814700e601049ae414780e619ec08ed0bf14f9010608e839b0081037e1a29548808304741f9804111b206441a6833b00061a940398e8906ca424c3ca8797205a3f9469391650c8a143428286e728ee24244bf89990eca261a020c191069a0cec00186a5029e0bf42a181c301b6381c29e80df1c72000c03982fd008223bc8bd814716b1150e001807305fa0d3419d83610f2a40b48b2850d0a0a382c4b643f387e6047229ec03301c6487a1f9c53d00061a9403981910a86432446c835312c220d4419834d066e0bf48bd864912661be41a2849103ea0cb411d83f2828f1ff478c81468a87000c03982fd032214f4352814f0a86197c45288a712c245ec0e180db0102037c0a38ae08cbf14f432f8345066e01cc593896c8a8714f42a1865f80e60cdc00182fd069a1926352836310121e544cc902d1c0e222c5b1453d80060bf429e43f3829e15841f9453d8a7a192418183531481192629e86490ebe0d141a9834d066e3b1a324c0730a7a000c2b083370c923fec1a9834d21fa3aec7638bf5156605d40bc826918ce1b9471d82071cd11926001926521ea059a29ec53d0c92000c17e834d066e1be40c880030d4a01cc54583630a1a1e543cb902d1fca349c8318645052a2b5c9a7854f289a2b7229ec00305fa0d3419b853d06c5192600182fd069a0d9c29e85438ebe0cdc1a280410616000c17e8eb68a7b000c039834d0f2a40b489e8b1c823b14f408e4147a5c6447a08ec11d0a8609040a340ab81562e1a304c0c90a9648520a3c6ff03221cf41ab8347144d04762a1811d11b2196208ec00300e60bf432481911232245c120814f0ac2266c055860916de124427a86592192047418186f903ea15346de92150a5a10fc91184df028e327a324c00300e62ad41808919122e0cec0a7804103be1e445b785ab0386236406d830b0ff916ae120829a8a8714f42d5819106a6047437c959511b243240a7856100e6000c7db8aeb12320d1419b82fd06560cb41b482a304761e5c7a290d916de12441f9c4f50a9a2384324411d86a623640c88561217e01cc19b80030082266c5bd82fd0d0235a42a1836916de1e5c24884f520320474847870d1f2604dc373854b20a6431495586b707e516ae2d58a8d0cb301cc58f460980060cdc75a45ab866e000cad985ab029e453c06787971e8a1e543dd819100e6000c58f896d21b21824589865f163918262a18073117622f480c8f4500064364340941f1626423c08e8137160230147e48b0b2ba62bda2d5c07306ae2c7a29ec2d50fbe1e7c5a5800287370d341cd44a195be459223fc47310a1119e77591db19c110c68ac8c29242d0a46273867f0941073e1809027227902c6a168dac815b1a8c180808590021b22039c073010a0ea497f8002810b02b4042800305fa01cc352917b12664bf40e4848b20e61bf4058863114e902c627d81c90ae2146497e86fd0d4a053c2658f0703720d2406793a316ba0f7c325843129fa2ccc1cb90ef01065242056c0ad0a921c1427d8085066e01cc51e80b12ab6460409e848512fa11fc2338956815b02140568085066e01cc00180b10a7a436485887c70a1a20349de80a5129502c60528932815b13ec0398003029e0714ab4910322020d2405690d90f9a1e7caf040ad800601044998b751e361a0409b82912bc1021607a800305fa01cc45580850d4a45ec37e80ad01621c148758a3d14aa25f44ab80c92766332c525879906061edc4918a2a816322ac039800305fa0214352917b0dfa02c400182fd0d4a45ecac78a750e6220443cf8b4a816301cc00182fd0d4a45ec881910106924e8c58b4085915602143828337000602c475a80ab266902c627d80730dfa43ac51e918114aa113c23981cf14cd021619b8003010a14f486c90b11d6a)) (q (ReplayFast.packedGroup 6 0x117c3438eeb23fa3bf2218c0852afa121427c88ab220254a40a788ad038a440c1868545152a555c218903d02fa27946cb82290151121e0428a25066620440e2881513d50ffe1048c46862319ac36e40ad815a22ac50388ab125e28f419987cc815b0ccc45580ad0dfa429c4978a0708e60dac4fe40ad915628140568499010a13e44558333140e27bc37489e109ca519cacd90b722060c1c09b8fb1216a1f1a056c499010a13e4455855b13c2566c90e90b7166a1acc18381530bea331a042c003010a02b4148c0a5126d04061bb84e50d0e442c24e40ad810a22ac199810106222ba419988ab010a040418880ad26a61eb41488b51136d0a460e4848706ba0a42188c92f124a24ec1a786a50f420bf449c854910a2113c41b8a8b06c624cc37c850d0a0a14243cb8f310f5619e49c394110e41040604280a5115624bc49d8a3d127257349d140ad92722d4441540a99a8657ac6fb4085810a000c51180ad0152285451e89b3069e22ac50190eb284a27dc506920d01a61f043b887770e6d02a60018a3d13660d3c27d9181089e22ac50189b309f643ac23f89f7141a034ca6680a90f860194033927313d24d2c4e340ad915602140018a03144620cc05690a71e9e07144d9834f090a11cc4fb8a0d01930e6490687b30f7e130440d913a815b000c199879100060714abe8a151156280c24289f7086248f2042c0ad0192040400190a71e9e12144fd84ed11563e4c2a284fb0ab60ccc37c8345127e3a844ee8dbd0cf202bc17e800319960214656817502da4a2c0ef9431139504060648003015a3d3c0e287a6819302b4064856d0e0a3d3c0e28545092213ec455855b0df20d1449f8ea11b7a255c33c871b020202bc6568ce7048e32fc18c94250709040600189ab05fa3482064c0ad0ada3d3c0e288ab0192040429f8291069e4e8a148c003101a26a2080c00313de26ac276927081933d3c0e2879a815b000c45580ad01923e4c50c89fb067e040422f84e7068a27740578685228e11fc508410191563e4c00189fb08be286429c833f144a19fc67d86c50f92176c3dc89cb07fe0a544ee40c9820228f438280f511560ccc1a280c912ae0a443c6880085231a9414880af232e139c33c88288523000c41b89aa82030ccc4558291015a0c440808003142e27cc29f880d89da1f12080c33302021e6e07a879a862355f48809103069211cc3528003101a023450740ada1d6000c1888a251156204c4db80d7143219fc27384fb01ea156c1999083090a144c41e8f33073a4eec84a808702ee02b44e5483d800626dc4558f9301ea284422a883b81a653a2409c4852af90c46875800306660c4487a8a1686230ccc455829101ea1214abe869b10260c4422a86851df9204e242957d235613ec799839d2776425417e868502ea3b12188c003105a204c4d64291800613ec50286fd0f5a19fc14882ef273604dc17c8311135520e63598153060e0bca41bc2fd069e3d7cac54835a17e27a2419c003144120b60018a0e9057000c4da482985fa021240bc00313d11eb629d87ac90270d3c84848118f1a26d2406c00313da42444f2480b868a255a404c00310a5200600189ae8ffb000c49247ed800626a23ebc003125903761a889aa805b037401647cf8006277a3e6c78d13551f1e0018a0713561bf41a7853b0f8e278409b8307220d0e1618d92d2814f0e1405347c78dd240523e2c6e90d4a498c83c47ad8a7e1bf23cdc00306661e6a3d3c9b721a628923d0c0032ade24923cdc9b50f1a24e23c8c9b30f1b4f143ca8ad08ae315c4225478b980e30441238c088ae3112426385150ae11dde511864b1419180e7768e3d048e3a2a177c53b0cfe139c177433b89ce0cea172c3ab0c050a26144877685c70b8c17247898006217a33ec003143505660ec81590cfa35123bbced118b60ec476447738c1a1be466a476b8df247ea3b4c5fd0bf60222268c4d1030116b62da85ac8ecb094c6694763848208fa3aac09504c6490a3a3ce8125be33323a1c5790eee111236ac26b24850f0e01d93ce80af1b3c36a83c300ad030e12080c2804b0144012473f9856321c07e8dd28e7307a40f3857d24cd1c3e28b919c8e1714648ea41c1829e0702246c48d0cd9016633d8058809316fc02481ed052a07ba35ac6b50e163acc1028e2e89473df425146ed80b64012144c2891d960ecc62c427d84fa1c3a144c3ad075e3172141c6ed1dad09f61418d0904fa343a141c28905063952398cc3b18be091c624470f9a36398413f8e7e8e171c2c35a46a78d4e3b4a385c20d041238822eec5c30b4217743bb93008ddb38bc1238e828dd7340c1238d0e8d7f12447fc46b59cc637f41098e5a8d4f3a041238e2c82ef05dc0b284de8cfb08e489f467789fa19dc02484fd2aa600ec33b467b8ac2577233bd3cf210d01ae89f81c0804b009403540578112140402b46658b4e3dd42bc439187560e4232fc5af15a907ae12c861303d50de612e9238806b4ccc01a87a706f100de08d80371ead19664e8845313a50b9617284de8b7316e4136937c8c9f16dc8d24649925a0ddc499464384123b622e0c675259516761d5848c8b23555476c456988aa533481243a981a20364498439b935626a41bb89ae867f281c1bb89fa86771a9437490fe866f008c6a04311829e4412178c0231bad0b562bf86428547) (ReplayFast.packedGroup 6 0x14cc2b384eb1446154c4d940dd800618ccac08a02809f158c1c281cb217e0ff40c781f50df215340a98333009e48ccaca807d05ee0372294c2fb05fa271a06ec563039646e427a854d092203c4390852901ba488c451852c81bb158c00181cb194604ac06e903b08ba143a294c54d246613d4025852909a63ea41cf880323f514a624480830cf2000c2a183d30bb2531c308836d0b460be41b487990f6e1b1c51189b30eee43da17bc71b21e224fc2f2839f0a85013e18a87cd063214a428f838507fa158c0e590bf237213d424881530666013c17c830302da1b9425782f70e3613646518113025647cc287800306d21e7482480dd0a66114c2b384eb1419037606e8632809f13d437c80f1062a0c641c283fd0ac6072c0fa91b902a6055ca8c86bd167a1c6c64f878f024a044c09581810952143c1558c411a0e393c0278e40915346e40a984d5115212bc0b6823d26862f5a454c71b11472f5c4518b8e87fb0ccc00183fd13ba0d5445743fd800627442fa89a511b20ff4494438589ea0ccc7fd83850006269445488af24aa2772457c0031092211ca4348a99ff6000c4d2834906aa27743c685531252435ca8943858df246e42a68491178e365c64b8893048a1c6c6dc893f0cba0c649828a850709229e3488b34914b092c68048a1a9e253d244fd21d13f10df61fc837c911f13d44474899a17e277244bc4910a9602f4a234895858a37da449cd971be6094c64b41478ac213cc0c88146911f050ca1b488d832a08e492848898a9637c2439c68b10e5221e06880d5135918ae2a6862a910b1bdc956488389ea3e4495a93cf1be12206001893690ff15344af487d919a07ea43dce5f188e0844701470987e21c222f5c5eb29cd0afe15f8d7e90ef01e49ec432b9ea23e8c010832b054a052209ac1410269113622684db074a123a226cf35089a14a403548758d6213f4a71485f840a310242dd1bd030121567248ec1042231c2429cd191a1a0814683484d9b5226e467e483d9f8e4a5a41bc4f7212920a60fd933d27ce15ec3588db4893731d4635849b1841206e845918e8aff15fc153481383f607e42c38011054d2046673870719d5201e35988068f734ac49e9476780223d6a3b0c3532561182618491be884755ec3dc91ca873714040a7856121920c1c3598353031e039c07282f500420e6c0a195b887d314042fd925700fe01dc01080e507d2458a194c0d50651063627f817108f6152c1bf904f0ec2108ca1591c90c11036e0a781c301b615843b393630319203e6608dc2901b015c641480b8c0e3dbc11b480787360bd2402cd631d6d177610485dc8ec30dcc3b04171972205c23e3c7c720151c0e2cd93148b331c0c2cc454389fe150a3e6c3072221193e20e864e8f97070c8a0476187161d8214ec533053905c61c581708ecf054c3b3418da74a06323e3cb9119111f0e10792908f7b135486342d18d620b423dcc30918ed1ece29987ca887f134c21f47ad80064452235c3e108d6514494e89fe8beb0d3c2fa4553869e154a3d5c34d2b011e9e29882568f43000c431479b8006279a2f7c06f13cd074ea9b86dd0bde074a3c8c003136d1dc64039127101d1d6665f82531c291c4600189b08cb7146486045f586ca154e3ca85531ed240b4283850526ed15a60018a24893b3fec4d94431800627b2201c1d92482123a1cdc49109e646ba1afd5331e7a54cc23087d50f564782174c0d71361040e0118df2815b4e5c33191c280df000c03740858af64a02037c0a5015a0ba403790bf1256040c455806f06be42fc37f833313c227ac4d389e92bae0c3406891c10c8a1abc27c853f10962134854905513c619e403483df08aa46b48c693b5241627943e1880709721434042849c86bf42fcab189e8820702b403790bf05d2040c49542e98e0a202a081c06f217e22ac19990a92782040c4d382fd069615a48c2882c820755a403740ad80de040c056824111560d1c2a4901f10a2113c174835f07360d2c2fa439ba15200cc412865b126d0d7e8548033141a215432d42e9a15200cc420865b1365040e03790a9015a09044558333068e152485f901f05fa2144227892b134e0d2c1d4835f0eb2040a056c8ab278201ba042c3f90e2101be00180a5010a0e6c9cb80ad08e601bc49d8a11147a100c4db406f810a0e6c9cb847321d602b421887d712620ba4499806f125517d606994cd0ea6040a218c085073628f49cb8473066617d2174c69105d1040e057810288071154069877108060c1c4f6439b815a0214199839b127224ec218893108e61a1c85387d7020224ca218c9390dd222ac218844f090a1f5c1cc8791228a1ff2037d0b7166a176433c806e8f231f5c8808349100910c685384310806121e183892a886324cc3eb845106ee3bac4959009216d0e6e0568085115610c423990a70736286434389fb067e117c77591fd1bca40248ac91cb1c8a3bdc637821513950e6e042843108e6429c056848711560ccc272839b0d0f11cc83d84f9080617ec0ba901a89cb11ccabe4431815a121c29f80850862284422a83df09ca26dc0698687090a1dc64fd920d0f821d6c91789ed158e272a343ca11107626da272c8ab2afa54a44568485019e15144fd915b14321ef419f84e50d0e45a2218c333086217d63c6836b1359040629f810087371e344d488010736))) (q (q (ReplayFast.packedGroup 6 0x14ec4e68589039617247db89dc8b9314ec4eb858903960fb41ca85c59e2e1f7c3cf834d15a2162e72683668b13273444c853b13ae24a44ed89a5139a0d3c2a98a930ede3d2445089ce8a7706a429d90a913b914ee4ab8589134a01bc1a689cd06a63d2a273c4e70a761f122c4c957125216244ee83390f19162685481a88b0f1ba43f543fd908e0ff20d4c1a90a872774269d0bf139906a64e9892901aa192c0d489d708b651ac8bc89a50fa6134ca9e89d8835324a432580d512ae1ba40d48459159607144d2834f0a3b534c281c63d0e6d06a64ab86e90a062b2c0e289a5228a12fc0d445039252192c06a839911aa451435289a513b2134e494884709a6275c19489dd139a254c7e8432988b60d3419485050a06461c25e916e89a7255c0e28acb075611641cc860b13ba0d34374918687fb1d044e643ed8006275c26989cd13a214cc275884707da059c7e887c513b90fb61a981910ac212442a683fd07d9134e00189d7071624a417e884710922734864818f019e4af44e9845b074e0d9c1b4834d06661d044ee43ed8df248921d3c7950f3a1eec824930e872f059c9ab9032872b000c4ea4355877e0f3426f429b930a0a6c727824b1c290a6e12182511d2d09e635d815304f10a4e001886b10ce4614420427986aa523a0fbc003140106f600189fc826b018417140b780062112040c1d924b9012e0a984f50a9a1244025911d0a3a147c05b830301020d1406e825f0ab1037619682d724a102061cf858b0b12161c2c28080816f012c1cf858b0b12161c2c280b7237202040fb80870bda08ca040d4c7010102de025849109ea054c88e8345265102062a1829a809f31c41038e6e8097013c06e80b70a9a020444186bd0b161624025815309ea124437c818f026a0c7431b932904f6137c7898f8c826b1be435e85890f720e9c99484de809f0204027829a81bb02040278d88816f0204027829b068a1af42c585890096054c27a84912652137c1d38fa30096054c24884f50d7a4ca426f83a70b16162409a888d0041020614a830302a601cc02784f5092215cc05b808101363fec07740b786061af40a981f705e60c340394081809e179c18186bd02a607dc1798073063a13d424885730096153404084ad27c647bc05b851d201502de2c4858b037a0d2427a849109be0e5c2e7854d09ea12b48dc87270cda1b9c227841303ba000c4e98929230e2772040c1f723720c0c2f382330d7a054c1798073063a05ac426404f8d7a054c27a8491009e0a4c18181f700e602049cf91b905e6044c119831d24f217149888bfe809f1534aad88a7009e220c2c58589037a0a5c05b863501ba09e45f98bd7049e090c5c7826717c109e602780b70a9a16242c581bd114e054c14b955b0c6a037432e84f50922174c3b983352b3d02de2a6937080db01b46fc828719fd01b614682811a01013e2a681530b16162427a84910096013c33392790b92172c28d818f016e0a5c05f907f0042425c13c8062809f15340a986bd009613d4248804f0ba2173c26f839500da12bc38d87cc872b054c27a80b7a7c601b62fb83ec809f22ec02784af0e36012c27a854d27c6162c2c483a7100601b405b83e5205d013e3c786bd20da229c037854d1106054c2c585890922012c0a088bb09a60e9c2ea802107da05bc3af87150e3612a4789916d068a013c06e8395070a09343ac475f8282054c35e857b009613d42a68df10ebe408a45dc78f0d7a15344418153009613d42488cc909be22ec6f891ef0e4122ee38d88af025219b2457cbd717f608545c0478f8d7a054c02584f50a9a12443c787150e3622bc9f188bb09be2f1c095866c9177054c025854d09a6175402783ed02da0d14081876e915f1af43c7871b02a6162c2c4804b09ea12443e684df074e22bc0a084a9004227fc8b648af82a6124427a86bd0f1e1c6c3e684df100619b2454c0031345200e094812b0fb51f3628d8bc70256047c817478f8a9a220c0a986bd0af6012c27a84af1be20504811875f0b472f1c0b685a28ebf162c2c4854d0922137c1d3802107ca46547d1914c8bef05b45e345a397d2300c1628bd687db1af413ec2f5061a0bca036c18f0041013e27a849102a615cc5fb86bd0b16162488e84df0a5a4f8c1d3809d2165012e2a6895f009e012c853854d1865012e2a68153111e0c0c0a187b500960e2c85f806d01bb1d7c3b789d713a227644ee83ed139d01b60a1854d02a6223c02784f500da4ad4963800b1d4a0b5c16c80dd03220c8c0e58113066a09f21f6c53308ba32c2027c06d0a9a054c44781430016013c1a9819101b9013e0a184af0a9a054c4478345217e13d4037867905f21ed40df838b009e000c4d88a1b1a42287a1c2cc13195a0854672406d828612bc33c854d02a6223c18182f90f6a13d495a81bf00960e2c1c2871b068a228c0364385828612bc33c87b50a9a13d495a81bf00960e2c1c28bf317ae2e3c127806c870b18dc28e854d0e4d01b62ae855f0ab61d7c03689d113b227744eb85330d4a49ba06ec54d00960e2c003800509ea12b41b790fb03ea1be40a9849123f603742cb818507ce0b7490740dd8b0a15cc1f6404f870a42fc1fe804f06920c3406e84f50922054c359869125ea1ed418386e1008e0bcc2fb88a9235d037619980dc85ef4e9403e40dd80060d943ce904901ba) (ReplayFast.packedGroup 6 0x18ec8648fae89270bec4dd445180de0ccc4d189cb139240844e243fd97d22f5c1558be487db373444a8d9687d33e3c6ee43c19ca6091467543b59e1a0aba0aac155061a1f82105c87b1062082c42f435986b238d465682551c9d0d661ac87651db50d66128835886df365c1218db886b3093c67342799afa0ab47564189856e36fa062cbcf17a214b2038c06f208d007673e8ec3049a332a00cc2451c55004e31b802c8017031400181890016004c86988408027154400181a10025002e001800a802707640ed827910dd002e00e800b0032004c1b7807084f30134420418983120dc20cecdb91b2e091464b41898312067400180c510ce210400181d903b609e4026886e84f30bf40ec81db0df20644928833106660d24597419d800603140ea81db06b2067443382fd04f2212c85f886f03520e5c1998679055109e617e800303aa076c13c886f035249841cb4279800609e21cbc4eb069e48221acc0c50312000c433885905fa42ec352827910dd06760ea81db0d221ed40ce835886e739c41408f0286e3000c435436fa74a219a1acc1d503b60d0e6cb8dc3057237da149c00310cd09ee1078c38818b000c062827984f2212a100c66903b9031611f82010f120314001884104f60d0c1498866868701bc0ea81db05fa4174690429380de07540ed8ea51b821a448f6427b80060a4c9d2884a818b07147a7806f03aa007400581db028a0314650423f800621ba100c1d903b61e240378349064d07be42b882e83134e9408ac003109503162ca85830d3e407434e40338f2a1e747b490492b5a06aa00fc5172541006e00681d92481005600687230b5a152427c85c6801b045413d854d078200cc2ae836f06e6124c1b89425001a525c44887a10c8a13ac00a853300360d742b384f50fa612b4816815f09be1a8c00f850d03121cbc438401f80660454a12800d0f420f0427580150a66006c2b387d31ed2487c06793be8037003429e83ec802b09ec5c88808801b007c00a827b06b2003400d8b91018a00cc08a94250b0208fc01681ef04020b6e0e58c90847f00541a2827a803f005413d8115006615741b983190ed5005600d858f002a08fc08a887f04f50056006801b04f62e44062801f002a0b6c31b81dd052a514a16dc343001a006c13d8b91018a04548dc81dc84f70e5c01982db288209ea16dc2db0f420f0400183e8872f000c4364359822a15341b7871b1be10d0e32e834285b70454a128032822b04540198475022a00cc239957d0e0107c68018cfa822b000c08a886d08a20ff43d081f109d600cca0487d3116a40b4238944111d107c63d0845109d6000c1da803306e60d649258a9f089e0b6c3e9902d08e207c41cb87a109a633cca1a88b889a750d445841f18f420454006801f003600540f8931b19e6234a238c34d22790d660198655022a0d64322845100061e841da85930b021a5c1b7839710e23bcc6d0834d0e1111463d083591202138c1fe88df022a2474019837328121f4c8168451153e233c9c58cf288a30d6401986450caa248437492d887fb0f04019837124561e8408a800310da0fa62a8887087830d640018868876b04542988535120d0e5e08a8359001a007c00d801510da21a433f83b4868719a4925411580060fa41e08397001a007c00d801510e20ed4421886318f6209c1ac886906ba2414322924b022a0d0a1f6c00310850fa623f803287830f0447987a087830e5c006801f003600540018871076a0d64001911310d10e5e661835707810d660018358872b0ce489b4359806615749b1921a868314047e0930a84f7000c90d41dd84f6077401642f7891253520d4c553069e3ce20b3c553069e0d8a03ed5571b2d00b600189cd005a0d3444c402d805a275c0d4848b005a275c03e895700de0ce476a407d805a275c0d4807d184a276203ec02d13ae01f44d28b51035101f60d481c709962b2c4e9845124b62742016c02d05ee276403e8167068227744e687710a6a0e5a1a0c02d05ee276437f83590682274a1acc07d02ce21244238457139e13f42fd90e7238a01a417c8395067240e203ec84700fa54ec67b865880fb2124423807d072a3c5c3ef879f06b21964815833306c90d6678b87d313ba06a41ac89a501c643244e64359889e06a448284bb0c8a033ca0194b7139e11744e842f7805a0bdc0b384d313ba1be417e8c2d113613ac0d486cb0f520d8c2ec86790666253c4e8865908ba2cfc4e742f78e0a0d1c8ae89dd07fa46144d2402d8a8606a44248847139a0fa44d2864713a60bdc1ac84e109c613ac274839513b2273c359802d08e20e7403dc07b22e90d662a9884706b2059c1b3836505fa0ccc72689d914860e5217bc3e9134a154c42486a513b20d9c1b28e4d06720e5417b816687d306a40e189da86b314d492641a9939a0fb44ec84e7134a06a41ac89dc835314ec4eb83e9139e24a4a7a87df0f3e0d341b38ad109ce26941f689d9035221244238e4d07360e52273c3e9139e24a429d89d729ea1f4c0d493c5288227721f4c3ed13b206a449484fd09ce1f4c1f489a5278a2774a2089cc87d30fb44ec84fd03520e742c4855d1092211c0a784df092e0fa22c4c3ed13b21acc4e644e787da276429d89d7035224a4a998f1713a222dc1ca43ed8a7616244e681cb07da0e5442385c902ce3f4427389dc8b93)) (q (ReplayFast.packedGroup 6 0x6ee0998315061a06ea351c0030082268a2d4c0310b521d243a880b5800602d21a1c2811c050ae65f28bd70572300a12bc16d068507be0f78e1f04ae3aba294cee71c760b3c6b8450ba546365a228ce451aee0adc75443639c8a3bf41678d7684af0b3c6ae425397422e6415b8ba683eb2e8c5cd82b71751073e137802306f20c4c2be881b00f9068e0d18e0f04a632ea0d1c247049a329a0cbc0030a51059e4368f668083065c001803300de01044e28333217e287c3c68299126901060cb90bf000600cc0b3806f14360bf41998a1f0d4a1e340208935276e282c2ec85db167e27d20b3c003006601bc0b389c505f6065c0a983070d6609f428081a10346072c7918bad175646c20d1c307000601bc4e282fb052e077c44b8e2a82cf55b40cb41198cce42da019c197217e04640cb956d0066000c19985f5139500ce0cb81190066000c19982fb02ce289445b879d20923c5c4538a188233065c85f8003066604642fa8a22823300cc0cb800306660bf40d48a25214613ac001800b1e2e54f42b38a190a66012c0fa8f930b2a04644fd845729ea28440e7893a80671c141a3829506961c140cb81a100060ccc8c2803305f20bec4e390bf0d66238c22840338a6a0684001816706c61e543cb879d0fc600cc7b49019209214340d194090e1a13a433c8257144651046554257a17e1acc18390ed13f5065e001833304ae14040cb89eb0d461bfc7f9883f1faa19144f183490a151a8e037879b0006002c19989ed0696059c2c39021201a0be424989e50cf2061c2fe86e109aa1a8c35686b120ea44ec35c84e9103a27844ef9049259e54cc495419784ae01bc3cd80030666065c2fa89ec832f01bc3cd80030666065c4f284e30f4d142e06c836520ae1e542858f690f764f44a64425784ae000c03783330f3627b40d489e884af000c45d89e905fa01bc3cd84eb00060ccc1a58257112a14cc33c947913c122ee00189eb21a627a245cc06f0f3522de19994f2916b050401048b1800627da450c5bb29f254ac1aa428f8c960354147489986f610a244bcc79022e1b7244ac4eb1205177e2cd85c3041e177a448d251065a0d4c7d744358a0210d20dcc629037117462c283e30ba1223634f86be910b153c31a848305321d94212801f26923e64394487f867a27aa2c7ccc518fa0aec67541cf80160f840e7446ba00e4ffa0e7c54f0c6a41fc23580bd0df2125c0e7400d8a964bc423b83e1253a4bcc2ae85ad0b1e0034a32443b892e553c21d867a8e6f353c6a382091ac1090612087368e03090438044e78482139a16ac24105a900b67ef802c8c5718ac0164081810200b2151c241054521eea77802c86570cac01640b9817200b235dc6bb005921c612091a290df09047c3473984821ce23b9c2410ee505660ac802c880f0904203486d848246e2435c2411c3521a6120917c8b3316640164149829200b206fc0df0059219e795802c90c7090454847838f0600b2200c4010059217e12092b290b3090490048578482459a42ac241248d21361208e9c909709046c3484984823352084c2410211211e86f802c908b09046e3484384823fd2420c241197920c61208fb48ef309043bc473d84821cf2417c2411f59209e1208fdc9037090491045598ab200b2404c2412445200e120927c8fd7090493447e1a80200b23e6c24127d11f2e12093a88f8b090490c47bda65200b23dcc2411ee11e8612092cc8f1f090493f4771848245fa3b7c2411f891d961208f768ebf09047c5461584821852316c62d00591d661208f1084db09b4016427184e200b2134c269005909d613a802c868b0d14016426384c600b2135c26b005909be137802c84e709cc01640c1818200b2132c26500590986130802c84b30964016425f84be00b212ec25d005908ee11d802c84b7096c01641e9848207a20f3c24103cd189e313802c852f0a5c0164295852a00b231cc6390059032e12080ca8c7f18fc01641e383c600b20f2c1e500590d1e1208346817702ec0164239847200b2320c64100591d06adf802c8d971b2c0164737a2fa352c190854b1e251cbe37483392a211c263ef92890f3e162a380c11b1f0d1bee64b82551be51bde0118d90801b003444b4147801a051a315c00d0c551b2e006888481030034040432b801a0caa226c00d089903ae00680ea873700341cd40b9801a02e235ec00d10351aee00687b88c13003430441d3801a074a201c00d080511ae006846a814f00340534059801a01620acc00d02b1073e00681ce8cf7003433d406b801a01aa093c00d024d052600681488233003408c4185801a061221ac00d086906b600681ac80d3003403446b9801a242a34fc00d20b5196600687bc8c8f003435c463d801a381231bc00d21e118a6006913e8c17003482a45f9801a1bea087c00d021d17de00687ca8bdb0034a6345e7801a41c22eac00d1809174600691888b9f00342fc45c9801a1bda2e3c00d1fd116b60068f50891f00342474597801a3d4a2cac00d0c51164e006859680430034010458f801a120c2a5849128e5162698194bf048e1d6224ec49d13d116062c08e4704863a4a2c0c2510496383a2a1ced104aa337229ec8550a7a084c10a8c568a7b426c715414b801a046c05e814a8a7710a4091842089cf3dc40ee415f82be0ad2270c0031355057e0af8d9489a7) (q (ReplayFast.packedGroup 6 0x26c35d4253844a07842d485b9078609645ef8b83177a2ed41fc82528b5313342618c8104d607841eb425397062ed45e08b99011e16a2011c02324ee1e0a011cba10c62352c1a3825317320c4c167802317821c6c5de46318f0a1c1c3188bae8f0b1bcc3c1c75500462ef2383c26717bd02ae0558a01015e24d237ac00314451b665ea8bd70a5919c63618e488a83001c431445d88ba27bc231892e88bb118422e892c8a7f150429f8a1c8b6b1b649af42d58b6a4abc338841f05a9189e3138dd48de72ef45d08251175d1bae5f7898b129500ae1d8859f005657ba305c8090c16226235bcd8f191e093c6ea46779a0a1bac12886768d4f1a9c35b824b04a2383235bce8f0486390a343cc39049630fa33bc8a51a0918de66f82491d1d18c61218ba08c4f576c6d98c8f048609dc6c745818b0232ec12a8e928b03092c1248ce28aff202418f42838b020a0a0f4c24b19cd079e0f381e9001215fa305c863000e4f521b7c36f1bb517a66138243184515ce9b585fb08de13f480d803d14861f1ca3f4507a732464a250c3510941119e22f84668a0b08545ea44a1a78a1f4c96485070a0a12822b6c67901bd12fe6ed8df304a2365a1efc0f528b50a86455945a83570f7c229834b01b20a840d5949b097e535a25cd409151e12e48aa40a786da12442788fa70ae61adc05385ed26b512ae1bf904f122a12ac34683e30b250a462b682908ba3115ca5492fa8b3315f42e840dd8df203722a3c5e90ced083617e881683e708340f9452f905e09c2258c6270b31121e16e926c83b7076c339859286771bcc7ea82d30c16470435790e482934ac40a442ef869a461a148c291067246ac0e2848705221ba4841852f0a2a1214396854705de479445e84b085df000c5048a0d135a0bbc19d86c32735151e00185fb0d0e42dc4f14487852246ac242807111560714374872d000622f421680f5110e03bc69684550a3a26aa148d1ab090a43ac0388003115628141488a0f08aa121c2a3834d1dc5151e0db85471a59121e0018a0f01ea20ec4154291a1d601c4148882b03321a1c38390888523420c28a8f2d0036146428b91ab00de06dc1964071814a000c148848700060294412829109f201bc63f86311272152403886890d1e1e0a318c0a50522000c03783391d6e0bec4938ac71255147606c864b0a390a4605288ab000624bc148806f0c6224e42a48c3310a10a46001829080e313e403780710e46421c37a86368f0718dc3a8c5c90e4d1c1e00188330602272224ed101069220820e3c1c70939187600189f08a8f0354416450384123112272c00313f113061a8864b0a061cd223fca0908b227ca12fc0031069064e001947c81d30ce44e440e182d60f5205dcbc917be2fb41238bca80b3318c63a870718e5006e239856f0036064c23984e5013211d428a86612a71006e070819309ca026405d847501d201749dd8e1727e6006c85488bd00de156c0ec93b904be144c28b85190a8a0e3c23f84f900b242dc35682a7267511fe2608545277211fc00184732152151c3a88a030c3a27da3a8c0030ea21e444da84e1135e1fb40f8c1f122791d4600180d713f2281430ec45f1045151e9dc84730136225a260c00308e61f44497433f8006288c49b90891365097e239915303260264272847527e64ee4074805d22e21d8c23f90a9052a22f40cb88b681c3064c04c847309ca11d4074805d22e21d8c12f40bb8036064c04c84730a8e0f843c188632231006e239801b0a8e15ba00dc4730326139404c8e110216322c00d80bb007e20243ed8854803711cc0c984e5013238440858f6d20e641ec0708c9d191601bc00d84fb029a05f40cd869b1b75064e0c98473101211243dc80070ede111c2638f2d10ae000c19f865d214e41ac1c787d114090cfe11a84e510ae064c239880908923cb422384c709b20cfc85488bd0c8a1ba419e8e1c867f42a445e8645000611cc0378791144a0cf42608a2323f2429c5038ddf1432187419f865d1d99130600190a906ca1e543c294cb16a224ea0c9c8bf09b6131c26c855b099a0a548d7825d04b20a5c1ce885709ca42a4461866109821b04371830706b6064c3a844c18c8a08d445388bd0981229e8d782f90f5a0bd418e92e48983000c1b388a709821e543c887852995230e23987ea916f22dc46184c1916e000c1b388a70f2a3da481684c09187000c3c890d31445130689d913d098241144d948bf88e6111c28a856f89f615ba45ec34b11770d343c8485788e646043f584c710ae4d02410d08d104228d245bc003105620cc51289c9287627e2453c7d7124e24dc49d893909da176c3749000912f3b8c7708c6711ea335a3f5c44b0892131c91d451b81321faa156ccc5055a31f2268c4c309a112d600189ba87d70904a2d42a19ed21f4c3b687bf257e12d48974157852a14041838153047a1acc13e82a123ce3fc40ab803927860aac8d742a180de0a5c0e5423da7d60f0c0c04157862e0a8433986b3060e054c0ab827d047a140400591e71fe2265402a8039094e2644349802107d6146c137931d01410fae29685d307d6164a44acfaf24d656a240dc0030082269a155cba3175a0aac5d4480f901e37323a8ce3b0ea23b923f1c5010db51e9e0ba850a8ea339a42ee8cd68e1b1c6c0f746e19c9235e41678f008d7338546aa82cf1d35) (ReplayFast.packedGroup 6 0x53c8a785b5087e0d8c00185ef094e152c22e43b5808a2cd4409830d062a08ac2808f0d0d5a1b7c0b6816f224640a4351429d80de072c285427b8666000c25388b884cb01bc0e58c9a845703cc1a38268825f010445d40f381e6188c317866704c903ce37c90c30016062c1a2812f0a020cec079945b10be216421a81ef061a22f429440f3868a04bc280908701e6011459a858906260c3c2d581ef2b8607ec351816d2a8504be59a80451f320d143d081e710820a7439c827a81e7011459a85012a6e1b747f086ad01e63a9c1da40f3a3ae06041a281250b5501162808309008a03cc36e8fe1030208ac6ce40f3808a473c26e80f309aa133c21191d90a3a01bc0e585fd00160a541a381910e3a171c38d87150b3214b430783e6808b04bc02287f2829705ac407412f86122cd4a9b86dd0d5a089c1da40458d2246f40a5812f028a011401c91cf0a3a0c2435986cf26a9052e38e83090d22140438a814b0e36147400585c708da0f8c2148713008e55ec9e1938888db17f4236871d0612140438a868f0e36147400585c70dc6133c26a86590a5a0f9e1f3806f05321232346c68d0d2a164a398c34704c117765d28bbb174617745c2470787ee023c40546f79896093460641a383be068a253d34713c902c686483530d660c1c2808191029e158424886bf100e10fc1cd84a701610b461688f968dd727f422d8297125d00ae107805100551b2e037800300821c444d9879122a2200235dc2231081194632887628d0f37c465b419b9be2066a328c86d064112ae27884ab06fe1794a76464d823e040a04fc1951e2614b404f85888c831244a5c43fd87fa2ff45eb83132585050e0a188b48c7704c418693990e7518c624391dc8067000c019462d8ac201bc0e58bc317460b145d645eb800628522efc63b0395052e190800b04de217c434811f0295157e2e183b10f46177a23fc071127510f60018a0286d742fc14a830a866f14b436c82cf17390b6e14e827a839f0ccc001803300de11fc81c8a1f06d6282a0c4c3470312073ca3c945a839f16ac111834700de1cf416d41898b56088c1a3806f0e3a42fc0c482db248a06440268357203e10f4aa78fae83130d1c85f85ab0446157c37c806f108a0fac7d7804d0396073c19b81890ded173e010809d1ec900ce019893a8b5317746d4459f8006271228ec5010a39161e30980810d3e22ca28ec3090bd5100620086410e1d00562a484f900de17ac00a86890d95017e030805f1b324f9a24fc00b0041114e24f845287830f0474d435186a21472128c7310d0e09441218c4c8a4733f407c8c968a4333946568209195d140e722824f19c1130e35984f90dc5127e24f8e67040e319224fc2150a05114e71b8dff041e30f221cc00313c5109e49c805d1275101e28a8c8487af093c5c642bb9c92380c1078c40853b163c1268f051d5a0aec6be427b9cf2355415d8e9a84cb002c34f87e283470a7413281a3049a09ec6fc43a99ca23a641228ce8874f01bca2d83470396101c9ca429d9c02391c1078c3e84cb329c64c820f0f15098e1d887e70fd21e943a2859f015e0092114c577023e516a0d6c095019505c6402815d04963a520aed4a51e0a1b0c77f413da16a08a2093c7bf0871038619c86ea815b049c0ae80ad115642a435784f900de558c052813d0ffa03bc0b881ad090a439c2fd87f50c2203820d6c9331bbe1f5c68e8377000624ba093c00b035a049a09ec06f02ba558c85480a501de02b43fe817119de42fc499813d125505c600183a882bb000c19c84f9217e002c19d89ea815b05c419c80030d5e057427c88ab024e377c07a90a92ac6221c0778d29015a517a0b8c00302ba22ac07a90a900de558c85f8ff3110e03bc33189e12536347a0aec6af21ce420c28b91c10ca219343fa90310bf6121403791cf02da05d41ea8f910b76076c752412791561abc2a28f6b2102002c034405d80ba1ff419c85f480bb099402e80030aa224da02ec587001624cc0ad86b30ac21afc00190c906a621cc02e83070736201c0398931024e1cac497414780822502019c2630016000c01987fd029e057449c8551126e05c4498892b21921acc18380cf023a09f42c38933028e0a744974171800624ac13180330ffa000c0ae89390aa224dc005839b0b0e24ca0aec26300661ff4001800b066609940b88931069a1eac1b289370f3a0e6c0ae417184c600cc3fe82652192033c005833315a2000c3ce83a72092114c22b8f17125e1f5c0b8893284cb000c495426380de000c49a42538d660c1c0a985010a62138c78b87d51e8a4ffc794849e82bb48c449940b983c209aa050c37b04d100b605084911bca00b41bd82750a42144c43d402d805a099412985130b5212440508de503aa148424b83c9084e2f4c05c815d1f2100b601685130b5212440508de50a4235cc43d4253899a130c01680a10922379420883d9010e3e44050402d81420f1c2488de503aa148424a851309860dec7c882630b9e094c3169011005a072c5e24265a9be0f5a131c26304ca38621ebc491014237942d485210a2621ec29185a90a4a0f5a2d4c37b01410f5e131832e845308a437142538a4a148c24a8497065a0cbc1a982a68143124424b8bb3099a130c05083d70cd60f4a050c03b2aee148c2d4852503c209640ea8521092e01dc01080a104a6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc08d9577005e00e40a5834702621c6c316414baaee00e40a54155aaee00bc01c80cb17d239f471582471d86046c098814b8a5e3672098c3470e2e0faa017d577005e00e46658cad058631f40b58c9680730044116830b007205d4a25816f019636e403e82d905ae0fa2047c11b0b5500e60178175192d00be017816f0072032cabb802f045a08ac03781cb1b7201f418680111bba0c2c16c8f8e807300bc0b7802f043605d40dd957700f900beabb802f02963ec2017c08f068a023c017821b002219cc0b586990b7600e414a8196807309c40658ec31cfa3af46b28607034500be10d808f04e200bc115957700de055497b803902623e940a281a7093237bc6f18df31b2e084c1be415584363fec7d7926b02a9086eabb821b02de1e9a10dd5771b3a05ac1f640b581960f02047d5770196028c2c4852f014655dc065822b0b56086c2c4865d075208dc1228342805f55dc05180cb005e199c2c4402f8cc208c4115802f00a6023c01e83cf0111023e06580a304e255dc335802f1f7a08c43e8808f1d2e385474c8e571d1a169430293332a9a1fbc1028f791cfa10cc2aa816f0756126435c85110cbd023e13880a30fa209c411e8373011e181c05a423d9de20a0473540b58b4a00c431087f10e9e02d2017c0cb047a0884130802f1d320a3472b426181963454698825b85023432017d5770cd600bc1438efa805f181c1fb82871ca2169c7bd802e847b09c40658e971e060a1c697422b847a55dc1158245024a365a12bc011061508ae11e822b04e2044469782871e064c8413f8e70847b08acabb80a301963a5c1388125033908de0658e151d361ae4162816f1cf908aeabb80a30196186c2c4829683ff3c041638d7883eb3bcc1638d7483a71c6c5ed82d48197032c12d418598061b641678b9e8197032c41781d28197074c18d83191012032c40185bd000e1d8c2c680110d321a7438e84c50545032e404831b06320c3c189800b068e1c7400884c503fe02541bc857d0b0a16349418641030a06fc0658f570a76047c25481f483ff0d1c008871d10120c6c18c8313114647ec94187630642027e9f880f3013d074e00881d283f347748c741d383a609840fc87590ca20d1a0fcc1d304c21ce414c81d3062609840fc8f81061e04bc17681ff06f60d1c001806f066612cc6f080ab041a4d1a0ffc1d304c20d1c0fc80a303a609842a7860a83f3074c18d831303fe07e47b992770b1d07fe39881d283f3074c1898c9d0b1d074e189816383fe07ba0b0c6130d7903ce5f18bd5056e2e7200ac06f060a03cc91f801482af13248f4412f84461ce2079c305098503ae03785490ea102c612782ba80af3b141668d64808b1d1c31b8255049632e2008c0f300ae0044022834702ad011602280f30e361a44280801102a60c1c11e805701d6055c189830d0b5635ac08f85888023015c07580f3008a14049358faf06260c34004814d2bae4f3c008871b1b120d141f9812f19450046a3680f301d63ebc0a68009002249ac28080b10dae1da40c040b181d60114409834704de01bc02b81cb068e03cc02280eb1f5e00249e786c10bba03cc075805700de072c44a86d11f5e0534a6f8501008a49ac0be8767068e09c4189835504c9015e07980eb0a02002c0b0816301623ebca6f830d09a6005c004834704e2015c36886d70cf6553c21d84430cd9015e058804500ae000c249827a80af053c0b0804501e6158407580b129be3ebc004806f0a0249ac186915f00ae410c0b1834700161a4c44684b1076d02c60b18161029e158407580f30a02002c35990b7060e566c2d7849124f216b4058827c82c708ac0b0c0eb01e6036c0e181bb112903ae07980eb008a31e2075c1d300fa03ac0e980f302c21b5c18383450a0201149f8882902ea058c25a41d381d60d140b081d302da365c64b80f30dae0c1c02285010d822f1c6f788290b51058e15d8c4302c60adc1048d7883a709bc075c0eb008a16aa0d1c08f0e9a08da0b1cc43056e354410a8c1c81d751b40058161060e14040b180eb1035058e0798045068a209c00582d30e361b5c348830702de058c8de81f903a6095c0c895c327f60c3c0d1425786b604bc22941d3808a0c1c25a4161808a074c43e816101e6140463c800b1f6217dc351820b024a203a0e9c16101e6011428086b3216e036c0a982f302ae172c1a3933126561a4442d41618a0231fc079804504560d1c0b081fb1f2e43240ab416181e60114037850102c2457c9f5883903a508ae0228d8882c303cc02283c30a0231fc9988fb100724f0c0b5816104561a8c155880c8457011407983c30a0231fc9988fb100724f0c0b581611072158440684b483a7082c25a40f383a603cc11581ff84ae0aba0e9c0f3045607ba079c22b166a0114280830d2bae03cc36e87e31b921ac4243801103fe074c18b95c3025e14a218bc4870ece000c4dd83170dc1074e0228b3501e61f8c35885011b9200440ff86dd090e0c3411581d30dc20a747e68175096a0c5e15d8d49059e085461041d381e61f8c28086dd246a020c318812b07b103ce079830d062a08ac1a3850100de17ec14b866b076a0d8c0e5814f229e074c18b818083a701140058ca902ea014c0e980ec86c7448c14e43178da60be42fd80f3068e0a5c1da8b35061a19aca6f8317062a08ac199829d0ac2) (ReplayFast.packedGroup 6 0x2ee00080ba865f00042b942518002094202cc00100b10cb6000862685070004141432b80021a9a193c0010a350c8e0008a86864300042c8431b80024a3a18cc0010fc10c5e00084e6862b00042a1415f8002057a189c0010ec1037600080dc861f0004315430d80020caa182c00110090bce000873e85e30004178414980020522176c001199d0b6e00092508553000415442d98002379a16ac0011e7d0b4e0008778858f0004acf42c580023a92161c00120550ae600094a2856f00045ee42b580024fb2156c0010ced0aae0008bd8854700045df429d800249d214dc0010f7909fe0008e3084fb0004652427b80024aa213cc0010ff509d600090aa84e300042cb426f80022f32134c0010e4909960008ece84c300046e8425780021ca2125c0010e4d09260008edc83bb00040ee4247800230ea122c00117e5090e0008d6e848300046e7423d80022faa11bc00117e108be0008bb0845b0004196422b80020cba10dc001064d085e0008e8684270004669420d80023b520ffc0011db107e60008eb683eb000476f41e98002348a0f3c0011d8d074e0008dda839f092c74d41bf80025292017c001005e4a620ddce91049233820d3c65d153d068e000836e833700046e941958c6a000414d8740831300047044185800234aa0c0c0010df20644448417f8002402a0bdd5030b2505e600086d70e4505ce00180711395059e2af8cae82ab3a541248ce4829702d4001847e828f000463141458002190c71a41338002318462d8c0b0c0a1782098c0011cc9046e0008e34822f109c49a410f800627d2081c04310e1032e1d58712817b000476d40b5800642fc49540ab8002391476a82431d2102a6000829b0ede0d62050c0011ba9027e000829b00470004019809510d2328418e945b1156202430a8323013e1054234884310f2072c0118bbf0a59027e2d5800100660254434876f056a08bc336407580021c8a039c001097d0106000829a807300046d7403380020d62017c02f1d2e095465f402f849207a2012c4f5037e043a00cc17302de0f6423d817e8023388c72e82091d7100060008297006500061a38073000200e40178019004a1c6c3e680b5058a00443338671000601044d94025800201cc0658589004a2102017c00100e6032c017800102da01cc06587cd033900e601981c3000201cc7fd8011041a00640128256805f1aec2c44025853200ca00cc0cb003a332c73e87cd00310006000807500660094000807301960672000c34700021c6c00880330016044c0128d9d05f20a641ee8257219212bc365402585321e82000c025061a00440398039068e00cc07a802f019616241bd8117022604ac3e8809f09661bf424d800103ce42fc86486cb0d46085c0ff40018196162408b837b0406088c00e81f5000207fa04fcc7910061c743af8f670446086421592b4804b01cc1a386f9006603d4065809f0b12028463c8223003a0ab4054802504f1028606582da813f1c7c38682990f9501d6065810280e701d4039803280eb00e41a392770e36027c2d18074813f00cc08f834724ee1c6c2854039868e1be42a78039013e49dc206871b01421c3418a8185083e0cdc60040a18072027c20e83470e3649dc01980bd0a9e1be46a5819b0d0e0ae420f409f806600e4039c0cb0c9901be314913880730d1c06580390c6a1622026c889028900e60198885068d00ce05580a1068e1be404f806f0396064402680030066053c00880390196002c08d813105f208340cb8353219204740398331019e551c501854f0b2a16240b387208263046c0268033014202ac1a383330006004401c80cb27664d1c3ce85eb209221b4a9994f50b12280c4fb871b209d046e0268033014202ac1a3833300060bf49d993470f3a4124a9994f5023628644fd87711f25046e05583330f5502ae05083470df2027c03781cb032201340018011264a00e4065867d143e0bf49d986a50f321edc3668a1310da13d48fd85890e3612bc56c816d081202ac66540a1868a0ccc037804d000600440508a1b143a43d450f40a186660134008811b05fa028208dc333009a00440508333009a046c3d5856882370ccc3bf40a18dea44dc419404d813e01bc0e5804d0e7a0d1a026c09f00de072c37f814f002200bc065804d232618ec264836b0301009605080cb04d2093474681171d2a546c3a4874b0762080c10c80251cad02a601780cb189e0934639409f807200bc0658c971b7230dc05480f719fa027c0ce8d9704e237cc6ad87810eea55d422090291f7a37ba04fc09f04d102a60198f1f217e051a04fc0cb068e040c1bd81170b561c6c3e682230dba12cc05494ad0bd500e608d809f007200440178bc5178e04c48ee817b0fb601f417c81bb02660c3426f81f909ea1b2a098c26f178e032c0988102823709bc04f8039068e2114a2d80230df23dcc206841d272a22240cf829c813f09d44259277068e516c37c8f72807309bc1a3945b0df2430c992945b068e1be4120854f00de072c0c88845002200bc065800b03a64dcc01c82f902f2062411783031f5e03cc198809f074e28cc1a480c3070611440df81ce80731be4017806f09a2457c7d88a3309923ebc18693f50dda4322017c02f04de55dc017803902aa052c08d83470e02516c1fe81950df2025c426854f04821b641618b9c8297)) (q (ReplayFast.packedGroup 6 0x27a2006c25f001901ee00a949f0879003606685eb034219f40018a23001a0cfc02e8196801b003406a84e900f60052006c08505660a4c299800c81ab021415980030ace1f4c25d80cf0bea4b4419c80df1441033633e800304be063c511400d801a10f203dc085056611dc27a800305260e7459f836d00f617b406689e8818f1cd439984b724f502160018085085a097c3bb8a2306a2143406c4085800602144d9842d0eee19140634085800626cc0908085024e19f4244847b110210f406a87b2810b000c4d9810f000626cc0908127075619f4216886505261bd41a6872b087a036c44594d925f61aac3548a210dce1bc44f486350956430c0c883530bd619e4941808506361f742358657027e3d9c725856481b72074824902d0cfa000c37a872b087a15840d2845b126e19f42b08293031a17ac27180da834b0a4c91685eb031b11f40c641278cfa00540b9845709d21bd41a685d125ce0a7a090c003136655f4001844f024e048449b80d5086e4a4c00a84790879049e227800313661f043c3848b090a05cc49b801514460e641a682ef051e27a4373823503220d4c11641218006071c4d940d981b20d4409081a50a121db425e812680f713c403d42b3800628320c9c3e123ca00520c3c067016d05ce546835705b2031c32a83b70a0d043e0018fc313d10056001947b021e00548578172821f05cc08780151e9d043e087800309ca005439689f30f9e3fc47fd88bd026e1cba087c4e5002a000c45880d70fda3fec4ef401582e607140b9810f03921f5c3f690890006277c00a82fd11610056001884f066a0acc17d8015016d043e00189df030e043c0388193069a079a0c9c3530f1a1fb20c3c56302e7000c0c389f902e622c408780a913f60d340018d530cf22cd44ef418782e6000c087884f11620b0c0c5954b13e6000c05489fb069a138c3848f16830b0d348d041738d82000c0b981a128fa06120b9c003030e277c3f680031f6e05cc4fc41878006043c5af89fa830b06144588003021e061c3f684a11259061600189fb116206140c9810f0fda0d3c2a98a93047b0a6405b419381c643243e74185821e22c4001861d030a06840b9818713f20b0c39589ee830f000c4fd4185800627ec30e86a50fda0364260417382e6000c4fa81930aa227ea0b9c00302e61fb44f99569029e071427d8003093a27ea0b9c545115a1fb206dc7d30912000c50d829328123c5c2b388330bd614cc2558a0280bb017406d81730a9a000c49b818505fa15b41cb40df8526153419a80df09621a320b9c0db00ba0684001835909420cd43a08da31405036e02e81a106b20ce441980c985fa0d1a02ec1a10396000c064805d01b61f4c0b981870eba08f20c3c34f0cf2354a0b9d3c51271036e274800329ea502449c405d8342072c06484f3069e000c06d81730fa601743ae86791aa624e44fc94b12a661804416846514090176227834f0006017416589f908ba213c29a9323030e1752165c05d0c0225d202ec34f0006017449c94b1105901761a7805d296210e20b9c0db089e000c25d937502e6033c217864513be3cbc4f140db8342072c064800301b61f4c0b9823da78a24aa0b9c1a1039603241a780030eba19e46a9889e81b7541c4fc8f4913d5032600180c90fa64f1406d40c98d220d3c0d0872d02e603247dc945682e7000ca7a80db904a062a064c003109e062a05bc0c90b3e000c16589cb069a036c45480b7124e4f146d184a101a21f4c4df89c709723c5ca7a8173139102de001823d016e270a11ec00301b622a406482cb1396167c0c7c5f51c9a0d1a05bc00301b622a406482cb1396167c05b823d137e14cc0d589c108ee063c3e992c5259226f45a489c6831f12ec9ba80cf0c8a0d1c25a844905f2054c0c78515111e14da11ec00301b622a416589cb016e08f43e984bb01b200344e0423d8192167c00180b708fa26f427482cb13964baca048457139227040c58847138e0cd43d540db896a000c16589cb069a03242cf80db138e30b40cb836681b7000c16589cb0192167c06d89270652270418386b30a02056c2b0834d016e0d4c1cd88db13862f9c726823c82e726f4a8089c28193000c064854902e6556c493417381d24d0406440e981ea16aa064c2cb13960b341a789c9115605cc14889bf137a032422f89c108e603a410642cd9346440c25a42cba17e12d2160c1db04e10afe5cd82c9174507d60fa824281d3000c07440e181c202b20fac2cf03e90ace19c84e48563314c61082b3028d015e02b82c1057d038616582c91afd02b6729811b059a3532054c00b0a020cec35780ad0bf21b6c371883f1fe601a485f83092ac602a419a8297039603bc07082b124d62af467682c919e102a632e80a9052e0d660e581d28153209c05442b181de038467a82b3056233b49f58cf086ab0d5415882c9041236149358d3e86ab360415882c91b3649ac69b4347869e154c1b3432382a60534153430b85320c2c3d68e2a8547047c15141a9823e01ca0c2c33503510586063835702c206120e7c6f904ce0c8ca2d41bf83b206220b8d45b00650576182815d037e073c36181708513099412a8eee800300041444201800208020b8c00102e10576000815c868b0004668404580020112129c00104a50d0e0008400866f000435a433380021ada198c0010de5) (q (ReplayFast.packedGroup 6 0x88c00e40df81be0014003819901d9037e6f291eb1f3a16ec04f40918a8247aa028c02d028e083407d81e8804f02fc11e80df005a07fc0a38131041a03ec07e83b300a207a4109809103e61dec3be87450f26009c2228243017a21a413940df847a02fc17c86690cc607fc0a38131017a09242e180df052a08cc07187a30e05038e1d5832100423e1206fc0bd0b36170c0a385ab01be15ac08d40df84b20a0410b40298b4200a43e140d58266091a05fc0bf0261030e08981d2817f1984124828d03d2074c04d828b03cd02ee9a68c51030101f603e82d71b160b2469e40b58b5609ca050c19b04c20eb4050400187aa000400a40a58762005204ac26d0849024e1ce8014805b052c05a802d012602d40018825031624cc161892f127624d43958931065e005415a845d0c9233cc77586790cd201d2049c00d016a0bf4001893b0d4a24d427586f9069a226c85d87a9126619e42a6826880e313dc00a406b80a600f4186405b83ae0014007805b00d5011600189ac8077000c508401b803611d40a5401b80e2005407a80450076025423988ab003613dc1ce92b9107901c61d580f5008a00ec04a88ab00e20a549bc801b80360772038c03b012a0a840194045803611cc853803b012a077423988ab008a476c021839d106d0116239807110a20112038c0712832005401d809503ba11cc455870501260cac128945b04520ecc14c84f90fca0a0a049c0712832005401d809503ba11cc4558297052a052c05b80670126454c28a92f3014a19842d786d71186101c0ed8c351f61029619c8000812702dc3828015001a1f949274071a832005404a8075008a01640388297052a061c0a54071807602540ee8473013e0cac086811f07660ebc2b886610c050116a0c803b012a077405190a90ad2005423988ab000601c4502945f08cd00ee04a84731156024c2a485451bca02ec05f8015007602940a5801b008a0a5405b8bb900ce030c02c80031409030e04985450036152428c8517157a08aa022c5ab044e011201dc0930a2a11cc0618447074a00ea061c053007700ec05f8225014a022205fc8ab012615146f28473073a13dca0c90b507a102ee85480bb01ea132c05f810b20f600341ae80710f2102fe05d8093115614542398447098e08a414b40bb9156516c1354045800201142c083ad07661bdc634409588e619743f59305012a026c13d856e812b15dc2ba84c705c1024e239856e802f18343b18831000e005c29b40799b2e30dc8148215265637ba01cc2b91df900b600181168043008404a8043012600b401c8764805b02540218079035200b204ac079004222ac38584830322072c37d835880f3008420e862506f6147c292852b0a3221240c440398532030a010c37b012a00e401080788073025431285b7007200841bd80bb037e1a7c8e740bb812a0084208837b0c6a0624192942b02c502561bd8021006501e603c8b8f17ae093c1224079881201e201cc765007202da03cc03308323e7c36c83d7046d00e619a81df0235008620d841d004201e405f80950eca047c30a8038814f136c8d74095853201e61bd807880ff00340ae878f22bd01e620e8043005b3d5c0204021883a102c20980430836131403f84cd092e124401680bb014e076404a809f0b5600848e980792549029e03f80a7005b12440168f82814f107408f833080ff1074205841b0a5a0dec151833506f6010c1378f570555008e14c802280330a5c009800b052a140403a868f0d12029c03f80eb021e1b440bc830700323e442a394d50b92171c06a86630c310066875801300ea0b5414d81dd01fe037c1ed86e5003203ca06fc081073e41342eb407f8026002c14a80b700ea1a3c34480a90786077407185fb21d60cbca85807700fe416499780df02ea05a40ac8d4506b222f41aa8d8a81c7004c03a83c301c5043e14a801300ea1a3c16a80eb0da205e4183812103da00247d7810f05b5048600980eb060e05e403a86d103ba043e9a080130ab2144c03a868f0d12020416185010152002c16a829b01fe09d41ad814f09be161c1d1848c81ff3c3407f40eb852a140400980750d221a3c0058c7f016e03ac8af93eb237a07f410540ff863a0c8c15394df029205f426f83a32a9e177a071c01300ea1a443b38da50a02004c03a868f0d12038c63f808081c701d418381751f5e01f206fc8750101036e100827c81b317642fe83b9016d03562d58258819b0f5400a40a78a2a149c12540859bde37a41d68de2801b003404282b308ea003404282b3000624dc23990a91156029c511843d038a0d3414889b3002a034422f8ee3013634b2063c0870029029e0068085056611cc719407b80960c3a006c00d0bd619f40538f17206e01ea053c0850566000c1a68a23288227a203dc00d0bd619f42c58364801b000c00689b30cfa035444080d90dea01ec05380cc80f70d3404282b3103e1f7c06394f52a66191403d40a7810a0acc001800d1366039c07280cf01b21bd41a680d5110219f43cf875b06ce0be406d8015073a029a06dc67d0526118c082806509ea050c8af40a7810a0acc07280cf052611bc0538065020a03fc23080a3087a32341f081a6814f13c423783d325820e1c3d68629014d0366001800d02e626ca06ac003001a03544d940cd8006033206ac003010a0acc07180cda192) (ReplayFast.packedGroup 6 0x2ec02e801504aa02a2062c0a5005216ac047822518de089c982837b0189023e01480a50056036c37c80dd049619a4047820c81bb00a40e740db832a516c06d40d5836206cc24740c5805a02ec02e801501ee305a061c0032515027618a8ef4811f218c04e86f9101200ac062808f049e2e2c3b940a5818622ac06180a5002a00a4016845908c600ac31a80211e4a02d2061c0a5002a00a401680af014a0054014802d08b2117c00d81bc814b00a4052844f0b5618d401085ff122a10941ea83e510dd029687580290b5600b400180a503ee116c0cc89fc814b00b422a8461033202d2015c0290a9a153c0528de50056113c2a4802d015e005405dc5ab044a089c1ea40af88c6117c0fb40a58a92153c28c80af014a1c64014945b0396062498281c1063a0aa2057c02b0a9e0294014802d28b606249828522814b153c01481708057029405180c30066030c05d80a50a9a153c6f280d3003a095406a812b005a16ac057822704323bfc7388289005631ca06ac0a50176034c00e8255018637ca069c129044a16aa061c6690177029405180bb041a140c0dd8f81260a197483040bb814a028c28781e1014a007412a8ef8814b153c014945b014a19a467040a58a9e00a4a2d8033005216ac2a7945b0a9a37941128219044e304c2d582030a9e516c66d8ce502ce339a02eccd9181e33741ea80a4804f000c4f580bb004e0034069882b01860d3c1ae86a5005a017450e801b115620b40468a0480bb034c4158027001a030c1ae84a10059009e069882b01861acc85f8569102a287402e8a1709c63c5c48287d30c8a12ec0678ff1060e04dc3ee80270c9619e441690ed01b9017627980d3105642fc2b480c3102a28742a9805d2ae602da02ed39f00b9034e7fd80c393d6030c064c0290059030e341856901aa20b406183291439030e061801501aa20b422c80c90d660c1c3418569038a20ac1a780d3299a1d4c240922f016d035600d80f50186005450e81cb29ea118c3ef875b01aa02dc7cd922e81bb48dca2f40d5aada03263418569001a032441581c516be2872064c0c9005a1a0c2b4800d0d4a035441680d30981035606481a10036072a064c00d0d0615a40e481c3143a032441540c38d0615a4061882b069e035400680dd005a072450e855328e9037634180c30ad203d406e40d58d0615a406180d501bb0a440e540d58d66030c415815306e2072450e80d5142e11f47d38a05035620b206ac1c9143a020c129837505ed030e0e28a1d018600343418b5f0ad1030e0e28a1d038600b40a986830ad21acc061910f065220b2061c1c5143a1a0c2b484910b8a285a05dd0bf0ad102b605680e103e9006606f801901aa0b54061869100520974135819518a2067c16280bb1f5e037497b40df81aa030c01485ab0bfa037c017803303c204bc3c7834081bf212c0e7804081ab002c3118013005218242d540c3805201d400991cb0b5502fe27f8014817b466c61b40b38006269a058c1fb05be0b9c15740a998da3ba2053ccb503a5023e5c4824f018900a614b8299016e023c053802905a602a40ef830a80530a5c047802906b622f419a81e6814f023c14b80a7000621fa047d0bf011d029e00e812503a5023e14c80b7052e02cc3338669011e02c43b28e850b720f5400e80150232029a058c08f0166199c01488bd053202dc14b80bd024a14f49d3933f016102f614b80b30cce023c0c4866910620a6405b812d216e020c00680150bb60cca047c0b30cce197414c8297023e023c086827704ce02fa059c297016606a414b829910d502ce14b8033052e0a6439c802e805300a408995c0816300740588384814f00342ed815480530a5c14c80a7016619743338029017a023c08680bf803a02dc2f480bf042a0cb205fccf11b260a1c6c140bd8052029c0ce8296805302cc33482971062099c01440b3852e029c44981a9052d029e14b82992be6024619a801c805304b40889526804f14c48a4401d803a009c0148c81012100a6013801d00520246000812300a2516a014c0290b56087405f4029804e00a40d44027804e00cc014c01d0051009e00e8027005319a43338000804f007404880010cc602f401381470052038c13281ff042604c412482630e05024601780270b66089c2d581eb0262092414680c303d1009e10c8f810b56009c048812b05e1024600e87c50001009e00e87c50cd2000200ec0a7012216ac00e8033040608641118026814f0084048945a804f009c0fc4091803a008414c87650122010c0d6804081230a643b28033003b02cc33480210cce35ec00e80911bca062200ec6690cce00740ff8213048a08340a383b301fa0054016815709e20a6405383d88167035433486670165035632783a1073e0ef41ce83bb200a00740fe81e9041a051c14c80fb005902d60018a0a813f11ec00a405188f60c8400a401d8052007400a81ff028e0ecc106402983fe051c1078130803b0eac000801d01ea0a5c14c876503fe046c0a380290261007600e85ab005a07fc0a38131041a03f4109826b016a046c3a180bc803b000414a8021003a00547c28051000e010c04f88630689027e05e850f062e0bb41d980d480a33e149099135013d00760008295004200b4013805102060bcc04d80df27ae13c41c380ef2a9e21dc0da8403003a1974163401d83ba)))) (q (q (ReplayFast.packedGroup 6 0xf60ec84f5092204bc0a78561036208ec2f385d324f20a5402780b6801f00f4024800902d605d46ce85bb0722012401e802508260774202840f025a00240ba816b025e15846ce8fb1027e12448b5400980120034335800e808f0a549f780b6801f0a549c680b68013003c0248009008e010c1004047804a0774091841326250026023804903b2015403785bb0722044c004868b00d20b1418e83251f5e020c45e807d048101be0248047015901560968019004e011c0248411081e101402a81ef053a052a02ac0190b7654ac162811b22d500b606580b6801f001c0078049029a00b414a80b7011201e2023c049008e0094037805502ae104c0aa415780de0154023814c82ab08e40ee414d801e0324087c3910af644340248295016e0224065c1fd009d01be023840f094a043a02ac047004a032c0249195004e015488680c9052a02dc033805902de060c04440558196011c0128049082600b40ee81d9232a009c14a94af016e019c02c816f0292022402a885300de04220a5cbc522d500962db802481ef2e345bf80f7172904b69a0812d003622ac0138049052a19a405b8067029a010c1008bf7029505361c8810f0b7615142778f4f00b205ac828414b804e156c01e804700b216ec08984910a8a45ac1584149813204e602980ec826b0ce40134129838a042498b81e8823f0b742e0400380062272084c003110d03be00184a281d7000c50940d780062862066c003143d031600188608173000c42e40ab81be040c07a40a784d61fe204bc12f1bd1021622c808480e300740384083863a09e2038c25d04d60652036c5150a4e095a01bc151027100d601b80351a5d00de01b825c806b34c4640844f055a0a5401a806d0aba112c04184c709b6136468a91af04b500d6156860508b211540388c19172a341c5cb80350cca081c10880eb01de343468c82e3267901c606280359a0e00d4694406d852a1764227800300da0fc4230845f07ea037c05a90a700e2460405b800d004e2824180867f213101b6640806d1a0e169c99987ef0eea306468a857905020a141088d0d1a4a087c68c406d990208840368097006a031468582811a21025e23180b5115606f2042c46301690116022811f07be105c01b80e9008208940484045823e0f7c01b88ab012203a405c87010212031c0558041012e118c22c865d089202d201bc037012100962088390802b00548988019004e0ce40e94015802a00945e38bc51bd20a543338661016e37cc6fa80451b2e021401a8de3018a03bc61b807920524f9c10881351b9900d62d383f10069021600a8de9004a01146cb8295016e03240e98067186e08846d482c9040a350c0b78dcc808b199c6f98295019209ac12c8c970a4636e407e81d1186e378c01e805301120312012c0c90cce03a41138072802b00940228085004203341f780c901d2080c112801500e6099c05340859bde37a431c866d1be6032414a859b016e021461b93211b5208246cb826b192e109406d81eb025236e2042c21501fa365c1358c96808b00946f7800d010a176c010807e804b00346f480c9021a0a5405b8045004e004c350866d004a07dc00186eb0caa0c0403ac1851f2500960098df300ea118422a83f707e21e2405a8c971bc6194c13f802505d50116064810d052a02dc6f4814908c21154001800d01ae052c02282e8829702dc00683011e3e55f487e8a1e8293003418090fd01ae18cc78f84e0821b074c00e833d004d00566f180cd044a365c0d181cc8023043400880148053349ca6c8028828f0154044414381be04da09fc5bb022104e605284de826f040c049810c81eb02740498014815302a407884ac811303d4044413381ea1672076c0f501d904be07a81ca805b120c016412b825600b208fc11f0059048e091802c825b122c016407d80fa4bda00bc1d9002d04a61268706824f39ec6ce4125a74a0e6a090c8110425046e15f822e823314cc29f4117803a0d0a044c3ab0111044e1d5838c82230eac1c9410f87560e3a00ac3d9002904361e8801482170f4c00a410388de005207fc3c7002903ce1e4801481e30dfc00a40ef87960052075c3bd0029038e1dd801481c317fc00a40df8bf6005206ec5e50029036e1c0801481ab17c400a40c5879e005205dc3c5002902a62788014814b0e8400a409d89fa0052047c00313c1021e0018a06809f0aec027821507fd012e00e86f909ea012c078830e808b006c0224083899a4fe203fc295016d01ee2a4801d0631017e02f81fc80ef121400a40298052009a02ec01d268100ae33c8074804b00741874013803a004a008c03d002216fc6f28f851cb2021c4414011a5c200f400e805d0c2216ec89a8e591f3a0f341df86f90026007400587b500ee43ac008802500f61eba012c49109ae00940a685cf03b9004604187b5001a002c04380b7092201dc0b28175264a072c0bb8139005607747d882ff0a5a185c34691b10b9a0cdc18e80110e6e0b246fd828b1c4d017600e8866805f1be4134402b835e0352014c0190019007601580290b56023c0ea8227044a0864111801d0eaa516c36a86351156008404b80190842198c03a807f02fe16f492c85c8803b00a42d5808f044a0074052805d03760174334802e80bb00ac37c805d0cd2092a02ec08f00520294062837b0b56089c04e8225003a) (ReplayFast.packedGroup 6 0x19405540258d6615840ad90c906a6201c17a850105a1008e00080c9001e021c2b18021001a0064013835f0529008617e80c900421ffc8249533004900860118020804b000400780748047061400086790192003c04395330fbe1e7c09d87910ac206443408685004e035c009806d0ed50086275800f0f521b1c36485d9097a030c00080c9001e021ca9987df0f3e005401380010192003c04395330fbe1e7c3ea8f450fa61eec11f8367069222f40ad914f019e507401d804b01ae4ffc5668375017e04da00ac33906d1003e0b990bf0166000485f8021001e03240978015021a00146f1844f0f36023ca5880d1087223044658105020619ac33483f92bc9008603d80270192006c00fc109262e0ce40f4400ba5d200a2004c0010f2206ac0434007813a050a000c03f000e00b40058001003e0a5401e86390e1600240648041016e00848c18089028e014c0114021809e14f499b931f05be016a003c02d0016000431c842501b6007c14a803d001202fc05b80410042008c990931f00c2001a011c02d0016000401e80090192013c012852102ea03e44294021800218e4005802d007a077400f81d9052a109400480c9261a026404d804f00d646dc0a4401f800200b431c80090cd9005e1a9879a8017000414a825d04e609ac004802d0cda002c05b8017005a0054004853d02d636747d8867305864aac34d400b801200b43368001052a02dc005804f1c2630bc10d400b805a002a00bc009016e42dc99b8043058604d2000c335019222ac01080e9001200b40008225018e007c21283450cba005c042820c803f00b40108009008a0282004c023005a0024005c1750029002601182f90bb20b0c024800d0012199c00586790d8e1ffc82487f7205a032402380b700ce03544558031004e2aec3c4847102c20332005c0c9008e02dc03380bf01aa037445580310ac201241618027004600b401c80fd01f60054090816d0016198401980e904ba064c9a8803503de06dc8028647023e00da004c2c3004e002433380588013013405f80d501ba2dfc4558031029e15840248047005a002408580a50cce00b4212801f00a2152c1c580a91e26050424f405185861a6a004c2c301e200247aa404d858600b463788ab0092011c01380c9010a46dc33382e50b5e0162024c047016e0b0c013802301921b5c06f80490122019c31c80588093008c0b786d7216a02b2023c8ab00460b0c01382f90bb203241818309001a1a0436387ff2092015c0704041805a0052011c023007f22ac018c02d008e0322011c02d019200c43338661032644cc91b84db099a0e947de80e50066008c14a80b70416460c04440238066199c16180c901d2010402a87630bfa17cc011854b27b900ce01680c91902089c074803c806300cc45580c9007e01240428030807f22ac0648085005a199c2128c81006100ce33080d501ba00cc2d68313022900ce07080d501ba064401680c9056e03a43338051023a07ec01f825904ba109407892ef006500fe08e858d092a199c07080c901d2035406f80dd0322158401682c104e219d415280a7024e057c0ee803f1eaa0132028c08102f5011e09780148067082c05b4031805a391410682bd1d7d00b6455802d006601c401380310146030422780c9008e019404f808902a2014c2348051025e041c86487570fb2015ea82879a80a344e40374047805a00cc13580310192027c05b80670cd62dfc5c0853d009e011c00685010dc900c60198294805b032404f8033006218fc14a80b700ce19ac23480510af63e5c02b85bd03ca0b0c013802d00b1015e0ee8149009d014602b8033006218fc02880051eba0324455809f0cd60a5409781170ac2009c05b857b00c60034280805f00d1015e01980310c7e001432d80c908d233f4ac6810880a3014401980310586009c0f180b70b7a16cc31f80c9013e019c02c816b02ea015c18883050019014623480310b0600cc0f280050c7e196c12c94c3037201bc064403188d200c402880c9262e01be0848cfc806311a40288033000a03241f7809f0c72196c331866b1bc6325c6fa8df3017a37bc01880ef011604e4ac64051915603240198005013e18e43878f5d022e009c037820103aa0a54331866b016e540c031800d0a021a7c3f1813d06720142037c295025e158405b866b04b2018c0068501216e4f9c034c3390085018e33585db0602011c0ba8ec0806719a40318033008a01ca031c0d30121015640485610afe45ac0c8832700a9010e0a28130807b012404a402d80a60222012ce451cda082477b4005800a01fa007c34b016500263378696800b001407f80f30092013c0248005017603cc07180ff000f080c29e88af000e2fe42828b7e800f0b8c9f34005801204ac004812d009204bc2b0800f004a001408885b1052a011c05b827f001a14f40278501060e20a2002c049005a103c2088043000e0014007812d001204bc0a78561295e19ac02380ed001a03dc280803c805b0014012800f009238fc089857b052a00b2012c00f025a0024097814f0ac2012424884f5004a001401ec66b052a02dc01685d3009d0096007812d001204bc0a78049004a04cc1c8810f0cc60a541d2857b0b0616ec073844d0162018a012c025001e002409680490826103c202838903ba1244097814f007a01562b0831f229d)) (q (ReplayFast.packedGroup 4 0x240fb80c90016115405a80bf000e0034049800f019a0d3400893a3004d001e0a980930aba006406f800701ea1acc1838fb30d7e2282005c003001200140648097001e03341a680171dc500160008009001e000c066834d03ee03242278005020602d4325808d097a002a002c0010006001400680c902660004001800903ee0064013800f019a032419c878d02021e6c388812501d5004e00085010012003c00180cd0032009c37481f702320d34064833906c21e543cb8799205a40643d8855720661e6c25b84bd0cf20c1c06c8fb2800b000c004800f019a0d3435284ed000a03ac009913d004e153401782fd284d004e40f879f0012003c00180cd069a51d2002c005000200240078003019a07dc1a681f1004e00741bb8539089e031405c88ed005214243778013159a1b143e4861f07f5004e009802a800b00240078003019a20643db8f088007017401380031e9e006c06483390251000e02e80270036032400f8001038a55f4881810d00ee00140018de2801300242b18021001a0064013800f067244dc21840098ac600840068019004e0e5400080c9001e021ca9987df0f3e158c010800d0032009c00482f9002900260118001016e032400780872a661f7c3ad84610ac600840068019004e14d4012879100120344914803b0bc6) (q (ReplayFast.packedGroup 2 0x80c0338c6f0cc2199c970932d1df61f4495b95a28017000400280030192001c057800b016e0bec009800d0bb63bda005c0010006032400380af000a083419a8294800f0024001879b000202fc001800903ee03240058455016a024c00291710aba1e240a9800701aa037431e93cb0b25001e0008003000a) (ReplayFast.packedGroup 0 0x58001016e0a5411880908003000400180c9000e02bc002800903ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31831 : (runProg 6 (evenMask 217) (s31831,get4 s31831 0) p31831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h27 h32 h64 h76 h78 h87 h88 h90 h93 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R Z5167 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1967,(R (R Z6710 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2674,Z7407,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z184 76),Z4232,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u23 Z1161 23),Z5311,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2090,(R Z6918 u16 16),Z2090,Z2090⟩,⟨(R u26 Z2959 26),Z7599,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z375 u16 16),Z4684,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u32 Z1431 32),(R Z5682 u27 27),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7069,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7848 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z615 76),Z4880,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1769,(R (R Z6028 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R Z7293 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3926 u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,(R Z5190 u78 78),Z1025,Z1025⟩,⟨Z1990,(R (R Z6763 u64 64) u128 128),Z1990,Z1990⟩,⟨(R Z2757 u56 56),Z7444,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z244,Z4306,Z244,Z244⟩,⟨(R u93 Z1292 93),Z5387,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,Z6937,Z2178,Z2178⟩,⟨(R Z2998 u90 90),(R (R Z7696 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z394,Z4728,Z394,Z394⟩,⟨(R u93 Z1507 93),(R Z5705 u27 27),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2322 109),Z7141,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z724,Z4903,Z724,Z724⟩,⟨(R u107 Z1819 107),(R Z6234 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z7314 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4122 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z2038,(R (R Z6792 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2780,(R (R Z7473 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z292,(R Z4504 u27 27),Z292,Z292⟩,⟨(R u26 Z1320 26),(R Z5447 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2224 43),Z6988,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,(R (R Z7762 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u76 Z489 76),(R Z4772 u27 27),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1538 26),Z5820,(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u45 Z2338 45),(R Z7184 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3263⟩,⟨⟨Z776,(R Z5081 u78 78),Z776,Z776⟩,⟨Z1870,(R Z6286 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R Z7351 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4171 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1126,Z5289,Z1126,Z1126⟩,⟨Z2064,Z6853,Z2064,Z2064⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7531,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z333,Z4644,Z333,Z333⟩,⟨Z1393,Z5494,Z1393,Z1393⟩,⟨Z2242,(R (R Z7026 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3102,(R (R Z7802 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z593 76),Z4808,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u32 (R Z1647 u24 24) 32) u64 64),Z5844,(R (R u32 (R Z1647 u24 24) 32) u64 64),(R (R u32 (R Z1647 u24 24) 32) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7252,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3454⟩,⟨⟨Z906,(R (R Z5130 u27 27) u78 78),Z906,Z906⟩,⟨(R u109 Z1918 109),(R (R Z6448 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2652,(R Z7379 u16 16),Z2652,Z2652⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z5172 u78 78),Z993,Z993⟩,⟨Z1975,Z6718,Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z7414,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z190,Z4244,Z190,Z190⟩,⟨(R u23 Z1165 23),Z5319,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u120 Z2094 120),(R Z6924 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2973,Z7608,Z2973,Z2973⟩⟩,⟨⟨Z380,Z4690,Z380,Z380⟩,⟨(R u76 Z1459 76),(R Z5687 u27 27),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u45 Z2309 45),Z7086,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u45 Z622 45),Z4886,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,Z6078,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z7298 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z5196 u27 27),Z1029,Z1029⟩,⟨Z1994,(R Z6769 u16 16),Z1994,Z1994⟩,⟨Z2768,Z7451,Z2768,Z2768⟩⟩,⟨⟨Z258,Z4358,Z258,Z258⟩,⟨(R u26 Z1308 26),Z5400,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2201,Z6942,Z2201,Z2201⟩,⟨(R u43 Z3011 43),(R (R Z7722 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4753 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u93 Z1514 93),Z5793,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2326 109),(R (R Z7157 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3209⟩,⟨⟨(R Z748 u16 16),(R Z5064 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R Z6252 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4132 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5251 u27 27),Z1103,Z1103⟩,⟨Z2046,Z6809,Z2046,Z2046⟩,⟨Z2804,(R (R Z7482 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z297 u78 78),(R Z4512 u27 27),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1324 26),(R Z5453 u27 27),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2229 107),Z6997,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3075 u64 64),Z7776,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4781,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5826,Z1572,Z1572⟩,⟨(R u109 Z2358 109),Z7193,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩,⟨⟨(R u76 Z821 76),(R Z5086 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1876,Z6298,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7358 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4180 u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u88 Z1132 88),Z5293,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u120 Z2078 120),Z6865,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7545 u64 64) u128 128),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4648,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1398,Z5501,Z1398,Z1398⟩,⟨(R u43 Z2247 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),Z7819,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4841 u27 27),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),Z5851,(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7259,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R Z931 u90 90),(R (R Z5135 u27 27) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1931 109),(R (R Z6568 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2662,Z2662⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R Z5177 u78 78),Z1003,Z1003⟩,⟨Z1981,Z6727,Z1981,Z1981⟩,⟨(R u113 Z2719 113),Z7419,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5324,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2984,(R (R Z7622 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u88 Z385 88),Z4701,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1495 93),(R Z5692 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z7100,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4891,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1780,(R Z6108 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z7303 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4020,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1034 88),Z5207,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2017,(R Z6774 u16 16),Z2017,Z2017⟩,⟨(R u120 Z2772 120),Z7457,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z267,(R Z4480 u27 27),Z267,Z267⟩,⟨(R u26 Z1312 26),Z5409,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2205,Z6960,Z2205,Z2205⟩,⟨(R u107 Z3033 107),Z7733,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4761 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1518 93),Z5804,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2330 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z752,(R Z5068 u78 78),Z752,Z752⟩,⟨Z1853,(R Z6260 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7325 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4156 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,(R Z5256 u27 27),Z1113,Z1113⟩,⟨Z2050,Z6834,Z2050,Z2050⟩,⟨(R u120 Z2818 120),(R (R Z7487 u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u23 Z308 23),Z4618,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1329 26),Z5479,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2234 107),Z7005,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3082,Z7782,Z3082,Z3082⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4787 u27 27),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u23 Z1592 23),Z5831,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2381 u78 78),Z7210,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,Z6328,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z7363 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4188 u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1136 88),Z5298,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2082,(R (R Z6877 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u113 Z2924 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4656,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1409,Z5508,Z1409,Z1409⟩,⟨(R u107 Z2270 107),(R Z7053 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3119 45),(R (R Z7831 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4847 u27 27),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5860,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,(R (R Z7271 u64 64) u128 128),Z2483,Z2483⟩,Z3467⟩,⟨⟨Z936,(R Z5158 u78 78),Z936,Z936⟩,⟨Z1955,(R (R Z6598 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u120 Z2666 120),(R Z7393 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1016 88),(R Z5182 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1986,(R (R Z6747 u64 64) u128 128),Z1986,Z1986⟩,⟨Z2731,Z7435,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4292,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R Z5358 u27 27),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2155,Z6932,Z2155,Z2155⟩,⟨(R Z2994 u90 90),(R (R Z7631 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z390,Z4708,Z390,Z390⟩,⟨(R u93 Z1500 93),(R Z5697 u27 27),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2317 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3201⟩,⟨⟨(R Z693 u16 16),Z4896,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6170 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7307 u16 16),Z2522,Z2522⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),Z5215,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2022,Z6780,Z2022,Z2022⟩,⟨(R u120 Z2776 120),Z7464,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z283,(R Z4492 u27 27),Z283,Z283⟩,⟨(R u26 Z1316 26),Z5416,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2214 43),Z6965,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7743,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4766 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u32 (R u26 Z1532 26) 32),Z5810,(R u32 (R u26 Z1532 26) 32),(R u32 (R u26 Z1532 26) 32)⟩,⟨(R u45 Z2334 45),(R Z7175 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z772,(R Z5073 u78 78),Z772,Z772⟩,⟨Z1862,(R Z6272 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4166 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1122 88),Z5282,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2056,Z6849,Z2056,Z2056⟩,⟨(R u120 Z2867 120),Z7517,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u23 Z320 23),Z4628,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1388,Z5486,Z1388,Z1388⟩,⟨(R u107 Z2238 107),Z7016,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3098,(R (R Z7790 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u107 Z556 107),Z4804,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,Z5838,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7239,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5099 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,Z6416,Z1888,Z1888⟩,⟨Z2628,(R Z7368 u16 16),Z2628,Z2628⟩,Z3761⟩⟩,⟨⟨⟨Z177,Z4220,Z177,Z177⟩,⟨Z1141,Z5304,Z1141,Z1141⟩,⟨Z2086,(R (R Z6900 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2946,(R (R Z7587 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4673,Z357,Z357⟩,⟨Z1413,(R Z5677 u27 27),Z1413,Z1413⟩,⟨(R u107 Z2274 107),(R Z7064 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7839 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z610 76),Z4873,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1754,Z5867,Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨(R Z983 u87 87),(R Z5163 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1962,(R (R Z6686 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2670,Z7398,Z2670,Z2670⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5169 u78 78),Z989,Z989⟩,⟨Z1969,(R (R Z6712 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2678,(R (R Z7410 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z185 76),Z4234,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u23 Z1162 23),Z5312,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u120 Z2091 120),(R Z6919 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u26 Z2961 26),Z7600,(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4685,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u76 Z1447 76),(R Z5684 u27 27),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2299 45),Z7073,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7850 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z616 76),Z4882,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1770,(R Z6038 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R Z7294 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3970,Z35,Z35⟩,⟨(R u88 Z1026 88),(R Z5191 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1991,(R Z6764 u16 16),Z1991,Z1991⟩,⟨(R u120 Z2762 120),Z7445,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z247,Z4308,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5391,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6938,Z2180,Z2180⟩,⟨Z2999,Z7703,Z2999,Z2999⟩⟩,⟨⟨(R u88 Z395 88),Z4732,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1509 93),(R Z5706 u27 27),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2323 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z735,(R Z5057 u78 78),Z735,Z735⟩,⟨(R u107 Z1827 107),(R Z6236 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7315 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1100,Z5221,Z1100,Z1100⟩,⟨Z2041,Z6795,Z2041,Z2041⟩,⟨Z2785,Z7475,Z2785,Z2785⟩⟩,⟨⟨(R Z294 u78 78),(R Z4506 u27 27),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1321 26),(R Z5449 u27 27),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2226 107),Z6990,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3067,(R (R Z7765 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u76 Z500 76),Z4775,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1539,Z5822,Z1539,Z1539⟩,⟨(R u45 Z2339 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩,⟨⟨(R u76 Z808 76),(R Z5082 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1873,(R Z6288 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R Z4172 u78 78),Z139,Z139⟩,⟨Z1127,Z5290,Z1127,Z1127⟩,⟨Z2067,(R (R Z6855 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7534,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z335,Z4645,Z335,Z335⟩,⟨Z1394,Z5497,Z1394,Z1394⟩,⟨(R u43 Z2243 43),Z7027,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3103 u128 128),(R (R Z7807 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u76 Z594 76),Z4810,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u32 (R Z1648 u16 16) 32) u64 64),Z5845,(R (R u32 (R Z1648 u16 16) 32) u64 64),(R (R u32 (R Z1648 u16 16) 32) u64 64)⟩,⟨Z2435,Z7255,Z2435,Z2435⟩,Z3455⟩,⟨⟨Z922,(R (R Z5131 u27 27) u78 78),Z922,Z922⟩,⟨(R u109 Z1924 109),(R (R Z6530 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2659 120),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R Z5173 u78 78),Z997,Z997⟩,⟨Z1976,Z6722,Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z7415,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨(R u23 Z1166 23),Z5320,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u120 Z2095 120),(R Z6925 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2975,Z7613,Z2975,Z2975⟩⟩,⟨⟨Z381,Z4692,Z381,Z381⟩,⟨(R (R Z1461 u90 90) u96 96),(R Z5688 u27 27),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u45 Z2310 45),Z7088,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u45 Z625 45),Z4887,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1775,Z6080,Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R Z7299 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z1995,(R Z6770 u16 16),Z1995,Z1995⟩,⟨Z2769,(R (R Z7452 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z261,Z4362,Z261,Z261⟩,⟨(R u26 Z1309 26),Z5403,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2202,Z6944,Z2202,Z2202⟩,⟨(R u43 Z3016 43),Z7728,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4756 u27 27) u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u93 Z1515 93),Z5796,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2327 109),Z7158,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5065 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R Z6254 u16 16),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7321 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨Z87,(R (R Z4142 u27 27) u78 78),Z87,Z87⟩,⟨Z1104,(R Z5252 u27 27),Z1104,Z1104⟩,⟨Z2047,Z6811,Z2047,Z2047⟩,⟨(R u23 Z2807 23),Z7483,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z298 u78 78),Z4592,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1325 26),Z5473,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2230 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3077 u64 64),Z7777,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4782,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u32 (R u23 Z1580 23) 32),Z5827,(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,⟨(R u109 Z2360 109),Z7200,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5087 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1877,Z6314,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7360 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨Z164,(R Z4182 u78 78),Z164,Z164⟩,⟨(R u88 Z1133 88),Z5295,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2079,(R (R Z6868 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7551 u64 64) u128 128),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z348,Z4650,Z348,Z348⟩,⟨Z1399,Z5502,Z1399,Z1399⟩,⟨(R u43 Z2248 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3111 45),(R (R Z7822 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4843 u27 27),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1678,Z5854,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z7261,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3462⟩,⟨⟨Z932,(R (R Z5136 u27 27) u78 78),Z932,Z932⟩,⟨(R u109 Z1936 109),Z6570,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2663,(R Z7388 u16 16),Z2663,Z2663⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R Z5178 u78 78),Z1004,Z1004⟩,⟨Z1982,(R (R Z6730 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z7421,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4254,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1239 88),Z5325,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6929 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2986,Z7623,Z2986,Z2986⟩⟩,⟨⟨(R u88 Z387 88),Z4703,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u93 Z1497 93),(R Z5693 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z7103,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4892,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1781,Z6160,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z7304 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,(R Z5210 u27 27),Z1039,Z1039⟩,⟨Z2018,(R Z6775 u16 16),Z2018,Z2018⟩,⟨(R u120 Z2773 120),Z7459,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z270,(R Z4482 u27 27),Z270,Z270⟩,⟨(R u26 Z1313 26),Z5410,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2206,Z6961,Z2206,Z2206⟩,⟨(R u107 Z3035 107),Z7736,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4762 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,Z5805,Z1519,Z1519⟩,⟨(R u45 Z2331 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z753,(R Z5070 u78 78),Z753,Z753⟩,⟨Z1856,(R Z6264 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7327 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4160 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z5257 u27 27),Z1114,Z1114⟩,⟨Z2051,(R (R Z6838 u64 64) u128 128),Z2051,Z2051⟩,⟨(R u120 Z2819 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z309,Z4620,Z309,Z309⟩,⟨(R u26 Z1330 26),Z5480,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2235 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3087,Z7783,Z3087,Z3087⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4793,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u93 Z1610 93),Z5835,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7225,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,Z6334,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R Z7364 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4196,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1137 88),Z5300,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u120 Z2083 120),(R (R Z6880 u64 64) u128 128),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2928 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4664,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1410,(R Z5673 u27 27),Z1410,Z1410⟩,⟨(R u107 Z2271 107),(R Z7054 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3134 109),(R (R Z7832 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4848 u27 27),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5861,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u128 128),Z7276,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3488⟩,⟨⟨(R Z960 u27 27),(R Z5159 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1956,(R (R Z6600 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u120 Z2667 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1021 88),(R Z5184 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1987,(R Z6748 u16 16),Z1987,Z1987⟩,⟨Z2734,Z7440,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4293,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z5360 u27 27),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2175,Z6933,Z2175,Z2175⟩,⟨(R Z2995 u90 90),(R (R Z7632 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u88 Z391 88),Z4722,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1501 93),(R Z5699 u27 27),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2319 109),Z7137,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3202⟩,⟨⟨(R Z694 u16 16),Z4897,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6172 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R Z7309 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2029,Z6784,Z2029,Z2029⟩,⟨Z2777,(R (R Z7467 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z285,(R Z4494 u27 27),Z285,Z285⟩,⟨(R u26 Z1317 26),Z5417,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2221 43),Z6966,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),(R (R Z7747 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4767 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u32 Z1533 32),Z5815,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u45 Z2335 45),(R Z7179 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z773,(R (R Z5076 u27 27) u78 78),Z773,Z773⟩,⟨Z1864,(R Z6276 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z7344 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4168 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1123 88),Z5283,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2058,Z6850,Z2058,Z2058⟩,⟨(R u120 Z2869 120),Z7522,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z328,Z4630,Z328,Z328⟩,⟨Z1389,Z5487,Z1389,Z1389⟩,⟨(R u107 Z2239 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3099 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4805,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1623 u87 87) u96 96),Z5840,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7246,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,Z6434,Z1889,Z1889⟩,⟨Z2648,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3762⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4224,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1146,Z5305,Z1146,Z1146⟩,⟨(R u120 Z2087 120),Z6915,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u26 Z2950 26),Z7593,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z360,Z4674,Z360,Z360⟩,⟨(R u32 (R u26 Z1424 26) 32),(R Z5678 u27 27),(R u32 (R u26 Z1424 26) 32),(R u32 (R u26 Z1424 26) 32)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7065 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3143 109),(R (R Z7841 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z612 76),Z4875,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1755,Z5868,Z1755,Z1755⟩,⟨(R u113 Z2506 113),Z7288,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3505⟩,⟨⟨(R Z984 u87 87),(R Z5164 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1964,(R (R Z6688 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u120 Z2671 120),Z7401,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R Z5170 u78 78),Z991,Z991⟩,⟨Z1970,(R Z6715 u16 16),Z1970,Z1970⟩,⟨(R u49 Z2682 49),Z7412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z186,Z4236,Z186,Z186⟩,⟨(R u23 Z1163 23),(R Z5315 u27 27),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u120 Z2092 120),(R Z6922 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u26 Z2962 26),Z7601,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4687,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1448,(R Z5685 u27 27),Z1448,Z1448⟩,⟨(R u45 Z2300 45),Z7078,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R (R Z7851 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z617 76),Z4883,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1771,(R Z6040 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7296 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3978 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1027 88),(R Z5192 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1992,(R Z6765 u16 16),Z1992,Z1992⟩,⟨(R u120 Z2763 120),Z7449,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z249,Z4350,Z249,Z249⟩,⟨(R u93 Z1299 93),Z5392,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,Z6940,Z2199,Z2199⟩,⟨(R u43 Z3005 43),(R (R Z7704 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4751 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u93 Z1510 93),(R Z5707 u27 27),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2324 109),(R (R Z7151 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z746 u16 16),(R Z5058 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),(R Z6240 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7316 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R Z5249 u27 27),Z1101,Z1101⟩,⟨Z2043,Z6798,Z2043,Z2043⟩,⟨Z2787,(R (R Z7478 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R Z4508 u27 27),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1322 26),(R Z5451 u27 27),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2227 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3073 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4776,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1554 93),Z5823,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2356 109),Z7191,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3327⟩,⟨⟨(R u76 Z810 76),(R Z5083 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1874,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1874,Z1874⟩,⟨(R u113 Z2602 113),(R Z7353 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z4177 u78 78),Z141,Z141⟩,⟨Z1128,Z5291,Z1128,Z1128⟩,⟨Z2076,Z6858,Z2076,Z2076⟩,⟨(R u120 Z2878 120),(R (R Z7538 u64 64) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z341,Z4646,Z341,Z341⟩,⟨Z1395,Z5498,Z1395,Z1395⟩,⟨(R u43 Z2244 43),(R (R Z7030 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3104 u128 128),(R (R Z7811 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4811,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),Z5846,(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u24 24) 32) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z7256 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3456⟩,⟨⟨Z928,(R (R Z5132 u27 27) u78 78),Z928,Z928⟩,⟨(R u109 Z1925 109),(R (R Z6532 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2660 120),(R Z7383 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R Z5175 u78 78),Z998,Z998⟩,⟨Z1979,Z6724,Z1979,Z1979⟩,⟨(R u113 Z2714 113),Z7417,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4248,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1167 23),Z5321,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2097,(R Z6926 u16 16),Z2097,Z2097⟩,⟨Z2978,(R (R Z7617 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z382 88),Z4698,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1493 93),(R Z5690 u27 27),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2311 45),(R (R Z7094 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u109 Z657 109),Z4888,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R (R Z6098 u64 64) u128 128),Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z7301 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1032 88),Z5203,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1996,(R Z6771 u16 16),Z1996,Z1996⟩,⟨Z2770,Z7455,Z2770,Z2770⟩⟩,⟨⟨Z262,Z4366,Z262,Z262⟩,⟨(R u26 Z1310 26),Z5406,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2203,(R (R Z6945 u64 64) u128 128),Z2203,Z2203⟩,⟨(R u107 Z3028 107),(R (R Z7729 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z401,(R Z4759 u78 78),Z401,Z401⟩,⟨(R u93 Z1516 93),Z5799,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2328 109),(R (R Z7162 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨Z750,(R Z5066 u78 78),Z750,Z750⟩,⟨Z1849,(R Z6256 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z7322 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩⟩,⟨⟨⟨Z88,(R (R Z4144 u27 27) u78 78),Z88,Z88⟩,⟨Z1105,(R Z5253 u27 27),Z1105,Z1105⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,⟨(R u120 Z2815 120),Z7484,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4596,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1326 26),Z5474,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2232 107),Z7003,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3078 u64 64),Z7778,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4783,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u32 (R u23 Z1581 23) 32),Z5829,(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,⟨(R u109 Z2361 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5090 u27 27) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,Z6316,Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4184 u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1134 88),Z5296,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2080,Z6870,Z2080,Z2080⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7556 u64 64) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z349 u87 87),Z4652,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1407,Z5506,Z1407,Z1407⟩,⟨(R u43 Z2250 43),(R Z7037 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3113 45),Z7823,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4844 u27 27),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5855,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2479,Z7263,Z2479,Z2479⟩,Z3464⟩,⟨⟨(R Z933 u90 90),(R (R Z5137 u27 27) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1939,Z6586,Z1939,Z1939⟩,⟨Z2664,(R Z7390 u16 16),Z2664,Z2664⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R Z5180 u78 78),Z1005,Z1005⟩,⟨Z1984,(R Z6732 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2725 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4256,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5326,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6930 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,(R (R Z7626 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z388,Z4704,Z388,Z388⟩,⟨(R u93 Z1498 93),(R Z5695 u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3191⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4893,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1782,(R (R Z6166 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7305 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨Z2020,(R Z6777 u16 16),Z2020,Z2020⟩,⟨(R u120 Z2774 120),(R (R Z7460 u64 64) u128 128),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z272,(R Z4484 u27 27),Z272,Z272⟩,⟨(R u26 Z1314 26),Z5411,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2212 43),Z6962,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7739,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z455,(R Z4763 u78 78),Z455,Z455⟩,⟨(R u32 (R u26 Z1530 26) 32),Z5806,(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨(R u45 Z2332 45),(R Z7173 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z755,(R Z5071 u78 78),Z755,Z755⟩,⟨Z1858,(R Z6266 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7328 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4162 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,Z5279,Z1115,Z1115⟩,⟨Z2053,Z6839,Z2053,Z2053⟩,⟨(R u120 Z2821 120),Z7492,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u23 Z310 23),Z4624,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u26 Z1333 26),Z5481,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2236 107),Z7012,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3092,(R (R Z7786 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z551 107),Z4798,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1611 93),Z5836,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7226 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R (R Z6346 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7365 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4206 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1138,Z5301,Z1138,Z1138⟩,⟨Z2084,(R (R Z6883 u64 64) u128 128),Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z7584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,Z4668,Z353,Z353⟩,⟨Z1411,(R Z5674 u27 27),Z1411,Z1411⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7057 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 Z3137 109),Z7833,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z608 76),Z4868,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1731,Z5862,Z1731,Z1731⟩,⟨(R Z2485 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3491⟩,⟨⟨Z970,(R Z5160 u78 78),Z970,Z970⟩,⟨Z1957,(R (R Z6626 u64 64) u128 128),Z1957,Z1957⟩,⟨Z2668,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1022 88),(R Z5185 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1988,Z6750,Z1988,Z1988⟩,⟨Z2754,Z7442,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z237 65),Z4295,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5362 u27 27),Z1254,Z1254⟩,⟨Z2176,Z6935,Z2176,Z2176⟩,⟨(R Z2996 u90 90),Z7688,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z392,Z4724,Z392,Z392⟩,⟨(R u93 Z1503 93),(R Z5700 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2320 109),Z7138,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3203⟩,⟨⟨(R Z695 u16 16),Z4901,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6230 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z7310 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1088 93),Z5217,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2032,Z6785,Z2032,Z2032⟩,⟨Z2778,Z7469,Z2778,Z2778⟩⟩,⟨⟨Z286,(R Z4496 u27 27),Z286,Z286⟩,⟨(R u26 Z1318 26),(R Z5445 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2222 43),Z6967,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R (R Z7753 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u26 Z478 26),Z4768,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u32 Z1534 32),Z5816,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u45 Z2336 45),(R Z7180 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z774,(R Z5079 u78 78),Z774,Z774⟩,⟨Z1866,(R Z6278 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7348 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4169 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),Z5284,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2060,Z6851,Z2060,Z2060⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7523,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z330,Z4638,Z330,Z330⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u107 Z2240 107),Z7022,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3100 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4806,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u32 Z1626 32),Z5841,(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7247 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3451⟩,⟨⟨Z883,(R Z5101 u78 78),Z883,Z883⟩,⟨Z1890,Z6436,Z1890,Z1890⟩,⟨(R Z2650 u56 56),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4228,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u23 Z1159 23),Z5306,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2088,(R (R Z6916 u64 64) u128 128),Z2088,Z2088⟩,⟨Z2952,(R (R Z7596 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z366,Z4675,Z366,Z366⟩,⟨(R u32 (R u26 Z1426 26) 32),(R Z5679 u27 27),(R u32 (R u26 Z1426 26) 32),(R u32 (R u26 Z1426 26) 32)⟩,⟨(R u107 Z2276 107),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3145 109),(R (R Z7842 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z613 76),Z4877,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3506⟩,⟨⟨(R Z985 u87 87),(R Z5165 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1965,(R (R Z6700 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u120 Z2672 120),Z7402,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R Z5171 u78 78),Z992,Z992⟩,⟨Z1973,Z6716,Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z7413,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u76 Z187 76),Z4242,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u23 Z1164 23),Z5318,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2093,(R Z6923 u16 16),Z2093,Z2093⟩,⟨(R u26 Z2965 26),(R (R Z7604 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4688,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u76 Z1449 76),(R Z5686 u27 27),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2301 45),(R (R Z7081 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3176,(R (R Z7852 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z618,Z4884,Z618,Z618⟩,⟨Z1772,Z6065,Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R Z7297 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3980 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1028 88),Z5193,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1993,(R Z6766 u16 16),Z1993,Z1993⟩,⟨(R u120 Z2764 120),Z7450,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z256,Z4352,Z256,Z256⟩,⟨(R Z1304 u90 90),Z5397,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2200,Z6941,Z2200,Z2200⟩,⟨(R u43 Z3007 43),Z7716,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z397,(R Z4752 u78 78),Z397,Z397⟩,⟨(R u93 Z1513 93),Z5790,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2325 109),Z7152,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5061 u27 27) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1830 107),(R Z6250 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R Z7318 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5250 u27 27),Z1102,Z1102⟩,⟨Z2044,(R (R Z6805 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2801,Z7479,Z2801,Z2801⟩⟩,⟨⟨Z296,(R Z4510 u27 27),Z296,Z296⟩,⟨(R u26 Z1323 26),(R Z5452 u27 27),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2228 107),Z6992,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3074 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),Z5825,(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,⟨(R u109 Z2357 109),Z7192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨Z812,(R Z5085 u78 78),Z812,Z812⟩,⟨Z1875,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7357 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨Z160,(R Z4178 u78 78),Z160,Z160⟩,⟨Z1131,Z5292,Z1131,Z1131⟩,⟨Z2077,(R (R Z6862 u64 64) u128 128),Z2077,Z2077⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7541,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z344,Z4647,Z344,Z344⟩,⟨Z1397,Z5500,Z1397,Z1397⟩,⟨(R u43 Z2245 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3105,(R (R Z7817 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z597 76),Z4812,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),Z5850,(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7258,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3458⟩,⟨⟨(R Z930 u90 90),(R (R Z5133 u27 27) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1930 109),Z6538,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2661 120),(R Z7384 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R Z5176 u78 78),Z999,Z999⟩,⟨Z1980,Z6725,Z1980,Z1980⟩,⟨(R u113 Z2718 113),Z7418,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4250,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5322,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6927 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2983,Z7619,Z2983,Z2983⟩⟩,⟨⟨Z384,Z4700,Z384,Z384⟩,⟨(R u93 Z1494 93),(R Z5691 u27 27),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z7098,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u109 Z659 109),Z4889,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R (R Z6100 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z7302 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1033 88),Z5206,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2006,(R Z6773 u16 16),Z2006,Z2006⟩,⟨(R u120 Z2771 120),Z7456,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z263,(R Z4478 u27 27),Z263,Z263⟩,⟨(R u26 Z1311 26),Z5407,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2204,(R (R Z6958 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u107 Z3031 107),(R (R Z7732 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4760 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1517 93),Z5802,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2329,(R (R Z7169 u64 64) u128 128),Z2329,Z2329⟩,(R Z3232 u64 64)⟩,⟨⟨Z751,(R Z5067 u78 78),Z751,Z751⟩,⟨Z1850,(R Z6258 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z7323 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4154 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1112,(R Z5255 u27 27),Z1112,Z1112⟩,⟨Z2049,(R (R Z6817 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u120 Z2816 120),(R (R Z7485 u64 64) u128 128),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z300,Z4612,Z300,Z300⟩,⟨(R u26 Z1327 26),Z5476,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2233 107),Z7004,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3080,(R (R Z7781 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4784,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u32 Z1582 32),Z5830,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2363 109),Z7205,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z6326,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7362 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4186 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1135 88),Z5297,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u120 Z2081 120),(R (R Z6873 u64 64) u128 128),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2921 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4654,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1408,Z5507,Z1408,Z1408⟩,⟨(R u107 Z2269 107),Z7044,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3117 45),(R (R Z7829 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4846 u27 27),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5856,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3465⟩,⟨⟨(R Z934 u90 90),(R Z5157 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1943,Z6588,Z1943,Z1943⟩,⟨(R u120 Z2665 120),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R Z5181 u78 78),Z1009,Z1009⟩,⟨Z1985,Z6742,Z1985,Z1985⟩,⟨(R u113 Z2726 113),Z7434,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4266 u27 27),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z5357 u27 27),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2993,(R (R Z7629 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u88 Z389 88),Z4706,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u93 Z1499 93),(R Z5696 u27 27),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z7128,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3193⟩,⟨⟨(R Z692 u16 16),Z4895,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1784,(R (R Z6168 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1067 u29 29),Z5214,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2021,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2021,Z2021⟩,⟨(R u120 Z2775 120),Z7463,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z277,(R Z4488 u27 27),Z277,Z277⟩,⟨(R u26 Z1315 26),Z5415,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2213 43),Z6963,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R (R Z7740 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z459,(R Z4765 u78 78),Z459,Z459⟩,⟨(R u32 (R u26 Z1531 26) 32),Z5808,(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨(R u45 Z2333 45),(R Z7174 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3237⟩,⟨⟨Z758,(R Z5072 u78 78),Z758,Z758⟩,⟨Z1859,(R Z6270 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7330 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4164 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1121 u24 24),Z5280,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2054,(R (R Z6847 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2839 u87 87),(R (R Z7500 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z315,Z4626,Z315,Z315⟩,⟨Z1387,Z5483,Z1387,Z1387⟩,⟨(R u107 Z2237 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3093,Z7787,Z3093,Z3093⟩⟩,⟨⟨(R u107 Z554 107),(R Z4801 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1614 93),Z5837,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7238,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z6348 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2626,(R Z7366 u16 16),Z2626,Z2626⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4208 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨(R u120 Z2085 120),(R Z6885 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,Z7586,Z2942,Z2942⟩⟩,⟨⟨Z354,Z4672,Z354,Z354⟩,⟨Z1412,(R Z5675 u27 27),Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R Z7062 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R (R Z7836 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u76 Z609 76),Z4870,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1742,Z5866,Z1742,Z1742⟩,⟨(R Z2486 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3496⟩,⟨⟨Z971,(R Z5162 u78 78),Z971,Z971⟩,⟨Z1959,(R (R Z6672 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2669,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2669,Z2669⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,(R Z5186 u78 78),Z1024,Z1024⟩,⟨Z1989,Z6755,Z1989,Z1989⟩,⟨(R Z2756 u56 56),(R (R Z7443 u64 64) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4304,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1280 u27 27) u29 29),Z5382,(R (R Z1280 u27 27) u29 29),(R (R Z1280 u27 27) u29 29)⟩,⟨Z2177,Z6936,Z2177,Z2177⟩,⟨(R Z2997 u90 90),Z7695,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u88 Z393 88),Z4726,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u93 Z1506 93),(R Z5701 u27 27),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2321 109),Z7139,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3204⟩,⟨⟨(R Z697 u16 16),Z4902,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z6232 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),(R Z7312 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1091 u87 87),Z5219,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2035,Z6789,Z2035,Z2035⟩,⟨Z2779,Z7472,Z2779,Z2779⟩⟩,⟨⟨Z289,(R Z4502 u27 27),Z289,Z289⟩,⟨(R u26 Z1319 26),(R Z5446 u27 27),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2223 43),(R (R Z6970 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3047,(R (R Z7758 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u26 Z479 26),Z4769,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u32 Z1535 32),Z5817,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u45 Z2337 45),(R Z7183 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z775,(R Z5080 u78 78),Z775,Z775⟩,⟨Z1867,(R Z6280 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z7349 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4170 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1125 88),Z5286,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2062,Z6852,Z2062,Z2062⟩,⟨(R u120 Z2872 120),(R (R Z7530 u64 64) u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z331,Z4640,Z331,Z331⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨(R u107 Z2241 107),Z7023,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3101 u128 128),(R (R Z7796 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4807,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u32 (R (R Z1646 u16 16) u24 24) 32),Z5842,(R u32 (R (R Z1646 u16 16) u24 24) 32),(R u32 (R (R Z1646 u16 16) u24 24) 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7248,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3452⟩,⟨⟨(R u26 Z894 26),(R (R Z5129 u27 27) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u45 Z1892 45),(R (R Z6446 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2651 u56 56),(R Z7377 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4230,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u23 Z1160 23),Z5310,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u120 Z2089 120),(R Z6917 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2958,Z7597,Z2958,Z2958⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4676,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u26 Z1428 26),(R Z5681 u27 27),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7068,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z614 76),Z4878,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1768,(R (R Z6026 u64 64) u128 128),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3517⟩,⟨⟨Z986,(R Z5166 u78 78),Z986,Z986⟩,⟨Z1966,(R (R Z6708 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u120 Z2673 120),Z7403,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31831 ok31831)
