import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 774711505958748292) (lf 8265042151815214858270) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15906414733) (lf 6494019607249497178132) (lf 15906414733) (lf 15906414733)) (lf 15906676909)) (node (node (lf 79791760605869320014209030) (lf 878296496611885096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 9372026969911710318676) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 828759099197292592) (lf 134704470204565) (lf 134704470204565)) (lf 16443547861)) (node (node (lf 44533509398543) (lf 6346436645261274316816) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450129) (lf 6272559592575707807752) (lf 1450129) (lf 1450129)) (node (lf 2056347) (lf 8707691956389057855526) (lf 2056347) (lf 2056347)) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 8265096191712208519192) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12349472928) (lf 6567779557548658819084) (lf 12349472928) (lf 12349472928)) (node (lf 15638241445) (lf 8707746009480191049784) (lf 15638241445) (lf 15638241445)) (lf 3195205))) (node (node (node (lf 1335443) (lf 1144021517400522768) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 9372026940224896368670) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 8560090972305744085012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194319)) (node (node (lf 1138699) (lf 1080973874818842696) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1062965520469164052) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023641) (lf 107764757299268) (lf 2023641) (lf 2023641)) (lf 135256306679992)) (node (node (lf 114908697043081) (lf 9298113855443775946768) (lf 114908697043081) (lf 114908697043081)) (node (lf 7852154901) (lf 6125057697579801018376) (lf 7852154901) (lf 7852154901)) (node (lf 1040479) (lf 882808892466692138) (lf 1040479) (lf 1040479)) (lf 3375377)) (node (node (lf 7969822190145161576596) (lf 1134993975837704220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 846773496364531724) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 1144021517937393688) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 8265042159511796252716) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716465226540187664) (lf 134150351650836) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 13577312605488510795824)) (node (node (lf 9887652997285959254020) (lf 1144037463741677664) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709976289488437388) (lf 14161362986) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288969) (lf 6567806592340562624548) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756268)) (node (node (lf 12013707411) (lf 1143997876691763224) (lf 12013707411) (lf 12013707411)) (node (lf 466969) (lf 8781451894593591590920) (lf 466969) (lf 466969)) (node (lf 1013431976714698912) (lf 7231952435987167510576) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408159)) (node (node (lf 1279072873654468620) (lf 954873077803057180) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259970569) (lf 1062952875548573708) (lf 57729259970569) (lf 57729259970569)) (lf 15638257833) (lf 3162467))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 9372080991117006307372) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 132505178546321) (lf 801732003874881574) (lf 132505178546321) (lf 132505178546321)) (lf 1990771)) (node (node (lf 87420906365063) (lf 774698303697944592) (lf 87420906365063) (lf 87420906365063)) (node (lf 1450033) (lf 1540191) (lf 1450033) (lf 1450033)) (node (lf 680011) (lf 97867541135396) (lf 680011) (lf 680011)) (lf 1139544861982818492)) (node (node (lf 954846693886673028) (lf 7600833261072361553944) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 137451571396762) (lf 8559955859918876213260) (lf 137451571396762) (lf 137451571396762)) (node (lf 1925315) (lf 101167015591986) (lf 1925315) (lf 1925315)) (lf 3195179)) (node (node (lf 15100813471) (lf 1144046255204073500) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443753096) (lf 738678309751390228) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 7822347315643144585246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062963874826322060) (lf 8707628896098669903892) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 69826572574827)) (node (node (lf 110511187370119) (lf 1134999476013858856) (lf 110511187370119) (lf 110511187370119)) (node (lf 24741897609229) (lf 9372081019704308629600) (lf 24741897609229) (lf 24741897609229)) (node (lf 9002984002601856041108) (lf 1044931881311469616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023667)) (node (node (lf 44533509398537) (lf 9297915697060171284496) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 8781316786604770230280) (lf 16174686381) (lf 16174686381)) (node (lf 6510321693) (lf 6789194546121779052586) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 10330573028832560971784) (lf 8855446045267516456984) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 90169349013516) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1540158) (lf 16443547845) (lf 16443547845)) (lf 3342663))) (node (node (node (lf 872488965) (lf 900827138058944536) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 7822194198753371848744) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 8707691946493453205524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 9597722763) (lf 1008919579315667022) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 14966816928) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728663) (lf 1098986071956291652) (lf 1728663) (lf 1728663)) (lf 134155989614776)) (node (node (lf 114909770817673) (lf 9371954874934276915216) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852040213) (lf 6494001586253917896712) (lf 7852040213) (lf 7852040213)) (node (lf 2089183) (lf 8707746001783609655338) (lf 2089183) (lf 2089183)) (lf 3391763)) (node (node (lf 1269787) (lf 1008898681950502940) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 96766418878476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781927) (lf 3408215))) (node (node (node (lf 11074183301) (lf 107213926793244) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 8265069181109560524844) (lf 128105521160359) (lf 128105521160359)) (node (lf 16174948559) (lf 801730904363253796) (lf 16174948559) (lf 16174948559)) (lf 132507192107217)) (node (node (lf 11611021453) (lf 5829855753602429288464) (lf 11611021453) (lf 11611021453)) (node (lf 11879637135) (lf 116011094638640) (lf 11879637135) (lf 11879637135)) (node (lf 14564368585) (lf 9002776810074652622884) (lf 14564368585) (lf 14564368585)) (lf 139105067245805)) (node (node (lf 1946329107) (lf 7600770210677578252312) (lf 1946329107) (lf 1946329107)) (node (lf 1515689) (lf 107761266884616) (lf 1515689) (lf 1515689)) (node (lf 843843) (lf 882808892869345328) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 10551960965571011592206) (lf 954876376337989660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527527676485861384) (lf 127552744914956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16175145161) (lf 3178857))) (node (node (node (lf 13356032135) (lf 927848736225869854) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034107016) (lf 9371954905720602493000) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1745107) (lf 1098969579281874982) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 10671480971) (lf 1008885487810871312) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 15839518828) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1007643) (lf 101166076067876) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 204823) (lf 9297933715856727310360) (lf 204823) (lf 204823)) (node (lf 2072765) (lf 738678309214519308) (lf 2072765) (lf 2072765)) (node (lf 8929278100447367282850) (lf 8560172053591711318066) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 15100813457) (lf 7822176178857304195102) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 801728704534691860) (lf 15772278987) (lf 15772278987)) (lf 68727060930605) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 734170311808974864) (lf 1597573) (lf 1597573)) (node (lf 1035920284480454790) (lf 8265096195010743402526) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 846773496901402644) (lf 1695823) (lf 1695823)) (lf 69826438291535)) (node (node (lf 110511187435657) (lf 1008900885470511148) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 1004392886252634124) (lf 59926672416805) (lf 59926672416805)) (node (lf 729111) (lf 828760198708920370) (lf 729111) (lf 729111)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 7822194185559232315408) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174686353) (lf 765699906710355976) (lf 16174686353) (lf 16174686353)) (node (lf 15101305045) (lf 9002803834970951778346) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 88520954912905) (lf 9372026936926361485336) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 6789167508031340363788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 15570796648) (lf 7449944167) (lf 7449944167)) (lf 3440975))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 9371720700947792756776) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523123217) (lf 1098981673104474132) (lf 44535523123217) (lf 44535523123217)) (lf 62129856913489)) (node (node (lf 11476787339) (lf 1080980471888609364) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 116011094540324) (lf 103915460010125) (lf 103915460010125)) (node (lf 2023623) (lf 15570567272) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 7674638256168252850316) (lf 711652306021744664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7986470969) (lf 8707628889501600137224) (lf 7986470969) (lf 7986470969)) (node (lf 12986944728738600517712) (lf 129753781469226) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 10671579283) (lf 900814488306286620) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 8707664920497642422284) (lf 15503843527) (lf 15503843527)) (lf 13282160193960349040712) (lf 3318163))) (node (node (node (lf 1006706695) (lf 116561319460892) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289445) (lf 8855392013067104190508) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858284177) (lf 882795697656070180) (lf 114912858284177) (lf 114912858284177)) (lf 132507057856721)) (node (node (lf 17043571204103) (lf 7600743184681767469072) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419495) (lf 1062972119552196658) (lf 16040419495) (lf 16040419495)) (node (lf 1843417) (lf 846773497975144484) (lf 1843417) (lf 1843417)) (lf 139104664527037)) (node (node (lf 5704458261) (lf 9297870665461944008728) (lf 5704458261) (lf 5704458261)) (node (lf 12685041819) (lf 720654015100207116) (lf 12685041819) (lf 12685041819)) (node (lf 1990885) (lf 12617908272) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 1008922871206674460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595131529) (lf 81373390077966) (lf 128106595131529) (lf 128106595131529)) (lf 7449976939) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 1008895937332641822) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 9298113889528636407886) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 828755800662409258) (lf 1744981) (lf 1744981)) (lf 7852679253)) (node (node (lf 13892837519) (lf 6346391609265000529936) (lf 13892837519) (lf 13892837519)) (node (lf 1369155862660448272) (lf 720652915320127496) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1810587) (lf 11006361636) (lf 1810587) (lf 1810587)) (lf 140204511707358)) (node (node (lf 10671562903) (lf 8265042148516679974936) (lf 10671562903) (lf 10671562903)) (node (lf 12685090993) (lf 828750301762093068) (lf 12685090993) (lf 12685090993)) (node (lf 7852630117) (lf 8781713126461723738162) (lf 7852630117) (lf 7852630117)) (lf 3309873)) (node (node (lf 352291) (lf 7379472335485979164702) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 1062937482922655764) (lf 13624713357) (lf 13624713357)) (lf 132507057873069) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8855446048566051340318) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 9002803822876323872788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735783)) (node (node (lf 7379454313395251101828) (lf 1135014320024813612) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532859376786243596) (lf 14966423564) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038938879508502) (lf 11946688562) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443580601)) (node (node (lf 88520417992841) (lf 9371720687753653223440) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825623061) (lf 1044923083607834632) (lf 3825623061) (lf 3825623061)) (node (lf 16980353237) (lf 8707664936990316838954) (lf 16980353237) (lf 16980353237)) (lf 3162383)) (node (node (lf 101715631349897) (lf 927828389891653660) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111478853765) (lf 9002776796880513089548) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 16376103028) (lf 7986798631) (lf 7986798631)) (lf 3244369))) (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 8855446054063609479208) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 8707908119275567382548) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695729)) (node (node (lf 24740957921293) (lf 1144030866671910996) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 14966620196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 6789149506826970382372) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 3422724115) (lf 954846689523630104) (lf 3422724115) (lf 3422724115)) (node (lf 11437512781245633052694) (lf 96766150443016) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 123709622460577) (lf 8560090987698906873904) (lf 123709622460577) (lf 123709622460577)) (lf 3473693)) (node (node (lf 1269899) (lf 1080958476085461020) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 9002839847275296391180) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960348811304) (lf 3473761))) (node (node (node (lf 9597689991) (lf 139651063988252) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 9298167914032467279916) (lf 101716705222793) (lf 101716705222793)) (node (lf 16175079633) (lf 1071946882005975076) (lf 16175079633) (lf 16175079633)) (lf 1085498367919587504)) (node (node (lf 9961593097067773902854) (lf 9297843639466133225488) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130853696258214) (lf 14966784056) (lf 130853696258214) (lf 130853696258214)) (node (lf 1777817) (lf 96768029491236) (lf 1777817) (lf 1777817)) (lf 1139548161054703804)) (node (node (lf 117108257235077) (lf 8264898033328603856920) (lf 117108257235077) (lf 117108257235077)) (node (lf 12013887643) (lf 6567707499954620760076) (lf 12013887643) (lf 12013887643)) (node (lf 1990887) (lf 129754184122416) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 999887088878010510) (lf 1080987063388209180) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7969930299079227113608) (lf 10738581518) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846266603) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 1135014319085289502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15772000427) (lf 8855446078252865290324) (lf 15772000427) (lf 15772000427)) (node (lf 102762974726246480931749908) (lf 1062942981286101034) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443662549)) (node (node (lf 26939175854093) (lf 8264852992934283558928) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686289) (lf 76974940848136) (lf 11879686289) (lf 11879686289)) (node (lf 1728715) (lf 129753378816036) (lf 1728715) (lf 1728715)) (lf 3227907)) (node (node (lf 711652314142883974) (lf 8265069170114444247064) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103366442483872) (lf 1098966279404814348) (lf 103366442483872) (lf 103366442483872)) (node (lf 6778560549) (lf 1062952878501363768) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 1466531) (lf 8855211861385427648542) (lf 1466531) (lf 1466531)) (node (lf 15906611409) (lf 6493992585651732906004) (lf 15906611409) (lf 15906611409)) (lf 132507057823917) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 1026915284316102818) (lf 8855337962174994251806) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15906611341) (lf 846770198366470164) (lf 15906611341) (lf 15906611341)) (lf 16980484269)) (node (node (lf 79791760605869320014209028) (lf 1008898686447255592) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 9372081013107238862932) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834406084) (lf 103365905481776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513980628)) (node (node (lf 26939175837705) (lf 7822176171160722800656) (lf 26939175837705) (lf 26939175837705)) (node (lf 1974449) (lf 6493920521460625080328) (lf 1974449) (lf 1974449)) (node (lf 9224371956932425629850) (lf 12617826342) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 8855392002071987912728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 103366442483872) (lf 6789140486433576091660) (lf 103366442483872) (lf 103366442483872)) (node (lf 16443613413) (lf 9003074058645175894072) (lf 16443613413) (lf 16443613413)) (lf 3227973))) (node (node (node (lf 1597587) (lf 107212584484888) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 9372080983420424912926) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 8707664924895688933396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718443)) (node (node (lf 1006739467) (lf 1135017070347386952) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 1062972117538930708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1777815) (lf 1540256) (lf 1777815) (lf 1777815)) (lf 135256306548920)) (node (node (lf 97317584773261) (lf 9371900831738748370960) (lf 97317584773261) (lf 97317584773261)) (node (lf 3825508373) (lf 6493992579054663139336) (lf 3825508373) (lf 3825508373)) (node (lf 778271) (lf 1062952877561839658) (lf 778271) (lf 778271)) (lf 3408145)) (node (node (lf 7969822186296669536392) (lf 1144001175226662940) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5302198343) (lf 7231916387398939181068) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 107212987154460) (lf 10000375941) (lf 10000375941)) (node (lf 97318121824393) (lf 9298059827641410191404) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396716473473078722576) (lf 747687708834709540) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 13577312605488242360368)) (node (node (lf 9887652997286160605188) (lf 1144046259834699888) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879669927) (lf 14966669354) (lf 11879669927) (lf 11879669927)) (node (lf 6510288921) (lf 6789167521225479897124) (lf 6510288921) (lf 6510288921)) (lf 1711436586065756252)) (node (node (lf 12013723795) (lf 6198817661073102192664) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 8707691939896383438856) (lf 3825541145) (lf 3825541145)) (node (lf 843877) (lf 8707691961886615994416) (lf 843877) (lf 843877)) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 1080973869248479260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 1098981672567603212) (lf 57729796874249) (lf 57729796874249)) (lf 16175145189) (lf 3195235))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 8855392028460266979400) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8855446076609906933904) (lf 828753601639153702) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16577896691)) (node (node (lf 9731956871) (lf 900799095143366672) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 1827004) (lf 26941055115281) (lf 26941055115281)) (node (lf 679963) (lf 846777896021721124) (lf 679963) (lf 679963)) (lf 2089087)) (node (node (lf 116558232961156) (lf 7822194189957278826520) (lf 116558232961156) (lf 116558232961156)) (node (lf 137451571331226) (lf 8707529812508821061644) (lf 137451571331226) (lf 137451571331226)) (node (lf 1925283) (lf 1098981675117740082) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 10805780625) (lf 1144052852273938460) (lf 10805780625) (lf 10805780625)) (node (lf 1695947) (lf 747685509006147604) (lf 1695947) (lf 1695947)) (lf 15772246187) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8265069173412979130398) (lf 1368103) (lf 1368103)) (node (lf 1062970472298791052) (lf 93468420816916) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 69826572574823)) (node (node (lf 84122371432581) (lf 1144006675268616232) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964965) (lf 9372081028500401651824) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 1062946279820984368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2089207)) (node (node (lf 10035389073414974177288) (lf 9371702673355143708688) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879653521) (lf 81372987424776) (lf 11879653521) (lf 11879653521)) (node (lf 8389369941) (lf 846773498377797674) (lf 8389369941) (lf 8389369941)) (lf 3293449)) (node (node (lf 84122774184073) (lf 9298167903037351002136) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 91268860657676) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1062957276816310340) (lf 16443547813) (lf 16443547813)) (lf 3375433))) (node (node (node (lf 1409359877) (lf 927848735823216664) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 8264916056523206393896) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 101165002326036) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 10403029131) (lf 1135020368882270286) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 1826976) (lf 130304007577765) (lf 130304007577765)) (node (lf 1827015) (lf 13154648132) (lf 1827015) (lf 1827015)) (lf 2056315)) (node (node (lf 114910844559497) (lf 9298239956233342550032) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228325427) (lf 8560036922513145774088) (lf 4228325427) (lf 4228325427)) (node (lf 1826975) (lf 107763548586026) (lf 1826975) (lf 1826975)) (lf 3375385)) (node (node (lf 2080612379) (lf 1080956277062172700) (lf 2080612379) (lf 2080612379)) (node (lf 13893181639) (lf 6789203536828359393292) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 3424599))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 9298086849239174463532) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448465) (lf 828752502127525924) (lf 14027448465) (lf 14027448465)) (lf 132507192107185)) (node (node (lf 774698310208405636) (lf 6198790635077291409424) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468647) (lf 122608164405296) (lf 16040468647) (lf 16040468647)) (node (lf 1777877) (lf 93469494558756) (lf 1777877) (lf 1777877)) (lf 139105067245757)) (node (node (lf 5704425491) (lf 7822131139562495524888) (lf 5704425491) (lf 5704425491)) (node (lf 1515673) (lf 114358336749576) (lf 1515673) (lf 1515673)) (node (lf 106994141370981130044981282) (lf 936852088397889584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 10551960982613777399830) (lf 1080977167783411740) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128106595147913) (lf 129751768203276) (lf 128106595147913) (lf 128106595147913)) (lf 16175145129) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 954852741804097566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 9372026963314640552008) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 11141382182) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 13892706443) (lf 1080943082922541072) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660481064) (lf 16376291444) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1827037) (lf 1062952877159186468) (lf 1827037) (lf 1827037)) (lf 115457101795695841518534718)) (node (node (lf 253975) (lf 9371720692151699734552) (lf 253975) (lf 253975)) (node (lf 16980091053) (lf 747685508469276684) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 8707746006181656166450) (lf 7315726437) (lf 7315726437)) (lf 3178801)) (node (node (lf 1008894837821472912) (lf 8264898036627138740254) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893197963) (lf 828750302298963988) (lf 13893197963) (lf 13893197963)) (lf 13429734148749317144620) (lf 3506545)))) (node (node (node (node (lf 1138823) (lf 878285499884830736) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 8855392005370522796062) (lf 1384489) (lf 1384489)) (node (lf 61028331806735) (lf 7231916391796985692180) (lf 61028331806735) (lf 61028331806735)) (lf 13503521126143666995278)) (node (node (lf 110512261243017) (lf 1008900880973979692) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 1004396184787566604) (lf 59926672416781) (lf 59926672416781)) (node (lf 974919) (lf 882803394237464626) (lf 974919) (lf 974919)) (lf 16577896681)) (node (node (lf 88520417992845) (lf 8264916043329066860560) (lf 88520417992845) (lf 88520417992845)) (node (lf 1466419) (lf 792721504474628104) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 96768432144426) (lf 1843421) (lf 1843421)) (lf 3244301)) (node (node (lf 101715631349909) (lf 9372080980121890029592) (lf 101715631349909) (lf 101715631349909)) (node (lf 11953940565910645915652) (lf 846770197829599244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1099008064067895404) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061833) (lf 7822320299542938452008) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192783) (lf 12617678868) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913457)) (node (node (lf 11476885643) (lf 1144030862041055267) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 122608164306980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1630359) (lf 15839002732) (lf 1630359) (lf 1630359)) (lf 2072827)) (node (node (lf 7674638256168252850312) (lf 774702701744455704) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228276263) (lf 6567833598545164107784) (lf 4228276263) (lf 4228276263)) (node (lf 1585320401457348696) (lf 134151828045866) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375389)) (node (node (lf 10671579275) (lf 927836086473162780) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 9002812825677532119052) (lf 13893165191) (lf 13893165191)) (lf 13282160193960349040680) (lf 3375457))) (node (node (node (lf 2617319431) (lf 123158389325852) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 9298113870836938735660) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101206729) (lf 936838893184614436) (lf 15101206729) (lf 15101206729)) (lf 132507057856689)) (node (node (lf 43432789811215) (lf 7822104113566684741648) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 14161428530) (lf 16040419471) (lf 16040419471)) (node (lf 15101272217) (lf 8560081973902582349860) (lf 15101272217) (lf 15101272217)) (lf 139104664395965)) (node (node (lf 1946329093) (lf 9371657641756916432920) (lf 1946329093) (lf 1946329093)) (node (lf 16845873331) (lf 720657313635139596) (lf 16845873331) (lf 16845873331)) (node (lf 1876163) (lf 8707746005082144538672) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 88521357615247) (lf 1080980466318344220) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107132035209) (lf 738678309348737038) (lf 128107132035209) (lf 128107132035209)) (lf 7315742763) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 1008913529518686238) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736873683535806474) (lf 9371900865823608832078) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327135043605) (lf 103365502828586) (lf 64327135043605) (lf 64327135043605)) (lf 8389566565)) (node (node (lf 7600770206283894702214) (lf 7379409277394614468624) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124826914660876304) (lf 6567671468958578475016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827019) (lf 107763145932836) (lf 1827019) (lf 1827019)) (lf 140204243271902)) (node (node (lf 10268893319) (lf 8855337958876459368472) (lf 10268893319) (lf 10268893319)) (node (lf 12685090977) (lf 882793497290637324) (lf 12685090977) (lf 12685090977)) (node (lf 7315693637) (lf 9003074055346641010738) (lf 7315693637) (lf 7315693637)) (lf 3326257)) (node (node (lf 1351843) (lf 7600833264370896437278) (lf 1351843) (lf 1351843)) (node (lf 15906463885) (lf 1071944682177413140) (lf 15906463885) (lf 15906463885)) (lf 16980484331) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 1008913528579162128) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 9298167906335885885470) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 96766955749396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063)) (node (node (lf 7379454317793297612932) (lf 1144008874291871788) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390292645) (lf 122606285127700) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777875) (lf 1044936279357980728) (lf 1777875) (lf 1777875)) (lf 16443449529)) (node (node (lf 114908697059465) (lf 7822320286348798918672) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852204083) (lf 1062937482117349384) (lf 7852204083) (lf 7852204083)) (node (lf 2072797) (lf 97867943788586) (lf 2072797) (lf 2072797)) (lf 3211535)) (node (node (lf 119307817394313) (lf 954849988058529820) (lf 119307817394313) (lf 119307817394313)) (node (lf 15369674949) (lf 93467883945996) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 129755526299716) (lf 6912794663) (lf 6912794663)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1134990677303123992) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 9298167911833444024360) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750363153) (lf 9003074038853966594068) (lf 53331750363153) (lf 53331750363153)) (lf 62129722499121)) (node (node (lf 80999653353768227677749252) (lf 1080987068958376032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 1004399485335765034) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288981) (lf 8560036937906308562980) (lf 6510288981) (lf 6510288981)) (lf 2056435)) (node (node (lf 82814444134824463330082835) (lf 1008889885857382424) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544167936022) (lf 7231925392399170682888) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1013431976714764496) (lf 8707664940288851722288) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490077)) (node (node (lf 1279038238836817932) (lf 1135001672419213340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 101164465455116) (lf 40136939708425) (lf 40136939708425)) (lf 13282160193960214593576) (lf 3490145))) (node (node (node (lf 10134560903) (lf 756694358199435294) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 9371954890327439704108) (lf 128105521225897) (lf 128105521225897)) (node (lf 15101206673) (lf 11007164452) (lf 15101206673) (lf 15101206673)) (lf 1085498367919390896)) (node (node (lf 87420906365067) (lf 9371630615761105649680) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853696258190) (lf 129756533588076) (lf 130853696258190) (lf 130853696258190)) (node (lf 761931) (lf 6789203550022498926628) (lf 761931) (lf 761931)) (lf 1139548161054572732)) (node (node (lf 83572884127876) (lf 8855193843688383250456) (lf 83572884127876) (lf 83572884127876)) (node (lf 16845791403) (lf 6789068428839538032652) (lf 16845791403) (lf 16845791403)) (node (lf 1892547) (lf 134152230699056) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 999886538786652302) (lf 1135030259721961500) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8560226109437932765320) (lf 8560090969007209201678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726091) (lf 3342701))) (node (node (node (lf 79791760533807327459983364) (lf 1144003926154002462) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 9298167936022699835476) (lf 11611234443) (lf 11611234443)) (node (lf 134704738771141) (lf 1098971778305130538) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576213)) (node (node (lf 44531361898509) (lf 8855148803294062952464) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686381) (lf 720654014831771656) (lf 16174686381) (lf 16174686381)) (node (lf 1728667) (lf 134151425392676) (lf 1728667) (lf 1728667)) (lf 3252619)) (node (node (lf 1253401) (lf 8855364980474223640600) (lf 1253401) (lf 1253401)) (node (lf 12617973936) (lf 10738565132) (lf 12617973936) (lf 12617973936)) (node (lf 15906709733) (lf 1098981675520393272) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 3020234789) (lf 9297933719155262193694) (lf 3020234789) (lf 3020234789)) (node (lf 14832771213) (lf 846766899831537684) (lf 14832771213) (lf 14832771213)) (lf 16980517101) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 9298059819944828796958) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062970472298791108) (lf 7231889370199221420052) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 9298240007368016167084)) (node (node (lf 84122371432583) (lf 1008913530189774888) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 9298240000213807661152) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117540287063797563540) (lf 882802294725836848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 44531361882121) (lf 8264898028930557345808) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686353) (lf 846758102933078024) (lf 16174686353) (lf 16174686353)) (node (lf 6510321749) (lf 129753513033766) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 10330573028832560988180) (lf 9298113859841822457880) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 565315) (lf 846766899294666764) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 129754720993336) (lf 15906676933) (lf 15906676933)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 878288798956634136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 97866467393556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 116009483894820) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728711) (lf 1310782) (lf 1728711) (lf 1728711)) (lf 1108019664322756792)) (node (node (lf 114909770817677) (lf 8855446040869469945872) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852204069) (lf 8560027915313891016712) (lf 7852204069) (lf 7852204069)) (node (lf 1843423) (lf 1098981674580869162) (lf 1843423) (lf 1843423)) (lf 3440913)) (node (node (lf 7969822190145161576584) (lf 774711497837576220) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4899528711) (lf 8707655913298387664908) (lf 4899528711) (lf 4899528711)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 92369915805724) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289447) (lf 9371846803936382615596) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448521) (lf 765702107344224292) (lf 14027448521) (lf 14027448521)) (lf 13577312604388730732592)) (node (node (lf 9731940491) (lf 1144052856904466556) (lf 9731940491) (lf 9731940491)) (node (lf 11879669903) (lf 1004400585250062384) (lf 11879669903) (lf 11879669903)) (node (lf 5973286937) (lf 846770199440212004) (lf 5973286937) (lf 5973286937)) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 6346391613663047041048) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 101164197019656) (lf 3825541145) (lf 3825541145)) (node (lf 876645) (lf 9002839867066505691184) (lf 876645) (lf 876645)) (lf 3473695)) (node (node (lf 1279072873654419468) (lf 1135017065582231580) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 99135754527527676485877828) (lf 12617613324) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789388457) (lf 3309923))) (node (node (node (lf 13355835527) (lf 878296495940796446) (lf 13355835527) (lf 13355835527)) (node (lf 8560081976655523119240) (lf 9298113886230101524552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 696403) (lf 1044926383753330726) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 10671497359) (lf 927820693310242832) (lf 10671497359) (lf 10671497359)) (node (lf 62125695672337) (lf 13959323728) (lf 62125695672337) (lf 62125695672337)) (node (lf 1007691) (lf 828752495550857252) (lf 1007691) (lf 1007691)) (lf 14093884496544902529118)) (node (node (lf 116558434312324) (lf 8264916047727113371672) (lf 116558434312324) (lf 116558434312324)) (node (lf 137450900242586) (lf 9002677717688710758412) (lf 137450900242586) (lf 137450900242586)) (node (lf 1990851) (lf 12617924658) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 123705863905425) (lf 6346436652957855711262) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925323) (lf 765699907515662356) (lf 1925323) (lf 1925323)) (lf 9224444023324234301610) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 9298086841542593069086) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062970471896088716) (lf 6567833605142233874452) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 69826572574799)) (node (node (lf 92919001325701) (lf 900814488306286627) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964941) (lf 1004384089891045384) (lf 59926403964941) (lf 59926403964941)) (node (lf 729159) (lf 1098975076840013872) (lf 729159) (lf 729159)) (lf 2023655)) (node (node (lf 10035389090457605750796) (lf 7379472327789397770256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16174686377) (lf 738678308946083848) (lf 16174686377) (lf 16174686377)) (node (lf 6241820701) (lf 7231916403891613597738) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 88520954929289) (lf 9371954879332323426328) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 6494019602851450667020) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 13154877508) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 2483101701) (lf 954846689523949592) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 8855211866882985787432) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 103364025630740) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946257)) (node (node (lf 11476770955) (lf 1144027568137027662) (lf 11476770955) (lf 11476770955)) (node (lf 130304812916909) (lf 1004396186398179364) (lf 130304812916909) (lf 130304812916909)) (node (lf 2023647) (lf 1062977066146562152) (lf 2023647) (lf 2023647)) (lf 8523849851)) (node (node (lf 6493974569610265067656) (lf 9372026932528314974224) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825623079) (lf 6567806576947399835656) (lf 3825623079) (lf 3825623079)) (node (lf 1843297) (lf 8707908131370195288106) (lf 1843297) (lf 1843297)) (lf 3408153)) (node (node (lf 1946378259) (lf 1134999473395925020) (lf 1946378259) (lf 1946378259)) (node (lf 15503794375) (lf 7231925394598193938444) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 3490135))) (node (node (node (lf 13221798021) (lf 113262784528412) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 9371873825534146887724) (lf 101716705222821) (lf 101716705222821)) (node (lf 123709085573321) (lf 103365100175396) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449)) (node (node (lf 1171471) (lf 6346364587667236257808) (lf 1171471) (lf 1171471)) (node (lf 16040468623) (lf 14966718512) (lf 16040468623) (lf 16040468623)) (node (lf 14564368537) (lf 6567833613938326896676) (lf 14564368537) (lf 14564368537)) (lf 139105067180221)) (node (node (lf 1946361877) (lf 8264852997332330070040) (lf 1946361877) (lf 1946361877)) (node (lf 12416524441) (lf 129751499767816) (lf 12416524441) (lf 12416524441)) (node (lf 1892581) (lf 1062952877964492848) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 10551960982613777399822) (lf 1135020364117164060) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035269) (lf 134149814779916) (lf 128107132035269) (lf 128107132035269)) (lf 15638012073) (lf 3228009))) (node (node (node (lf 1122313) (lf 954849988058832926) (lf 1122313) (lf 1122313)) (node (lf 1342096881098178570) (lf 9372081006510169096264) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1990867) (lf 792727003643379754) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 10671480967) (lf 1134986279256293392) (lf 10671480967) (lf 10671480967)) (node (lf 11216124826914660876304) (lf 16376389748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1810635) (lf 1098981674178215972) (lf 1810635) (lf 1810635)) (lf 1148555360443678942)) (node (node (lf 188423) (lf 7600959361861928157208) (lf 188423) (lf 188423)) (node (lf 16980091053) (lf 765699906978791436) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 8560226096787239862322) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 303139) (lf 8855193846986918133790) (lf 303139) (lf 303139)) (node (lf 15906513099) (lf 882793497827508244) (lf 15906513099) (lf 15906513099)) (lf 13429788191944845590572) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 107212047613968) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 9298113863140357341214) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 8560081965106489327636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787)) (node (node (lf 6198790635083801870468) (lf 1008913530458210348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 1004399483322499084) (lf 59926403915789) (lf 59926403915789)) (node (lf 581655) (lf 1044932980823097394) (lf 581655) (lf 581655)) (lf 16577896633)) (node (node (lf 97316511015053) (lf 8855211853688846254096) (lf 97316511015053) (lf 97316511015053)) (node (lf 133052920774802) (lf 801728703729385480) (lf 133052920774802) (lf 133052920774802)) (node (lf 16980386013) (lf 7231925411090868355114) (lf 16980386013) (lf 16980386013)) (lf 3293453)) (node (node (lf 101715094446217) (lf 774706000279355420) (lf 101715094446217) (lf 101715094446217)) (node (lf 14295834821) (lf 7231889365801174908940) (lf 14295834821) (lf 14295834821)) (node (lf 7449927751) (lf 15839232108) (lf 7449927751) (lf 7449927751)) (lf 3539279))) (node (node (node (lf 4630618117) (lf 1080971123154092056) (lf 4630618117) (lf 4630618117)) (node (lf 57728186064937) (lf 8855364989270316662824) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412305) (lf 1062930883168157716) (lf 53331750412305) (lf 53331750412305)) (lf 62129856716849)) (node (node (lf 1155085) (lf 1144030864524427348) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1062972118612672548) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023575) (lf 16375873652) (lf 2023575) (lf 2023575)) (lf 17114816755)) (node (node (lf 7674638256168252833928) (lf 900803493189877784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228177943) (lf 846773496096096264) (lf 4228177943) (lf 4228177943)) (node (lf 1585320401457348688) (lf 6789203556619568693296) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 1302683) (lf 954857684640038940) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 97865930522636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108807456308923179341512744) (lf 3408225))) (node (node (node (lf 2617368583) (lf 131954482479132) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 9371900847131911159852) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174948553) (lf 1044925284241702948) (lf 16174948553) (lf 16174948553)) (lf 132507057660081)) (node (node (lf 9961376916589078724614) (lf 8264825971336519286800) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 14966734898) (lf 16040386703) (lf 16040386703)) (node (lf 1777865) (lf 8707655926492527198244) (lf 1777865) (lf 1777865)) (lf 139104127525053)) (node (node (lf 5704491029) (lf 6346436649659320827928) (lf 5704491029) (lf 5704491029)) (node (lf 12684976283) (lf 6272559594774731063308) (lf 12684976283) (lf 12684976283)) (node (lf 1876131) (lf 107763951239216) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 999887088878043286) (lf 1135023662652096540) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 128107668906121) (lf 765699907113009166) (lf 128107668906121) (lf 128107668906121)) (lf 7449960491) (lf 3195245))) (node (node (node (lf 40134926016521) (lf 1080971123556745246) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342130965958639626) (lf 9371954909019137376334) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 102762089264516544363790356) (lf 882798996190953514) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566549)) (node (node (lf 1187857) (lf 7600770206279531741200) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 6789032397843495747592) (lf 11879686313) (lf 11879686313)) (node (lf 2056415) (lf 127554355527716) (lf 2056415) (lf 2056415)) (lf 3162371)) (node (node (lf 10671546515) (lf 9371846792941266337816) (lf 10671546515) (lf 10671546515)) (node (lf 12685025441) (lf 1044923083876270092) (lf 12685025441) (lf 12685025441)) (node (lf 7315693605) (lf 129754318340146) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 1368227) (lf 7822194193255813709854) (lf 1368227) (lf 1368227)) (node (lf 15906513093) (lf 10738630676) (lf 15906513093) (lf 15906513093)) (lf 15906726061) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 1080971122617221136) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 9371954882630858309662) (lf 26940786663433) (lf 26940786663433)) (node (lf 100949364644899552838074382) (lf 846774596413046804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194343)) (node (node (lf 7379454317793767399558) (lf 1144021519279570988) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 1004410478975811604) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827033) (lf 1062950677867495480) (lf 1827033) (lf 1827033)) (lf 15638143161)) (node (node (lf 88520417976457) (lf 9298059812248247402512) (lf 88520417976457) (lf 88520417976457)) (node (lf 3422855189) (lf 1098966279136378888) (lf 3422855189) (lf 3422855189)) (node (lf 794719) (lf 8707691958588081111082) (lf 794719) (lf 794719)) (lf 3293455)) (node (node (lf 119309428007049) (lf 1008893184392282140) (lf 119309428007049) (lf 119309428007049)) (node (lf 14295801989) (lf 6567833600744187363340) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 129756331606096) (lf 16040927463) (lf 16040927463)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 1135014318682636312) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 9371954888128416448552) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843385361) (lf 129752305074196) (lf 62127843385361) (lf 62127843385361)) (lf 62129454063665)) (node (node (lf 9887580933094851559428) (lf 1135030264486920288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486540) (lf 122608164356138) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385289) (lf 91270471270436) (lf 5973385289) (lf 5973385289)) (lf 2056427)) (node (node (lf 10134659219) (lf 1080947480969052184) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8560090965708674318344) (lf 1515577) (lf 1515577)) (node (lf 8302034753247350751392) (lf 9002812845468741419056) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 1144008871808172060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 882808890453426188) (lf 57729796874309) (lf 57729796874309)) (lf 16175145191) (lf 3514795))) (node (node (node (lf 11208302727) (lf 878294296917508126) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 9298239971626505338924) (lf 128104984289417) (lf 128104984289417)) (node (lf 16174948497) (lf 765703206855852070) (lf 16174948497) (lf 16174948497)) (lf 1085498367650955440)) (node (node (lf 9731956875) (lf 711647907975233552) (lf 9731956875) (lf 9731956875)) (node (lf 130853696225422) (lf 1540179) (lf 130853696225422) (lf 130853696225422)) (node (lf 1007709) (lf 846774597486788644) (lf 1007709) (lf 1007709)) (lf 1139548160517701820)) (node (node (lf 954846693886673028) (lf 9371702677753190219800) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103366039781530) (lf 846758103201513484) (lf 103366039781530) (lf 103366039781530)) (node (lf 1892515) (lf 846777896961245234) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 10805829785) (lf 1144037459110920220) (lf 10805829785) (lf 10805829785)) (node (lf 8560262138234951729288) (lf 8707664921597154050062) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059) (lf 3162479))) (node (node (node (lf 79791760605864921497911300) (lf 1144021518340046878) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400971) (lf 9371954912317672259668) (lf 1400971) (lf 1400971)) (node (lf 134704738771093) (lf 11409817642) (lf 134704738771093) (lf 134704738771093)) (lf 16980549861)) (node (node (lf 26939175854089) (lf 9297870661063897497616) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450153) (lf 8781289765007005958152) (lf 1450153) (lf 1450153)) (node (lf 2056395) (lf 8707628905994274553894) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 31337759285257) (lf 9298086838244058185752) (lf 31337759285257) (lf 31337759285257)) (node (lf 12617973920) (lf 6272631652368769122316) (lf 12617973920) (lf 12617973920)) (node (lf 16443580645) (lf 12617973816) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 6778363941) (lf 9371720695450234617886) (lf 6778363941) (lf 6778363941)) (node (lf 15906513037) (lf 8707601874500905631764) (lf 15906513037) (lf 15906513037)) (lf 16175177901) (lf 3473789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 9371846796239801221150) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 990906280788394124) (lf 8560054943508725055508) (lf 990906280788394124) (lf 990906280788394124)) (lf 1957999)) (node (node (lf 92919001325703) (lf 1080971124227833896) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416811) (lf 9372026976508780085344) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406036) (lf 936845490254381104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040503)) (node (node (lf 44533509398541) (lf 8855193839290336739344) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686313) (lf 8707529810309797806088) (lf 11879686313) (lf 11879686313)) (node (lf 8389402717) (lf 6567833617236861780010) (lf 8389402717) (lf 8389402717)) (lf 3211529)) (node (node (lf 10330573028832560988168) (lf 9371900836136794882072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 8707601870102859120652) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 134152767569976) (lf 15906676901) (lf 15906676901)) (lf 3342661))) (node (node (node (lf 1089541) (lf 774708756306296856) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 7600833269868454576168) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125265038) (lf 846777894947979284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762366017742)) (node (node (lf 2885804043) (lf 954876383787122766) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511141) (lf 122606553661476) (lf 103915728511141) (lf 103915728511141)) (node (lf 2023635) (lf 1062957274937262148) (lf 2023635) (lf 2023635)) (lf 135255501242552)) (node (node (lf 114910844559501) (lf 9298167898639304491024) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852204053) (lf 90169080578056) (lf 7852204053) (lf 7852204053)) (node (lf 1827023) (lf 12617859114) (lf 1827023) (lf 1827023)) (lf 3522833)) (node (node (lf 7969822190145161560200) (lf 954855485616750620) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 5302181895) (lf 9002803818478277361676) (lf 5302181895) (lf 5302181895)) (lf 16040911015) (lf 3359063))) (node (node (node (lf 13221601413) (lf 94568939094044) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 7822347323339725979692) (lf 101716168335497) (lf 101716168335497)) (node (lf 15101206735) (lf 792723705108496420) (lf 15101206735) (lf 15101206735)) (lf 132507192107241)) (node (node (lf 9731940485) (lf 684626310076760080) (lf 9731940485) (lf 9731940485)) (node (lf 16040468651) (lf 1004403883784994864) (lf 16040468651) (lf 16040468651)) (node (lf 15101272277) (lf 8707628904894762926116) (lf 15101272277) (lf 15101272277)) (lf 1711436585663037532)) (node (node (lf 1220629) (lf 7379409281792660979736) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 12617580552) (lf 12416524441) (lf 12416524441)) (node (lf 876647) (lf 101166881374256) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 1302559) (lf 1144024264971190300) (lf 1302559) (lf 1302559)) (node (lf 99135754527527676485877768) (lf 107761535320076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638241449) (lf 3342691))) (node (node (node (lf 11208417415) (lf 900827138461597726) (lf 11208417415) (lf 11208417415)) (node (lf 8560118009301034123400) (lf 9371900862525073948744) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 679955) (lf 1062940782262845478) (lf 679955) (lf 679955)) (lf 16443662515)) (node (node (lf 13892722831) (lf 954842291477118992) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 14966980688) (lf 62125695639569) (lf 62125695639569)) (node (lf 614427) (lf 8707691955289546227748) (lf 614427) (lf 614427)) (lf 14093884496544902398014)) (node (node (lf 2080579607) (lf 8855211858086892765208) (lf 2080579607) (lf 2080579607)) (node (lf 1548461) (lf 81373255860236) (lf 1548461) (lf 1548461)) (node (lf 1597603) (lf 7674728338052042227762) (lf 1597603) (lf 1597603)) (lf 3326251)) (node (node (lf 15100813465) (lf 7379454321087469649950) (lf 15100813465) (lf 15100813465)) (node (lf 1663115) (lf 792721505279934484) (lf 1663115) (lf 1663115)) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 9371873817837565493278) (lf 15503532199) (lf 15503532199)) (node (lf 1062970472298741900) (lf 6789194534027151147028) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 69826438324303)) (node (node (lf 92919001391241) (lf 1008900880973791267) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055082509) (lf 1004400582565707784) (lf 26941055082509) (lf 26941055082509)) (node (lf 974937) (lf 11812470832) (lf 974937) (lf 974937)) (lf 17114783987)) (node (node (lf 10035389090457605734408) (lf 7600833256674315042832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030800529) (lf 747685508200841224) (lf 132503030800529) (lf 132503030800529)) (node (lf 8389369885) (lf 8707655929791062081578) (lf 8389369885) (lf 8389369885)) (lf 3178765)) (node (node (lf 101715094462601) (lf 9298239960631389061144) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940559313576148996) (lf 6567806579146423091212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9003074085041038983332) (lf 13960183888) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 954870333587488792) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 9297933724652820332584) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 1062952876085444628) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946225)) (node (node (lf 13624254603) (lf 1008922877850550356) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 1004399484933111844) (lf 130304007577741) (lf 130304007577741)) (node (lf 1826967) (lf 1099005863165591656) (lf 1826967) (lf 1826967)) (lf 16980599027)) (node (node (lf 7674638247921714299016) (lf 9372080975723843518480) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228325415) (lf 6789167505832317108232) (lf 4228325415) (lf 4228325415)) (node (lf 12986944728738600517712) (lf 9003074050948594499626) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424537)) (node (node (lf 1946378251) (lf 1144006672784883740) (lf 1946378251) (lf 1946378251)) (node (lf 13490512007) (lf 8560090967907697573900) (lf 13490512007) (lf 13490512007)) (lf 62129453998121) (lf 3539287))) (node (node (node (lf 7231862348606289805445) (lf 116559171977244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 8265096202707324796972) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595529) (lf 90170691403812) (lf 132505178595529) (lf 132505178595529)) (lf 132507192074417)) (node (node (lf 17043571204107) (lf 7379382255796850196496) (lf 17043571204107) (lf 17043571204107)) (node (lf 11476983951) (lf 1062965522482430002) (lf 11476983951) (lf 11476983951)) (node (lf 15101272265) (lf 6789194542823244169252) (lf 15101272265) (lf 15101272265)) (lf 139104664527069)) (node (node (lf 46731190542357) (lf 8855148807692109463576) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685041835) (lf 134149546344456) (lf 12685041835) (lf 12685041835)) (node (lf 1925349) (lf 1098981674983522352) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 10551960982613777367054) (lf 1144027563506122780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455598217) (lf 8781316789903305113614) (lf 114912455598217) (lf 114912455598217)) (lf 8855486620552901755048) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 954870333990141982) (lf 13745036271623) (lf 13745036271623)) (node (lf 1342130966025822242) (lf 8855392031758801862734) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1728659) (lf 801734202898137130) (lf 1728659) (lf 1728659)) (lf 8389566579)) (node (node (lf 13892706439) (lf 1143993478645252112) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660481040) (lf 5460866824533992112136) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 2056413) (lf 12617809956) (lf 2056413) (lf 2056413)) (lf 140204511772894)) (node (node (lf 10268893331) (lf 7822320290746845429784) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 792721504743063564) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 8707908135768241799218) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 319523) (lf 9297915704756752678942) (lf 319523) (lf 319523)) (node (lf 14027415693) (lf 1044923084413141012) (lf 14027415693) (lf 14027415693)) (lf 16175177963) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 734173610343907344) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 9371900839435329765406) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 8707655917696434176020) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194347)) (node (node (lf 7379382255801213173892) (lf 1135001675037114412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532859376786292748) (lf 1062972117002059788) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 974871) (lf 1062947379332612146) (lf 974871) (lf 974871)) (lf 16577798329)) (node (node (lf 114908697059469) (lf 9297933711458680799248) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825623077) (lf 936836692550746120) (lf 3825623077) (lf 3825623077)) (node (lf 1810645) (lf 8560090984400371990570) (lf 1810645) (lf 1810645)) (lf 3326221)) (node (node (lf 119307280490633) (lf 900806791724777500) (lf 119307280490633) (lf 119307280490633)) (node (lf 13490495621) (lf 8707628891700623392780) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 15973449838) (lf 7449927719) (lf 7449927719)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 1134990677302861848) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 9371900844932887904296) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434513) (lf 8707745989688981749780) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761)) (node (node (lf 15944059559941) (lf 1144030862041055299) (lf 15944059559941) (lf 15944059559941)) (node (lf 6936768500368374268044) (lf 14161313828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002143725928598) (lf 6494001601647080685604) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816747)) (node (node (lf 1204243) (lf 927825091356753944) (lf 1204243) (lf 1204243)) (node (lf 11437512784544570687510) (lf 8560081958509419560968) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1585320401457315920) (lf 7231925414389403238448) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440925)) (node (node (lf 1269907) (lf 1008900880973791260) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 8707691942095406694412) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3440993))) (node (node (node (lf 4765048839) (lf 138551552344092) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 8855446056262632734764) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027399313) (lf 1062939682751217700) (lf 14027399313) (lf 14027399313)) (lf 132506789224625)) (node (node (lf 9961593089371192508422) (lf 8855121781696298680336) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 96768433111182) (lf 1062972119954849848) (lf 96768433111182) (lf 96768433111182)) (node (lf 14564270233) (lf 9002803831672416895012) (lf 14564270233) (lf 14564270233)) (lf 1139548161054703836)) (node (node (lf 117108257235091) (lf 7822176175558769311768) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845873323) (lf 6493920523659648335884) (lf 16845873323) (lf 16845873323)) (node (lf 1925351) (lf 9003074054247129382960) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 999887088878043278) (lf 1144030862041055260) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8560262142083443769540) (lf 792721504877281294) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960235) (lf 3244397))) (node (node (node (lf 40134926082057) (lf 1134996726899245086) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417387) (lf 9372026966613175435342) (lf 1417387) (lf 1417387)) (node (lf 102762974726248130400632852) (lf 1044928582776586282) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549875)) (node (node (lf 9346855575561) (lf 7822131135164449013776) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450157) (lf 846753704886501384) (lf 1450157) (lf 1450157)) (node (lf 1826971) (lf 9003074047650059616292) (lf 1826971) (lf 1826971)) (lf 3195139)) (node (node (lf 10671546503) (lf 7822347312344609701912) (lf 10671546503) (lf 10671546503)) (node (lf 12416589985) (lf 1062937482385784844) (lf 12416589985) (lf 12416589985)) (node (lf 7852564549) (lf 134152364916786) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 1400995) (lf 8264916051025648255006) (lf 1400995) (lf 1400995)) (node (lf 14027366541) (lf 6272631656766815633428) (lf 14027366541) (lf 14027366541)) (lf 16175177957) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 1135014318145765392) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 9298239963929923944478) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 7231925398996240449556) (lf 131405666967695) (lf 131405666967695)) (lf 17114734831)) (node (node (lf 7379454317793767399556) (lf 954873085252239432) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577771) (lf 1044957719029415956) (lf 130304007577771) (lf 130304007577771)) (node (lf 1777863) (lf 12349341752) (lf 1777863) (lf 1777863)) (lf 135256306680024)) (node (node (lf 97316510998665) (lf 8265096187314162008080) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852154917) (lf 10738532360) (lf 7852154917) (lf 7852154917)) (node (lf 778319) (lf 101166478721066) (lf 778319) (lf 778319)) (lf 3326223)) (node (node (lf 6789122479188201341064) (lf 1080950779503951900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8412670170696942895236) (lf 6789194529629104635916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 130855843250256) (lf 16577798375) (lf 16577798375)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 1144003925751349272) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 7822320301741961707564) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192721) (lf 130851816718356) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992464)) (node (node (lf 9887652997286160605194) (lf 1144037461594194016) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8707709974640019669132) (lf 1062972119015325738) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385241) (lf 6494019616045590200356) (lf 5973385241) (lf 5973385241)) (lf 2072701)) (node (node (lf 10403094675) (lf 1134990677302804504) (lf 10403094675) (lf 10403094675)) (node (lf 466985) (lf 8707664918298619166728) (lf 466985) (lf 466985)) (node (lf 1013431976714764448) (lf 97868346441776) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359007)) (node (node (lf 1279072873654468628) (lf 927851479636181020) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120437257) (lf 936852085981970444) (lf 44535120437257) (lf 44535120437257)) (lf 15638257865) (lf 3539297))) (node (node (node (lf 13355786375) (lf 774706000279396382) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 9372026947921477763116) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353737) (lf 792724804620124198) (lf 132506252353737) (lf 132506252353737)) (lf 1085497268139327664)) (node (node (lf 113809185431691) (lf 756683904920027152) (lf 113809185431691) (lf 113809185431691)) (node (lf 130853293572238) (lf 1728700) (lf 130853293572238) (lf 130853293572238)) (node (lf 761883) (lf 8707664933691781955620) (lf 761883) (lf 761883)) (lf 9335178535360133824700)) (node (node (lf 116558434312338) (lf 7379472332187444281368) (lf 116558434312338) (lf 116558434312338)) (node (lf 137451571396778) (lf 7231790286609372577804) (lf 137451571396778) (lf 137451571396778)) (node (lf 1990891) (lf 8707691962986127622194) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 10805829777) (lf 1135039055815114780) (lf 10805829777) (lf 10805829777)) (node (lf 8560262142083443769480) (lf 12617629710) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987) (lf 3244399))) (node (node (node (lf 79791760605869319544422404) (lf 774711505823563816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1925291) (lf 9298239993616737894484) (lf 1925291) (lf 1925291)) (node (lf 134705007206549) (lf 801737501433020464) (lf 134705007206549) (lf 134705007206549)) (lf 16980549845)) (node (node (lf 44531361898505) (lf 9371657637358869921808) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 720657313366704136) (lf 11879653521) (lf 11879653521)) (node (lf 1663131) (lf 8560081975002093977638) (lf 1663131) (lf 1663131)) (lf 3326211)) (node (node (lf 48932092846089) (lf 9371873814539030609944) (lf 48932092846089) (lf 48932092846089)) (node (lf 12617908384) (lf 6493992581253686394892) (lf 12617908384) (lf 12617908384)) (node (lf 15638241477) (lf 12348538936) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 88255274378863047984037892) (lf 7822320294045380313118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832672909) (lf 90169885884436) (lf 14832672909) (lf 14832672909)) (lf 16980484325) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p24613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ea74dc6b30db53a662958db29d2f1adc35a85689d2b0d2c0a689549d2711a428b84869d2311a42434483872a120a747c57b0c093a3623484828f771ef43dd4e8b82d20612744c675145d3a1e726872c9c8306ac0b38e410395027e294861f0de5027604e8009013d1ae635c86ee8ddb170c3764e198b3a15ec70c47f78fee28c435c87f71c8a28c20c9cd6519de30cc18b81931af93a1635586c29caf119472b46198afa1a0a30ac6150c3215a2741c51d1b621ecc402873f1b5d3a0626c81a09cbb1a143534e558a4a39ca6e7c4bf08ca39723fbc7f713492aa626a85c90d4d1fde55489e50fee28a43368e550fee28a40aa8dce9cff1ecc73ec8051005373e3fb8dcf145139de2e4865e9cdf1ab46d887b3100a200c73d4e559456149472a4e6181ee06f26e7c50d08ca19b47304aa98fee28a4232866d155207840ee8a2b12aa269428284bb029e373a732c51b0bf61b7271ec1b50a5636cc1b0817506292aa62958db302ea06d40eb8e6506fe38bc162835c8fef39dc33f8a2f1cde28ac28386ad1cca19b44d286c30fee1fe43a087b5100e2aa471e4e778cfe28bc7378a2b0d5a132c290866d1ced39ee290868706de1b9a73cc27f0ad139de28384690d861fdc3ff87f90f7a1ed439d85330982130c512895503ba26944f281ab037e051c3aa4e6f8cfe28bc33689a50a1e14943568e7303c2079c4f28955035605347374e658cda3994514867f1cee39e45158a2f134a143c0f081e71c8e27944aa8a31035605343568e6f837e39bc39d4e799cee3994514867f145e19b428e850706ea391c51886ad0d861fdc3fc87b5100e14d42998e750856123c26089550dca28940f18607120210fc51685c90cb939de5558e65145219fc517866d134a143c7238a310d5a39cc51586c30fee1fe43a087b5100e38f62908e7512aa14d4299842b0922123c26086e5144a181c71e89e50356072406684131b7a289a73ac4c30a6539ce26585110a7d39b62928e589cd71fe43fb4e678ff61e8423b4e6588ca19b44d2850d1c8e28c47328e67145613447358e5513ca078472c853f145e13c43568e6d12aa12fc23b8e718f4639be3de87ff0d8539b60b881d49cab269473584d10a1a11940d58e5508ee12f42298a249cd713440a7895503ce39a6289853e9ccf269428684650cda12ec733815508ed399e25d8e4714622694286879f0ff21ed429085329ca7051c0a7895509b20d2c7294e65934a1434232866d0a5614944f28a2b035612ec7328e568f431fbc3d04e6582aa2692731c4651cc312ec6e7c4771b9e36c272fc7f70ff2201a72ec477030a396e3cf87f90e591bbe29486ee9cb313447254e5788ee39563d087ef0e6e06fa729c1dd02e20682728c6c30a6637266e487f68ddb1a2c29485bd0ad21adc30a86ec8cfb19dc33e85689c9f1ef43a34e4d8ff21cd2725c5150a7d392625a86a29c8f1ae4722c5290d161bba721c6ad0d8539060df8e3f8e7e20143994e3d82e236ca71dc4cb0d4507fe01c81fe8eab145c1ca84848b5701f43aa87f10e0916a62d585a9096d1aa60fa85ab0d5138e605680ca9c6f12cc1ec4e35822a032a3edc2e90fb61d32719c5d504e3029c1384393870a0e4a718c40f0e9538be0fc866706291e163d887849c5b37fc3a54e2b87e6100c2814e298282389e021815a9c4b0ffc28145ed8ba617b21d7c3af0049388e05280c09c430e1423983909b5307e46d44e1f814603e405d4e1d8afa173a70dc04b0902058a70cc6470b9d1aa603482108d431a8425086a88f9b1fb43e64e17837206dc01247118fe61c4270ac51b0db5384e3b186fb1bbd1bd637a80069c2303e41744e0f8eaa1fc43b582e88def1bdc0034e0d8b0e1812705c7ed0fad38266fa82f08e630e142bb847307251c0e0f9804904111b8638187308db31b6427786e09c0f019425b4e058b3a173a701c7db0fa90ac60f98045056208026fec5d303e237f23afc75f0fe21dfa700c7110fb71fcc3b647018e021f6a6ffc7f10ea937f60528de104e537ee0f9804d0b1a081a3acc7d30bd51bee37d87588f8f37e42e987670a961c043e34df98ba609ba2edc5d90bb6140a6fbc2eb1beb1d543f8876a9be707cc333858b0412003418a4df18eae1d863f987609bdf1c3c207c7f10ebd102620784ed081137b60608deb8fb21c563d887149bd31c4c6f3c7ed0f0537960f9804d0b1a08126f1c7d70e9f1fb43a74de18bd61b363af87f10fa50ab636682ad0c09377e0f8805504193776402873e9bb7014c2c9820c964b087c10a8b249bb31494268853e9b7b149c6de4dd7815a0a740654dd58bc2189a6e9c6bd0d7615a21f0c1b103b606ce0d9802487b70f8424f83da8bc317842ef85029ba3135c0d24dcf8f6a16ee3fc879e8b7316ec2a185b89b9b14240de85311b971cd46e4c7f90f69371e1f584289b8b31441268c849b872da41268b6e9b83149c1d583e3088a108a17ac27705ea0b6a6dfc6b304ee0dac1b14dbd8756109a6ddc6b90de1114e29284530a2614ea6dcc3e308091e5e37384438e8e1ef440641a78bc6140a0cfc1a70946067a1afc3bf071e110c3c087f30f2d0d761af850106b936de2c885d50c2506c60ba81b103b536d62f985ff0ad136ce0da81d49b63147425d85050a6536be0b581ca9b5b130c2974dab815602bc2814da982820c526d3c1ed03fd) (q (ReplayFast.packedGroup 6 0xe541ed47f38a3e3a8a3f8c4cd1d9d1f1e0f887c686bf0e141af47ef8a1a395a3f6c51d1d491fa62918e4087c314ac1f047e18a3a37323eec5051cc51f562878eb08fa30a346fe47c58a3a3aba0ffc57903fd09c60f78270855b176415647c3843a2c923e0c2251bb51ef60f88df8839b148c0e645378a3a14da106c1ef041909b60f8826c84e707c4139426f83e209ba13ac1f104e90e3e1c2838e87230e141c844178a3e105a23bc46508ed11e623284788a6b147429a41d18a4607420e4c5230391073e29181ce8dcb148437246eb8a421baa20ec51f0839106e28f841a882b147c20a44198a3e1062394c7bd0e511cee3de873a8df31fb437c47098fda1c223d4c7f30f511bde3f986f68f031fcc3c0474d8fe61d323c4c7f30fa91da63f487688ef71fbc3c4413b8ff204ea1d4c77b07511ec63bd87e08f5f1dec3e847878ef61e1a3cdc7b10f351c763d8871c8e171ec4385454b8fe2152a37ac7f10de91eb63f887dc8e331fc438c454b8f82152a3d5c7c50a951ea63e1854a89331ebc24c47898f561262394c7ad09311bfe3d4849887531e241d4413b8e5204ea003c6ff000d1be637c80068a5f147429741cb8a46072a76fc4c30a63147429844838992145c24146e98a421ba229ec5250a791cc601b87309c6707c47194dbb8a5236ea6e3c5271b8d08260f98208840f07cc103439f870e0e7a335c46d0cd5080e0f98202840b07cc102420183e60802108c1f50421150629285408a7f149429f453b8a4a14ea245c469091512162348484891311a424444238a4e108a1dac3890769109629384248843149c21044278a4e109a214c52708511bc629486f0862b07e418a41d98a5607620eac52b03a9075e29581d68de714a437941b18a5606c276ec0eb00493b6e2d686a083b714ac0ed4ea38392139c20b4dad82d2130c28e81871d4636b276cc03b01293b5e094809c9dab0c9c1948ce29da70cfc6be4ed180ea2d1a767c1a1034a055c0424e678bce1022729c6751ccd114e26a84529c1714741a18e528f3f17ac3c1ce0b0f0514ce0aa84bb0a1e147429987b50ff21e7c766c4650cea11da761c6751d853b2e0d589a49ccf11942878e669cd314947344ec98cda1a8222cc52508b13b1e0d581be9d8b16042e74ea98d5a143c3614e518a3a3942733c6c302aa399a070c51d1d51036e06d80e100493b0e2878e569d8314742994ead87c6144c2238404900b07cc756478d828e3a42358c6b10d5e15a23bec7ef0f191cf63be873c900706ac6d746e7900a148440186e69c9714947254ebf818e009223ac46508e93af603a810e9d770e8c1e3473f900a1cfc6d744878996121a75cc6a70b4212da759c68b0d453a9e0aa81be9caf055472b46fd800e1ec437e4e9d8a1206ac74dc5231d4d36be291836f1b5d1e8e3de87a28e4f1df439347259d421c923c7c8050f1d39fe01e8094831300ec0654181831212440c04e7589d213740df448788d2121a241c46909051d5623487548fcf1fa43f34e4989463922739c68d0b7a1a7a72cc4b70d3e17241da4e5382d23a92722c6b31c89121e33f848693cb12fc4f24db38a361b72518c50f029a3ac474381848f2f14843cb4a2f87c6140a4aac51d0a0e1ab44aa4a2d8e761ef43ff47978f2e072a515c4ef09e20d82045c0911ba10216045808500491dd640287748c47188c51547a7900a1e9c24c4a2b8d1e1a442b44a2989d239ea513c80b0f271fa43c94a2580e6061a4f2c14f03092696291836f1d3925563738e7f0a6514be26084390a5d240623685028fef168c2e7474780e62d2a397ce47146214844d28db30e5e28ac0f089e503560dbc6d787470f7a20343fb8a2f11031ab473d44598a26116429d47f78fee21fe28d873586d23a6a397c9a50a1239644aa8e471462148439789e51d5239644aa89a50f6a1fe439a8eb28e5f1fdc73986a10b5a26942848e5912aa391c518852110fe22042958e750f661edc40287ef10061e3439789010d4612d4342859f0d123ae451786ad0dca181c0da81db01e203b451382110c1a28b42e183030ad209fc16c49019b66077c4808e5912aa130c4d284cb09aa28a45128e5300e610ec1e3849503053ae673984b50a5606d41b486b303b60dec16283629b6736cc5158eb78a4a13447344db39cb225546d989e502ce26940d58e47146214842848e750f66201439f836f03953ad603981829d6706ac758c14d037d36ce6d98e730fee1a8c2518e989d5b16041014e59934a391c51885211d5a27941b781ab1cb228bc74ec6ad1d3a36ba72cc9a51d5a27940d587f71ce6391c518836f0d4214846d7873f100a1ecc72c81e703c628ac48085091d5e28942e48a2d087e14d2757c4c1087614c272cce47146214844d28ead13ca06ac3fb8e7309b21a8c1b784ad1b5e1cfc4028733096a068472c8147145614240df4ead8fee39cc26c86a303ba36ce25684b51b65121e28c84869d57039c6e04ea98a1239d2753ce7502ce1efc0e587498efa1d2229ec51308b614f2739ce7313493a5628086da9ce73a541a5895502d2391c518833d0a4239cc1b98ea5145607844f28e8986de362219bc3370eef1fbc3bb4e739d2a0d2c4aa8169067a391c51885210fee32d45558ea5145639cc72c8e8914513a9628484c31cea0614751c7b71d431fbc3974e9f8d1a1a242b44e9d8886) (ReplayFast.packedGroup 6 0x59c0d584bf029e143472d84770f3a1e946ee873d1cc20722304c1e1145218244a28f3b12d6200c727880d06de1a1c374860d12c214542238efa9e7739145144609829e145428681690c121cd2514c1e1145225140d58969134a3dca514c1e103d23cec25f846509a228a44fd86ad0a26114c29d89f1088e27cc30683a30e5128a625f814f03563e140b389a510061d0c2298ea114513e164d289169e7712fc0a781e103d21344723891913fa144c229853b148a10ac2238073149a0e8c79640078e7e001c757ca4f12c63a760b4814d1cdf0d043f6406f8dfa01ba486c045019522360588024877715ec36c4007800e1cfc7b7850d077625940a781690f5721fc304c66d1b9d0eee2868db10f6a16ec1dd815508ed0eee336887e8753391c52d433181e210a2003c3310e7e001c4fa8a4f12c603843d98e7d14a6391c0da8a550d5a1a1c37286070c1a0ea452340078662001c4b28969128a36c43d98e7d1c8e06d44b586ad0d0e1b94303860d12c20ea607881db09663d22003c3311ede1cfc0038a591ede391c78e8a5a800f39bc723850d029e03843da8e4d000e06fa037c6090f55001e0d781ad09d2053c28680e10f6a16ec23a838508ee19b43db8ea10f6639f428e846502d2382c3f681830e5e0cf40178eaf077601cc0378a45111a001c34386e50f4e182c30683a8877724641dd890c9cdf14340a780e10f6a16ec23b866d08ea1edc75087b30a3a11940ef81690fda060c705833d0e5e391c75789fd13e20eee34383bb0f4d38362ee8e0c86631cfc1988963149e03843d98ddd1cfa071c7238f8486631cfc7b7833112ca39bc4b443319c8e3a740b3814f14b61fb419e83309e6b1ed47268ec69d3b06ac4d2836f1d3a2962198c167029e14342328523038e296c74e80e10fda382c19887b30f6a1edc39787a70b763a8423b8475030619b41dd8eaf1e751cfe39f8f351f1a26e27c7cf1b0835373e1a08dce9f1b134422c4f358e7e3cd44dc8e658d660da47324f8b8892196a7c4cdb11f073c443d94ed980ba3b627c0c61f1b753a2e224865c936b0c0c1bd47798a0a14c239fc779126626d439f8e8a9e53110c374473f83c2265472289bd0a2a12fc39a866d0e7d3a2e3bc89b503c207a44dd8933097e26540b388e108a626c40398f288ef326dc3bc8f6f126626d44d88db10f661edc7458ea100e63c1a737ce6f1ee7391c4b54f3b93e2290c7378a449d17391c7b946b78dde1bcc75986a70d6e1ad42ce857d0ad128a60c1807314851de626a8e8b136d1cfe0b38151068206146e7872b09be1cfa3bbc7790eee393c4048a289d173cd47c08e8b1ede24cc4da8db10f663dcc21f8db10f6a16ec2828f8306d21ee43f3866d1e753e1e02282089f0b295451489f49e771a8479d86d89f033a2c7b789b712663e044da85051b621ed42dd8f8382a211da7c0c66d1d653a2e7b789b7136a24cc19e8db10f6e3a840a88e8a9ee739f46ee8f73145226f27bfc5831efb175c2b44f35936a26ec7b78f3512653dee3d58785071d3de66f4838e9e7b034c79e84189eef09fc1b14f3981a60722757c06d02fa3ce47574f75840a168c00482109ee723840ef89949ee308a46a34f6f9ede258c2618a4e9edf12fc25d89649e6b26dc79a8db09edb1e1c3a94dad80e2141c6d64d559aaa11cc60d43b5876a12da7b5c15518653da633a815518613d067a081c89ecf05ac0e44f65897a3b0a7b1c0a901953d8625883de9ebf0eac2104f5d9b6a1ac436b4f5b8f6a3bb67268e6b1dd9021e04381731e8d3d6626c834d1ea63d5e25a81a09eab011c2c4839e9ea713642e5834d0d4d3d462e5834d0d413bd61cf8585081503b62e586a081d303a407680249b7311241f18ef48eb311246dc454b8a961d627a7c34d011e067a7a6c6ad164b18345924f4b8b8e15a27a4c3e308513d1e26c834d03453d1625a81a49e871e4c3dc4f41892a105a79dc5e71e753cfe306841b0832125479ec4e703913cee2d685cd0c8a0b9c3974f39871a11d279bc4b108513cd63da85bb1d993cce3348da88e5314840b486870e5220343724f31882a289c3724f2f808209a2796c16701a6060c784cea11e113cae1d180d31e563c2272dce5b08ed3cae3be83c69e53054472d8ecd8a1605447664f278cfe3a32792c4fd08193c8e02c80969e43025c78fc01502b53c763568e529e371e4c3a24f198d62140a78bc6ad0dc93c5602180ca9e2713943724f119bba39f4514ca291b5d3c3e2e8856b0b6a17ac3c487ca9e1b06d40ed4f0b8036056a784c7430f221fca77ec36f1dfa39ea3c6c66d0f193c1e0b48341030d0f9e1f384069e0b0e8c20b4f038b061812780c3e50a053bfe28a8efa9dfb203472781ce9df7134429d4ef981ce04ca77bc1670356072277ac62108493bce2848ec103563bc63d98ddd03913bbe0ba80249ddb39d43614eaf89aa173475783dc9dd7139c20b4ee98dfa1eaa72dce5b03053b9e3b882e89dc33b840c34ee5809a3b8e2c682089dc33a843db85369dbf1ecc29b4ecf9c9a1f52758c5091dbd3abe25886a4878b1a941c685ad07893a960a6834103093a8e1f685029cc7134472bc5130a7539063a88715018537362658dcc9bfb051c7494dad868636b2020c03d0082121202fc05f096d37e61cd8e8c9bb712c41eb47f98b921fe26e6c5110a752c9634386e48ff3))) (q (ReplayFast.packedGroup 6 0x108a839c511090941c6240839e9e9717047a545df8b3a177c2b4506f89a21a2c35b46c785ca41ba360c6c109ba1b1a837c5e90c813d9e0698f669d371ecc6ee8f6695970b441314abd89ba13a474d4ab395962acc55e4ae98c3a185c2b44ae795ce2ba41fe8a9886771a1c19d4df580aa37d23e0c1ef0f8113d627b84f506c141b608f8ed8a0d7017404a50698242032a559c28315653fd60228ff4a0cf12ec7c150658b02418e0228204957f2ae4561828315992a5e55f8a9305162a5a55fc289052a2afa830ca91155a0a3455a505f95860a2454c505d958e0a4c56b505b8b02095c82cc03f040941261259048a0af1c2c3a8500f850a403a82ac4f709ea2942829c2d70b4e189a828c5a70421413e1e98098a09b37bc719504b8b4608423e8c5730fa141262d1904780ba0842822c5d304e5410e2e885eaa083104c6db4a3194620bba81fc0f700a201e2221c4430dd540f6029902ca077029c139503981fa0ba281bc5d504e540d631990338b2216d2818c055205940be02a820c8a53167429385290bae191c313502d8b2e0832815c5f50ad140a602a85930419409e0d5850903791de625d8778a04b1c243b75023841a16d4810c7af0eb9407e053900da01a0ba2718ce3104e51dde269853e867705ac1b787770675407626c86a6a0370c8c67650199f3e075404a5017806a0e3c6f480bca02b00b46d350138aea40446f1cde30bd5403e052900ea02300cc6d3500f8baa0bb4806ca3104e5402e02a85931beb0bb46fa820ca013150c2a385eaa00f01f4802c7870e19400e05282728343134c0f381a09f3f077c7cf50018602078c1bc4fff86460c646664ffd97ea316c1918c9e9e4f132c28c8f268c37186c1d884209ff7145c1f184490bee0e6c2024f198a363c627fcc4c1085a14c27f1c4c10a6d3d0e219860d1fc61b9424784930a623d0c20a4fe3901620343c987bb082a12342984d4d9742334414a8d4c82530474094840696530a8c7ec4b21965208ac10f823716412ca67f1823104362ca27f8cff11aa13f8e7f18b229fe333bc1478bc48bff146c2ff86dc813700f404d4feb9892318410d8c949a473fc46774b939a463fac5c9828b17093fae1468fea9a472f0467582891a453fde0c880949feb161c10241d583ba07527f9c4470a753fc65e282891a4d3fbe0f38e4a9fdb162c1014feb852a331269fc045040133de6d58f1499af34fc6a3831b06320c5c6ad8c1b1ede3362664ccc919ee0a1c66b4fe9863e31027f3ccd917120a4c67c4fe5862e316a7f1c225196d3f8612782009fbf34fc67082911ae933066608fdf1a760a0c66f4fdf850e0a2c6664fdd8036058a660cd191a0e0a446604fdb9b563ccc0654fd98b0e080a7ebc04302c507167ca8da6837706ec26f81c49fab012c0124fd389b614c27e8c04909153f3e024804d09093e0e7c18ec09f9b09dc1ae8fbf1f851d0e3a287930e86148c06983a30ef6138420b4fcb83b213fc25984289f93131c2888fc19d1a3f047484fc786e614fa7e2c1b503d53f0e7488e8d02823f06025815a9f7f13bc27883629e530dbc79488028eab393c4014427884e109425984ff03b5132626487549e67010c023848481b73ec406d41b386c63ccc1ae40db81b605de7d881d903ae05dc0d940dd81ba038c0124e5b808a396a311ce970dde188c3784f9d83be3e727dec1df06fd3eee27e84049f7306d40eb4fb7894612cc1ee4fb58cea1f727d9cf6d071d3ec60ba8e989f5f059c3d54fad8b6a01f47d5c70b0f9d3ea60a68c329f4f1acc1b04fa589fa1bc27d1c1b706293e8633483149ddf05dc7774f9f81ca075a7cec0e503b13e6e0a68bf49f330d9c5284f9781e2075a514c15114513cb61d18f2c9ce339c423b4f958e9e1c4a7c2cf851f2e3e546854f9785060a3c5c94f9585122e827c2ccd11f0a33127c9c2830522348a7c8c28b1a993e161428b849ee704f40bc4f6f80923cee2c5820887730ee40c24f2d80e63cb279ac5a10b3e12da763c4bb097e12f44b843bb8afa0eea757c1f1050607fa730cd991aca0c7c67746e78dce14c272dc587056a0822705ca1506de2a0a514c50b14512d46053826c94a309dc1b14a3f84ee0ada19bc687066e2022518c7610ed924565a88afb02062f5a39fc43f0a690ea62848ec6800f1cfc00383a914a23e3475747ed868228c23d5c14d0fd91e7638085ea8753001c1d4879d1f1a259a3cec3a90e7e001c7c681e103d224544fc879d0cda1eac52e85150e691eae0d584bf1d850ea600383a90f5639944b346e78dce1eca2fdc0710301059628d85fb0809057e0b2800d02bd1eae39f87ab075124460788dc08f5705a40a7850d0f550ee675087b71b610ea67b7873f000e0ea41dc8f1d12d10ee67b78911147e2964290868702d2053c28683b9068227921dcc4650e561cb475087a70b761edc1d084750a620e3421583b91486373e26a8a478b920f5a51fcf6f1e3928a60b486751b9d244678e8a5c87533dcc39f8f6f000e24441d4814f0a1a36c43da85bb08ee19b40b48e0b0fda1cbc19e80ec9223391c52f46e98a1a3cd46d8460988ba04ba003c73f000e18244b18a290a2a07844fa81e912223bec7228a5510061a1c1b787431c9e3a8440686e90c1a291c0a68341089a06040398a3e945307844fa81ab14a6391c4d28a548c13001c304873e8f3b) (q (ReplayFast.packedGroup 6 0x44de6358333193144d601f82078b02081a0ecc46f08d2058a0b8c17103ba07627cec1711f3944ce028802901ee01f2898c56b0b260f0c31b85b4a25f15b489387c097831e043ab4b8597822e12896c8011c8544ae6b18ced062e35ea569d0f915a544a63c78e7d0831445e2ee85d906c53f6e26c86a29e8341dc3414d4d845640425e0cf411a9a0a3c5e04f41852a0a445d04b8599d62e146a647e9829a1fa2620c2f706ce0de23f5c78f1bba3d023f1c7e30fd61e3c3dd85350a6e136c24684148dd731046c3832319f5125609f815a892711a423686828833106c20c84931e25107627181d0839f10d479e87b3222e3f6a0e6c1cf039a125424b84e709d2107451386eaa24f1d5c3c0838ea24b00a42b5912387820e3a890c15516b9447e1a5901ca1b7146433f8734957b12f472940ef81de2af279ec78f1bba3cf27edc5350a6e136c86d4f1b8a0e14d2739c43508a311443d98f1a9bf31a042658df8909f04444274e599ce6396279bc4691fb51d0e21887428fdb05a43f64e3da1c638f21afc02f06bd1bce79b86f2a23b19741fa86588bcb0f942f2511b8cfe120a88cc06d0b9a0f72889c6670d0537262838dc8a1ef05ac87b4f1b81a610d4889853709be136c24681cd1e361c9286dc49121b5445e26f8534a1b7034c86d8418a22b1a2c31286f29fc710ec7f15113886a14d422887b2a22316fc1d683d69fa71cac78347f3886a034c26087c507461ecc7e9878f0fe50ed60bc83b4a21f172c35350ef8c0e43ba886c58b0d05427e15e909f056d2e161498b84a2171a3435351098cea432a883c7b30a6928ce48180731465083e1078266a20b16fc353434389020d0a36fcf6f214a1b7a881c5830d054406674837719b10e6e79d839b041143fe1c58387081943f635686c4a1f719b472150f988de11b418a4dad886a36b2846cdc1059a3d7a55ec3e32119061e03881868f2f130c0b3836f0d0e3e0c55e84df0f2d43de34387969dd7132c74943439e0610320c3c343030d11463c78ddd01a6073c0e684951dd50eae22883aa94e7299c2198eab14e543d6206840907c6118a879cccb19f20a345c450f18a0e390a877c0e7089610961f184249b9337243624ffb8bd21b1230dc4690a4e0f8c224861b1ff528be2938a2e873b0e74242508987c60faa3acc52707c6112430d87590bee17bc4804ee1887601cc7704f3f81a63cfa075c0eb211143561c790b78f021f2a79ec0d31e7a125420d464585ca19127afc3e3088a3d7a7e9c7451bba1e4c3d98fd3082d3fee7fd90b6920315a46e989009e83034c7a04123824a048c32f42ff85fe435271bce3701150ec61d884b6a1db07ec6744f4589423d12010c00f0042056a2c4c04b0b1143ae14a8c8a887310e429b50e98b1a0e7a873c7b10eb928fe02482008733135c0ac839885f30be451f50e5843a40f2871c1f903ee0d72870c7b51c9a0ea286fc2db21bb018c10845858b0a160c74650db8f2a1d240e450d98cda122286bc5570c09435606e812ca1a7179c5cf828d0526342265dc50b1975434622e81349deb3bd420350cf88ba10221cdc39b091542d685a87b4a19b02e40e050cb8bd21b021ccc39900823ccc7e7804e826302d409850c984a60ac2863ce170a0543162b485ef21870f9413f85e4a183141c76050bfa17e10dc21e896ca17f233c21788d0a17b25cc4bd843111ad42ee3f387fca173323c58f822918b5133e37d8712889b133c226853aa16f374c28143af87120eba85ace6b0d8142ce38887069977054465d50b1850633ba2d5c7c100a616aa857c045211d42b66718d5d063a309a855c5a9042142a64ab807511a5429e02482069df3114477c50a58092425a851c14106c1428611e82d8a13f161c103472581a6105a085c7250215427602c8094993b32745f8817d1635426e24e8502a133160c2c2848aa12f161c104509584ee06ca849c311070142462f382bca11f162c103508d876610a2845c27705b142260778024a10f16347c3508183f633ba30ac615013d17c6184837a889f17c42b443eb889e42021d5c3ab07d5421617b837a949b27f452680d312313d5e1c4846b096d33266648f5705220a0c6974f579aae0a2c6884ba7974e11cc5ab4d0d9a1a0a4c1428d289a1b354c1468d0c9a9312847ab4c119a92353c2398c10909f016401d80988107213c4288024810302040008082a10318847af507390ee21e40125013852a404a805c21f201541c62848f829d4b05a47524efd82d63bf2836c3492101406e14290029fef00f47fb4f91864e406a233c2831f2104ee233813a8b1316248384ff3848641b27f7c5131fe507560b881d49fc300fc7f04eb389a23aca766c4bf1d9907fe0f681fe8d1f05c43474e97898e41ca269c4d31fdd1ba60aa86e88d23079c72a468f83ba3a6230ac6910d1e3a5c30a86f09d8710b41d184149ce33b0c2748e5299a706d429586b30a36140a65dc6751ce12cde26385111d192cae22b8cd29643093c10247c396422cdc3e18cbb04522caa841c3870712135c1ee5081861a172c133416588ba059283fc31720fb41ec68e82911a1141ee141828b1a8533fe35986dc82cb0e1c1c5816499a70e1c1c4809109ae0f625cfcb9f176e0a1c5c84b3796422cdc669821919fd373e1c383891b9d41e61289064a0ef132c242507586963a021f5c0df07d6) (ReplayFast.packedGroup 6 0x2f94129824d04aa2c446368c77224646425f2cc7b0402080c00680490aa231bc5f2439b97e231142f3828107362c6c63d820100920c9c5f2439b98e6084c7718c750ae60e6c1db8bf1188a0a04874891b11ce08ec63b8b1118ba44962c99124a1d32fc46228ee318ea15cc1cd83b70426179c140918118da45fc0228f3b18f63e1c2c08c770c7216e43e587811c422f941ff8b110126120c0af4e21806e3882771cbf117aa31121cdcbf1188a0e6c63a8bd5809a0a04771439b87362fc462290e904a231dc11d8c5d0b262f542b5821316220f04892c5b722471f2c3c083fea1d32fc46228281147e2fc4622828117ca08040068fed040631ec2a88c6f86420c546374fd18a2e3f421cdcbf1188a179c140918122fe0114100828117e231146368bd51622084c1cd87030b02163463b8c75078218e4633d18307ff00bc891439b85022fc462285e7230245fc0228bd516222f946338c7521d20ffc1cd4c678056084c1408bf1188a179c8c0917f008a31b479d8c7b0ae244943c287870f9e1c348c88c7102fa319c1e08c77232716047c35191842608f412a8c5d18ee164c1e086390b6944961408bf1188a179c8c0917f008a3cec3988c7a97ab2fc462285e7050200fc82d8c770ad644948c08c6d22fe18e48b38213047e31742c985b30f9237fc8178bd5231f04447b15167850244e601f8200a24b2fc4622902385023f8271ad153019532b602d818f0129329e10d859300aa408a64ec59300aa459a3fbc2450fed325e0548e3498cf01fc040805101ea3d8c5ea4bf1851631f25b8cc4b051631c258dc2811fda3dbc2c58f3b1f0e084c013804d007e2dc48c08b1b123608ec126912518f22fc46538cad193a319c0f880a5070a014c03f87050dea04e46f98c96a24b0a345f28c7518ee31c462e83c1224a05f402987870e1a01fa5b8c21305022d4c8bf8b7716e62bc448d823b049a15cc5ba8b6b16e20f04029817d227201fa8c6c59322cd2c6e58d828d16212c8601f8b20a3171a2418a51898abe1a0a8c3d0210b6d46166ff87c091ef164c47b4cad995a0f046534b6da30a2db41418b68a30b0a3c1428c44a30742dc2dc447b8e063cec3418f4108f63f3a8c0d18105260a34636518198f20a14645517f96de2ddc1438b6c9d93023c764480f8cda3f0a3a4cde5091110663a4880f0e8a1e4c069860d08313db67b681fe9fa301347e84ec989b23b228b2c30b011e04b20e8c16b0d0e0dbc0e8441b874610c420d4f13a2ca1de2764c34d03493b0e2e48ec88c073c4c761436b8a36180c1b5517d83be03928bdc1e91bb13e960da85028de73e9437951798a26111c20351778a1a053c0de4e4b83c2392a782c4311e0945d65168ea8a2e70f4c80e4ebd85c63af28b8c35d06c645be0db8e2e9e6b3cd42e746b78696136435b40e581ca3ee28b6c16f1d010e5e1cb84c9073212521cbc4ff09e2115c1cb80c7080d0f7e26a83dea2d7162c85351238ada448a3bbc5970baa1dda8b4cdff081e377c2a38270879712ac24f84b3094a3cd412e83cb0b9d096e12d85cea2cf083481085b2a2c7145c1ca8404a1af43e46d486690a053e4e87c85029ec30fd436c4ed58f6e3a967508ea49c63174c46980a51c613a9e0198e5d8ba602940608d7b9bde09ca3a1c25d033d07463a181d09abb2dbc07b8b1299d737a40604ce382e6017a662ccc5188d32fe1468cbe99a3153486b4cc598da0a245b74c2d8b5a0cf472e4467985a3e4c2338d0a985b334467582871989248e265851922c5085e6be8cef042e340a48fc91f184d2486490831b064a3372490cce3063e357248fced51af5246e12888049207143475348f7a16e16da473c2a71fc1234e2ba829520211e562878ffa8de31bc4469868f11ee239c291891f0a120d2c26c8e4712460dbc8388f1109821ecc48d853508561e5448180930b9a3d8488f4795867e35fa3c8c54d0b461a0c35246f1868205a4291891f0f56239a291c52312420da44738eb703ce234c0a6815f03c223dc723892306de30b2291ceb71c8e248c47381e11d9623da20ec5230f221e543bd874908391bb678085688d6b1bb435a86f0a2cb44a43d951638db61a84351859f0d6137466b28cef062e0d2c6be408982e602246e85101a202316a8b0cd9519de0a2c693436b8d660dac36e515f89863a928aec14d16cd456e2fb8568a2b315ec3504f7b870a3dea854c2eb0ede1bec8184e139c2609c2519c401091501de8548a3300ee01c448d50a9a15225ba1cfc57f073d40ee2e9903aa2af0efc1c75155881e1ef2220c62d08261102033c6a90422019c25b51538026002c04c4d638546416a676cd6317f633b41908cdc9ac7358c60e831f1861358e194831d1ac54546009800b0129453e3179042a29b18b4821514b823e00ec6eb5057833a0f5404e4a25805e415c03e475d8eba1d9c3bbc20d000a09ca0f2c1e50eed0f662628a24875f135c1d7802501120f628a4c1e70eed0e6604884d70a2e0e54264845707320f640ab83af018a0f9a2f6c28b0bd9451e8a38323063a35828a3cc2b062e30928a2cbf5063a32628a1ccef18660c746b243dd968e0f046c643ad875a0f721f4c3e90851450631986391b4544fe30691289de306ac77885349d3706ac74d8534a0af415c0ff50278a12409c89ece4d0f6a14d289dc56d0782020489cd005071d)))) (q (q (ReplayFast.packedGroup 6 0x113e2fc844e8f6317443d8496981c205347ad49178b16444a44cc29b1641225e2e9901a8eb303e457845b78f763c6a2a0c5cb0cb1145619f90ec83af06d4359836903ae0d8c1628fbc88b310cc3068f12861f0c3c2e5865e83e30ebc0f8854087cf131c22c41f189a614541f380071e4e19fc0f883731ec1116e22d8dcc8a8339b41d7444581e236e21f3c5411b9a001a1d7c3e7075e25a41a0816917a50f9e5eb8a58875f314c4dd83af17ae29642db8db0875f1a3c4fd8a5314c2290c4dd81ab17ae296428484c902ae05640a38517072a313448b8899112e0ebc29a90270f6602d46ee83e7088a3d9c52543af989a245c5eb8a591132225c215843f086a0ebc52e8a4b03721d621f3c3e7075d31666e581ba94c3313448b8bd714b23f8c5308c538d1e27ea530c9bb0b6f1ecc6ee8899112e200c2db8a60989b26ec7ce89fb17ae29642848c4d0f663c447238a6098a3051c7a7872e989b2f5c52c88971b623b0452984c10732290a5f8c4d11fdd2dd65ba903c97af26ec75b81e103d2079c4fd8007122e25a46e6814d17ae10ac2628f2d088e292a5f3c4d103c239a25ebc45314852f4e3d589ba96f30bf413441cd8c1a106406981cc96eb38b480a4b73874618340698f8f1e712dc62628eb487b3034c21883a302ce3c241ec4b6b8a2645225a9cfcf1e751ad626280731e55072e0d583a91c7e072a0d3c1a706c9142e28586b49637199c6d44aa78d1a16f43534aa58d1a1a2432f8f7f0cb9279673c82da83e314642348f270cfe121c3508e3b070e15fc0258021095a1a3434484950ad21ac40f8471f8d5e3852045c03d1e410226048808b0112067c0b78fd48daf3a1c4f246b78032008c0bc8f568d6b12f423b461b8d161ad480e45b78d161ada2d8c03d02c10e6e2618169030d09d628b861a84b33f647f686d8849b10ac32e41f18bb61b5a093c57b0c8e181208ac56d077a18c40f8838e81432fc462d811501420e6c146828717aa32145b98281008a3cec83c86a0822b02841cd828d050e2fc41408115189a3284641824d1bc9045608a812716e6370c6f241279f0e0ac42c68dc4822b16dc6238b6918a204541fb8c52822b04540238aa7154a049c5868259195a09d4621805d1fe606760ce90aa84eb096462280470c6e15ac2e982750f9216c41db8e348b63164c2d8427597a6029c2078274824f18dc2b583c3024e2f4c38f82c918862c3c1668c58961f16442da91850f911c7e1128c6e824f01b406680a700a203fc38f41158ad603d408f8115024e2c345e98c53014e014431b871f961e31642098db70e3e035a587cb0d17a60f0c58782cb18852c3e2c982250b6a40846ef45b78b6e316a3d8c62d0b2e104c06b86130e3f1ec438f45b7961e32148438b6e81430e6c146828717e20a0465180a10b6e316c5878b6f23263222587c24d12360ac45ba45b797e2316c0508ca307360a3414382810b6e32245ba8c9b161e1c0c2a882b1047631946d4832d19292c3e14080451e7632bc64d832717dd16de1cd828d0bce0a040cb891b22fd065e140919283171eb430941398d2e338a050cca3071a0e6c14685d3050e2fc41408139076e0f041de80a10b6e062c0cb82b1040200fc5784197849a094c589418b988e2da4586818b04b200ec71a40a1832e311c5b48b0d0316010c0658f630142454c5e98213161e01542c9820d162f1d5c3b0c76104e9065e0248f6f162e2dbc5898c870242032c1fd80130036025c0b181971d192c5e7b7804911ce2bc458b818b01960fec00d816302b62c462668e8c8b6f2fc41cd85b702720a041468b69077a0f041438c4703162c341db85ad0076032c009809715f7352480e45b78bce2c6c76d418b823e049c58b413999460e6c146828717e216dc09c8c4705622dba09cc5b7194604e4158839b194616dc09c8573051a179c1408b1b0402239c1018b7900120124578854d16a638843bf8dff0f8208445b5413997e216dc1cd828d16d204e46218aa7154a15cc1658c5915f60e3c013802f006e2c345f0811f00ba3fcc04c818b09ae42aa57dc5910c5607c63c28b1082732fc409c8be5161904e657d859317e20e6c1468b690b6e16b42b985d30502047c01d8b71189631145e980cb22a204e40ca8be082730154053820b070a07c47bd838f0cc21dfc6ff86f51bbe04dc09c83151fd52dc61468b690076164c140822318ba377c7b18bd295f7164c5f8839b051a2da42db85730502009c0178037161a2f8408f80cb1ec645445e9819516e2088c5f345b78ae60e6c1468bf10502084c2db8027005e2f5c587859315f62da4586811f1ec62f9c5e94afb97ae2c3c2c982130ae60a34143824f17ce2bea5ebc2130ae60a341438c47162608fc5eb8c5f0b262f9e8c38dde8b6f0e6c146828717e20a042db859318c6311c5b78c5f008a08f479d8c81191a0c9c18d8f8717ce31c463f4c638b6e164c1cd828d050231b4126823b18c62dac0228f3b18d20c9c18d8f8717c63184638c5511b5131b65f885b70b2616446364c6f8592310a2dbc57321aa084c2b985b698db310c1658c58961f31b4587823b161931b6121824f188531762b99126988b00ec08f8f6297af0a046238b6f17ae00fc8c74afb85022c345898af115f6011464b4be5878200bc8974b118f9e16c21cdc39b18e23b8c63a857317e231142f382811636) (q (ReplayFast.packedGroup 6 0x145c1a1414f88623cb2086c0b90219020e0418f8d03a20c1404188431c8e21f40d080110ac2008c2ad801910ea189c306851308a645ec8a48867012e2064412875502ba01cc437814f1611074672381d10106216418281a10022008c00f80190a2645ec8a480f3104221043aa80d3029a05745e841d18106144c04184d1034245ec8a4853b0eaa10ac0e888510a4620bc0d581671f1a114c4588b73113d0746041914922f606840e8881501a620544118019060a007c07986e30106068400885610ab63e34229862710aa212c04b860d00e62bf20e8c01101064524011875502ba45ec37181a10ac2156c0e88813029e22a47c6860d0c4e30fa0e8c01101064524011875502ba134429d842b00320c1400f917b01e6068406981ab0dc6020c2b0855b1f1a114c313846503a220a2232c0d3097e053c7968bcf0c1a2282041c08308ca391c460446581060c14439885303562694232444386de1a1c221880288cb020c1828873109a214c0d588030e8239344814461886e1062182cbe722fa020c00880230032206c347883310a611841b3830506120dec0ad8349029a221404a807116090c1604188531c8e23043478833034200442b080230ab622ec313860d18ba0c144574461810645f440d8853112a02e4008801f01961a3c42988330022008c0ad915c88a344a4883430582ba053c61f416586920dea049c6ad1df9020e04181650126207c0d085610ab6391c7328369104220743138a4a812705940498819060a391c41043059102203472788031029024e0b2838b08d6334c40f868f1026130c86087b50b763b3462e86f08107068421a852d0106391c04980d30a0a0c1474d8858860b024c0d0843506de1142049c52d0d1e391c0d0843510fa0c1443a860d0fc6141442185350f661efc3c78e7d0e4e024c0c388668127024c42e82e70c8619042d685e7210601b408780b5017243fc43284ef09e23e62182c60310ce130426c852d070e399443c85051086430473887b510de39ac28b90fb1d19061e343846083070c0c1c0408381063174411882f03060e2c2358cd30a6620f20c1c1a1086a317441787790f663774411882503563d9a041c1830986068421a852d0a0a14c40088c5d02ca006404b80830c52118c18281870e8e212a182c747113d061e0b487b71d421ed472687b31cfa053c5b88e751c8e2c944524083898610d429685050a621edc75087b30a3e0044011801f003205a48af80831096215423283a31f021e9c34388588307130c0d084350a5a0e1c1c484d50c06141429887b71d420c1442a814d02d2061c0c19119110d0c1626181a1086a14b418285050a621edc75087b31cfa391c62e838b08d6334c2868f4d22be215a286c4c31172216473888c4860b059429681a10022008c00f801901e6141462e81eb02ba143426a86030dce210c437814f060a2a6c35b46e781a62f62286c4c3086a14c43d98ddd0022008c0ae852d03d6006404b850d02ce3ce43f981ab10951436433884310de01cc286460388aa373a286c14f15fd11863068602860b21f40d085610ab6189c434887482cb391c29681a10a0a0594182892110b20dbc34384610d5a1b9c2608bd688c314b4282906710550c160b2852d0a0a391c0d0830508c21ba4453446183560dbc8388f110f2e3a0c26087b3114620d2182c165035614b42828e4722fa06842b0855b060a189c4d2855b0032290c461853502d61ed47788e4d1cd6033418082dd05b6084413b889d0f2a313473a81e3028e3d3a182cecb189a0c145f941658a5a1414723917d0342147c421887d0d0e0594286887508c211741888867074613042168ff915ca1ecc3d38bf302d22092286c60d1e2e20343dd80e10a5e2094595886682cb21f442181a1070e00442b080230ab621e42868f2702ca189c43a81630c1a055461f4c5d870e0044011815b18a7145c83b4c4d948621f4420814d21c23ac25f9c1e306960e025ebc84b09862cac4114bd39d9e1ed25c8cc91063a312a578ce5f0d89298667c8bcb051234c252ec28516f529666938d51050e3652529ce971ede2cda525c60d1b2d290e2168433114a11844614921885a10cc425846110a91736490912a8127024c2e6908293f70c8c648450d870e0044011801f003221bc79390728a0b1414429850f0a1a2132451cb2b070e227c79388a28a0b141c28248bd9f3e1bc2456c4d10a7b07a429e46b78d161ada0e8c4bd03a122ae6f79044906b3fe429a8829085610cc6e788348a0b1424282882a91433e3422988a091533e3440e446188c2373a453c38711723c9c462484d870e2132434c60d17e5213645e8f27115d20ae1c380110046007c00c80831e4e215a3aac3870022008c0ad8e968d2312fc65d43b984ae44d20d0c691002215940118553077222a40b1875510560d2c26981a10fd31a0c72447558d22229c1dc88a9109a14342688a291156392c4348e4713f61fa21dcc3b91c8e22b21dcc691077220ac453850509763e0c52143b9914e12ec0a8816906820ee20ebc1df03ad1a461c38f271156391c45686910eaa290e34788688d231a4445483871e4e22ac2658a428d230e1c00880231d2e1a440ad47558d5a39ec40687551099290e4158507070e0044011884d02b643644b449fb86de22b24ddcb8317220a2c5db46b5854e3fb22fcc1670d69) (ReplayFast.packedGroup 6 0x1c1628ff09c7f388474e89d69c6b0da471f8e9d1c6938fe744894a9c6b1e5c4cd4e2d817206ea710ce45130d385673289829b0f09dc7df835d0d661b6c8b78dbe9ac3082c16b434388aa0d0a578cfcf1e5d1ca63568af11cf5138679884e10e5134d67b6839299db3a5c1fb8dcc8cd314ac18a90f90cd23e92673c31519d9081e022820699bf2d1c67782311b212d0e1468b42999b18842134c97981e35141908d349377325c68e89bb0512339a621cc431ac233841928d7697032e04666829319bd310e6218ce9063e361a706c0530b263eb2700ce09205131de1e08c769bf32b146a84cd984822d12562cac51a4d2d162d190dc9673342416c4227844e33a466c8233164d089e6fc8b45044e2ce26fcc22d1ee1373e06b871d0ee1353e2a286129a4b349c8588d5088430e241c584210105344612a906495970d2435046af9596196233dc36919fd146628c86af0cf61b6a684c62101062ba236bc1ab02ce1b5c8bb4bf99a9e2f0c1428d24958b0a145e244ab958a2fe21ebc4ab07ad322e1588201007e04b263ccd13052234c25bfcccb18ca336256bcad716fd315e00a800902c505de074817696ff34246674b779d3e1a8a5b7c0a116ee2dbc6454b77814231e25b7c28318ad1bce5b786f318ae0a3c5bb4b6f988e43ac5b748b191622dfa683c03f20b63cec3504cf9829a30aa661c155029a261a5ccc2931a0d2d56600829316a92d5e6888b99052634ba461c8c3050a0a3460b48c396ae0a1c5b148bb918622ea65fcb531d193196141828719f12e96141828f17352e366e78cd896ff2e945bf8295197d2dfe5bf828b17192ff666c8d130516338a56bd07d19860a1c6734ac597ee0a1c5fe4ab5956a2b145484ac7a28e31945ff4ac5958a0a44568831715ad2b16563831715892ad682e8df9156a0a4c5574df9862e0a54568431d9bf23804607831d1a6938061918317181937e66678fff17f137c600d800d0195373e68982891751372e6ac8dc9852a2ea2005c00b1fb937165c48cd9050a332a6e1c11d01951bae3758dc3064a0c9c5ff4dc398560ca46744db98b021c0a6bfc0ed1009356e2c58f869aab335c68f8283050e0a146748d851cb62eea6a6c2411009350e1458c169a1341ec6844bf7981230041488bf6873f011c1cf4d1b8c423e2a687c2e11fce0a441478bca99c732cc1ba8d5899b70d547154cd5801a38ba663c35d1f420d8a662c7ff19771cec0dd4ca58a2e132c746454b8ae2152a1a1caa90b920d0a650c31121a11c6e05c8ebc81b3036437b871a974b22c466a8d0f05122e9264dcfcf0401313e5da8ce10512346a621c317063633ea199cc43189e0ccc6244c9793760a3414a8cc29923129c2f08e9e954b03b41868aa50d4d32361a48f4b0d41321e2878eec990b0dcc6474c838c56410a640c573006a0e3a63fc62b1e1d31ee2b782311b4d31de11285aa914b029410c8289114916ae01485aa98eb02845bb8c790512315a639c517145d31c62c082510b9d289610c8a248c47020c31186268567161c159870298df142489e81ba987f30fc6524077813a01dc5a34c6d80123c7a3c6c43f0f193196674831919c11e3628785350f1a1ed25cbd16b172d318e0058f0a98bf13143f64c4d82d239ba61fcd7f06e636225d3c4a3174e3922618c4bf12063a9439b4bd9823a0dfa5ebc14709911f1628487c497a30b1c6934bcf8d1613447598ba78afa1a9a5d1c3331ac92e7e16a8d028f1b143c35584ef1c9a39ac0df878d0d852e5e6fd858b1e812e1e15b8f85075d2e0e0af8f6a96fb1b447814b739c020bb25b6c9bd06de26525b4c21f20512d9610f84cf20512d663e685b296570a14052840f04d92c263c287d90f9e40242da4afda16e16d2572c70b1dcd2a6e08c909c949715bc10d85930b69290e31a82ec944f15ec32885ce93f716744fd45b1832a16c24fdc46d08d615ec7be496980a203f403e4921a01216ca0ecc04303b122a636888a882c306440b0449b8936426a3ccc0ff0f311ec607d87b0923f165c81890e70c25231614082870e062d52461d0d3173e0a1468e48bba1a6350a458c8b1051e0a4c1428cc6916322bc5c38283172d22be143829116f922a62c18492914f247c7c88bfb064a30c2452c5d5207a37c413948a38052041403e47b180aa1ec23ccc85d077e379c3cc84408f63028c3d848a1877a1d5244fcba7174522766e48536910f2db4662410d85ca0432442c02f227521f62848ef090eb1314770475580721d52434c029207d053e262814e90cf078c8b2485d8ae6455a2f6c5750bd9215e1478d4c872715e41c94855850e40ea428c2a31c19049e2eb8126909b097c82b484b855241e2420c2b51fe920d628b8df8905f020c72c482b886e3cfa414c3691f4d209685f90bc8873130421c48238092056a1c9c039072520863728a270835207e34685a32039207622a8e76902b06ac866480d82d6072a3f9c03b1ec51f8e01d80ad20d11d267f687488eab15e47d981fe8e8f15d46d346f385220a4c5b446e7863a0c8467d439d8a2e0e7235bcd551ab5190e73484628c83339c1498b828c4b0ccc66d46038a9e46222adcfe917fd148e5ad8b6506362d6228fc57520291436254850289630c744fd4465811e3d1a1efc62501e21bca1a1c4b107bd0c1625d8e5283a3058c01281730fe10686284896882bb))) (q (ReplayFast.packedGroup 6 0x104c48f4a138c723642504cee514a50cc62a98565066127fe27387d482930e241c5814893eb374c0d3856893d3385c4e949e59a122792436c27710d9275e0ac839c90df0d747d183628bcb145c2f2886f16a527560a38eea8e3703c438d842293a711a441a85170ddb374c37647f988aa1fe24e4c68d1d3e374c78049c1992237542d284b6876328bc35e8dd31d3e0ec24d3c1b11f81266e2118082930f07d40fb82d6930b115c88849838bb618124c0c6ad0d21037604180dc84f309e434543319a120e2c19880828b7316e47d5808092ef055433a8976919f233c3568abc92ef45d40dd496f8d0e3ca24b1c51b1eb9036627384e9035e06b47a180d892af02e466287948b5f05542d7494b836a294249cc0f102e122e676588f8916f0b14693457f8afe173a45ac6a31c3a1a9a459c1f503e609822d7c675190d0f262d783c890df1804815486da1be422a3e3c19919451a2e15c82070579182e15c90af057904562c881148bf728b436044dd89ba43322f9c3670be113f61a590008833024477c440b868a17ea1f5c3131ac20ce20e6c6a10d121a0a03bc40b1d6e102c7c68076829f13f427f8f9880ef102c0f486f103ce01dc0e6845307d6106470a89d3029e298a1f5c36907d5106620581cd08a639140f486f103ce106449c89d7138213140398f111fa5106620581e7039a114c0f486f1035617cc710896f17e236bc21e841912ed17ce1b4860a829f2fc40a6814f14dd0fae0af83eb1f5217ca0e6c40b03d21bc40f3851300ee073449c83eb13a6275472384d108a62fc477d89d71382272421586ad0c1a034c2fc83d9185a20820e6c40b03c207345098a7f1c8e1a2a0e6c40b03c2079c2898077039a17cc50a8e4708a62fc477d8a1713fe2824215873f8d5a138626283a30c1a1a1c27041cd8816079c0e6873f0356391c2298ecb18be299a0e6c1e90de207842898e4717e23bec5418e0b14e210ac0e6473f9c8e3b2c4c3468b9d962a022aec59d0d4d102e03b89d1081615747228a7d06d21a3c7448a108abb1a3c5088a7b1c8e3b2c53e45418c1a1cfa205c0771302274404b855d03be1bc403b89d10816399453d850f13021a2c53e86ad02be05342a08c330cda0d9c3618a4f0ffe02e465d468b9f02102a2aec077081639944e88a11035629ec7c089a514f9102e03b8a791c8e29f420580771302182c4e8440b930227441b4836706ea29ec0af8a4f0d5a05343ca8c1b0ffe0b9439d86f10faa077c0d58a10873f197c202839f0815025e0af8f9a802f1344837868b179e005c2ae81f5001e07cc35385cf012e098239fc79521761b1a37ec50f0f2a28b4866460b82be3ea22f9c98103c2252a1f5c9d103c2266a067c5090e7d01de03b80cf07d61a3c4cd43eb9c8e275c1b7886b0de239cc78889c90f660f8c7f189c107d637044e980cd087e3bf426e85348b6f17bc8ad443985163562067c0cf00ed054e303908a829310a404140d184ee393473581c10d8a02d484840cf9c8e17cc2db8a831c8e182c540868f142e06ac0b588b3116e0d2c28484390de210fc78d887d0f6a033c0688e4d037e070440a814902a603e452a86fd06ce09dc17b876516a2342a21cc68f142e14240f183012002310452a87c7087229cc78d47c783c606ac3d987b51bba393473581c9037e070486580cd016a0c9c19488671916312a305ce470d1e285c45a88b909b20d2c2848303136a21ac1b386f114aa20544ab8e4d146e1ed42e58f1b08562a922ffc0ef1dba0b6a2dbc5b70be60d2c34785090bfe28544368a130d0e1ab443786f1087e3c6c3d987b51cfa39ac78b87951c861b14305862f13ea19cc33787c706ce09dc17b8d0a90df1a3c35681e3188227d43ca87f50ffe39f43dd8b250872282475589fe8bff16dc2f985fe90d70c045f945ff8a121a1c7c18ecb1e52130453f86070c1a29947af8a708b6f17cc26c834b0d1e17fc50a886b10de0c0c4da8bf306ce1bc44fa895713d203b42e5866d154a43c421585b70ffd255e19f82e31a8d17fe2f9834b0a120c0c4da8bf306ce1bc40d58ecb1e220ebc39990cc8be7391c1a5868f0a361acc1b487350cf617fc33b85f312c6255c45c88b51b6a3a7c80e8d7d0b820cfc51b49638be621ac4378db51d3e40746be85c1067e27a24abc3691d1117d62fa8279057917f62fe8658917b031475f4875978a45440c4482d81e210a438dc4b31e190d0e86684e90f2901de71a80770e3627540b48341098643043d987b71cfa3a847238f0713ae01b434387970d5a1b944cd8607036a3e7c378839b10ea269c4e083491ebe0d0c4e4860d13a51c6e74e80768a832fd4619837306ce1a846bf86ea80ef38d449c898500ee391c4c340778a121a1c356807713063b2c4a581b50a820d9c4b18ffb1c7a22f22a0c1b50d5a1a1c4168f9f0de210fc71e8f1b1c863fec36287b30ce619bc4b18e7d05ee09dc78b860b0c5e1f1c68540778d0e3b2c4a581b500ee0d9c4b186ad0a120c0c7cf86f11c7a1b142f38d1b103a25dc4b784351fc61ecc3df8e7d0e4e1b9438d86070a82255a71ec6ad0fea1ffc73e87bb0dca3c6c7f18607086a38f203bcca303be1bc44da8303069235444ab82e312c617f440e80769c7b25bc7af89769c6b391471f8e3506d21acc0da836121f20d8c295851b06d61cd433d86771c5e37cc7158e3d0362) (q (ReplayFast.packedGroup 6 0x17ec172866d05323a4424181fb032229a451e843d0c8a16b45bc427585020824553827519de2b8c5e28d7d14fa0c947424275850208241ba8dd304ea032c0568abf14f909d65c48bbb17520c9414886c081a32dac068420b9be23f5a0c0c1ab01a6043439087230fd6393426d90cc81a303444c9814586d20512068c4d1030206ac28780d100ee330c33a81c30e6e1e84285845312e9060605c827481a31344140851101a219b459b8fc31dca0bd2068c45b07ce236c2fd899080d301a450e868f131901a65b58be712a5019603480650302034410542f59cc23f1c621420b82ce06ac0e38a5b03e2053410587d500ee1ccc39b851108b6377475089191dee2dc4526844d1489060603482f503010b9e1b38fcc830301a4032817b03020b9c544806900ca06ac3ea87331bba3bdc066877502ce0bdc1a087ed06ce123c13b83eb06b906060d58181186201da0c0c14d0a22131c0bd836704ee0602068c14d06d50196068806514b601a4765836b075e055486d807680cb0344034806506ce0bdc13b835d062625bc0a9833a860f22e4493406586ce26341a5900100ca01dc0b58367035624a448187331bba072479c80cd14ea361c5448f651b8229a2032c34b06ce40041a588c1117e0d9c0e383a51da628f41838064874b0d2c2f9436b83560db478887331ce903461b580d086db0dbc87b436b8d7e0dac0f840d180d2034417a83619d960eba17ac36f06ce3622068c06916d613444b580d104eb14f446d40d189c2264c6e6842b08a62fc44ba897f074625fc28781ab02d63ce43a0874506ce1e4c39284e505ee0342113c4610c1a3ce441584970f26202c78b406f812204b2034c06900de09d417a822713ed0bd6034806f029a05ec3598369036a0d842fe8c330a3236a213ac6bf03e2089e1b6809782f60512037c069012e05ec0a6806f075e286c113834914760d9c0da8f9f04ee249c66381b300e200347d881b115362c12113c14d093101be034814d012e05ec03789f7143a1ab4348807709960d9c13b8fbf03030d747e18b1b1865022e6368e7e80df022c1d2806f22fa244a037c1b511222254449888f0d5a1a4403b850f029a0d043438227097e0d24397807103021cac3968e7d1cd6321c37286c50cde1744037854b14ae09d43088a48844f05340bd822706e60d241b88fb117ea1cbc51f815b007a42e2113c341036a03d444888950d5a1a4403b852b029a05ec290806f14ae060c6158c6d0b2a089a037c893111e01bc17a8a41122229222cac4cb08d22a9c07686810cf22c6c23f89f4844f1cbc51f8ff7044d14861ba8c9e893306d41b38341093112fe1a08d7c874b05340da83a48933425461343ad86ee328a1d2c367212a30ca045ca5b011645f4494408b8a560d9c0da88c1117e05341a08a2900ee11a426588350a2e022c24183950cda19e464386ed0e5a16fc51683ac811703d40bd8a6900e6022a04bc09709a20e941d784990a7a23f224cc45301ea05340bd849914090e9604b84bf0d5a1a4403b845b074a3e3447d852108a623ca290c6ad0d2201dc22d8dcd08561cfc5f888f4874b3e3429089f908a62fc44f883a513e5148622986ad0d2201dc22d814d02f60d9c045807300e2279c1838164897f05ec4fe84bf09c30d9c2fe44bf829a05ec22d88ff08a6281c24cc07306ce022a04bc17b03c2395404b4415885e13821d2c3a307490bd634386ad086e183459282f510121234752406f8d0e05a4290814d098a2dc43f6872b0e5a1b8427181ad035e39f47268c8709323c5c03781ba874b10f40a6860d05ea125c5b8872b0e5a1e3c72689ff08290bd63568f310dca139c767880680df16541d2866f0ce602dc037420b897e39c2045cc3301162d1a034c06905ea16941b5820a8b4b0b9c4b242f58d7e07c426982e786da051686d85fc80d301a40a2896504171a3c4fb414580d22dac5f3894480d30b9c17b836721c6082c4a68a1b10e628741a586ad0d0e40042f88a1900ca284478e85af097a201c50086e5164a181c7af8a0a80cb09dc4eb806502de05cc70b8cc680cb275c26c827706ba43e47df9055028a06cc6d48e170d1212dc032806905ad05164eb883509b243e40d18e91099238bc00a801b028a02641d889c101e60bd2105c27706ce0d7487c8fbf20aa438c0a782f7036a1a3c4a5866921ae20cc4c586bd0d7605d410580771ed2245c34185830571082e2658fc30d02240474f85a9096e169484541538416054a4a1cf9701e23f2a22fc6751d510b9e17382f706ce079c1bf42e784ee0bdc0a783671f7e0d745418dd922f63bec1bd8d5111920d244a182e7129e117c4a38ed71da12a0e0f08fb10cd12a061dc8b468bfb2e0c03b42fb85f617f253fcd4108e63512130c7f3015224341304a7d8a2e3cda53dc6ad0f2917ee2f485fb1029184e2cb861294f31af48614a7381e23332538c56b190529be1b88c8494cf0a2c7184799805e1e62457c293115d29960898f628e9328fc3a44a638c62410252ac22522610cc61c4833094a700b463d47f382221fca528c4b5174d2176017885c90af15bc42b49d7899a275a527c029224d1e462ac8790924719fc4914a37844a2c3a044c387011111ee2c5847a945f15bc65349158b2231fa2fcc4310bf1205628788148eb324546ae80fd0eb128b60368180942f374c57490c4942b) (ReplayFast.packedGroup 6 0x36448248d02887b2cac3874417823a328a1f5c8b717bd0f3e1e78d8c87cf1a646be43b18d2e019a1d2c2d317bd09be47589c300e624f205dc0a301ee02ea136cdff081e2d44136826f17be00142a385d5041a2e7c6cb439d8f822d1a187c24f04a20c3a1b6cee51b19015e2cd805704190d7e8238b468677402c681430f87ba364214cc21f042a08746c88a8119dd0a5e0ff8cee84eb0b2c681420b848a340a0fec2cb042d07566f7903682bb18e42b5918c829b15442af8604825312ac5fb82831a85025e7dd8409080a13e467b406980ca034404b806881df056c24a90a280cb034456f8ae300d205ec0328281029a30cc0af80ef0252132c1808d5102ba33bc7f882910086365428b8835092a260a094c0ef01ea0194034817b01a20534619815f0c520c446a884cb02ba33bc7f881fd0522365428b845d08020fcc6c78ca31b1a04a41af8b4682bb057c1408ee51ede0124746815b092a13bc85140ef80ca01a40bd80d1029a30cc0ae8c6302be0a0478a8bc5017220d43818cef01de3fc20aecc6302be0a0472a8dcd141233bc22d8f151fe22f141bb8295051235f46ca8d27064a19541f685dd02ba36620c0c043007a3282074c34f19ad036e2c2898281a301a4068834101b50346034817b01a2057c0a6837317e9036e034817b01a2057c67c40d180d20d0406884cb00ca11a4034814d02f603a41b983491f3631b47b98c6d06e630fc06d8aab028242ac89b40e9829a0a04615818119d203a42908d46830336e47b786a081d32b64148828f050636145dd8d1f06ae336a068c06906820194034817b029a03447d880db193d034614081df06e60dd40688c2b1a8e0a3c41a870319d1036e5fa8a6f1046056c62d8043051e2dea068cc2b1776318c78a406980d221ac068406981a20604034806501b617f414084cb21b6262c28780e90416256428b81fb193633ba06dc0d1030201a403283691316143c07485e70bd2082c4c48311103a036c03b8ec71e39036e4ac81fb106220cc14084cb0e9207541b98fe719e2031c1b780db129903a639480e88417179c2f4898908ba0c3a0eac4cb050225643a4851481d345f44a640d180ca03a4068828121b601dc0aa83690d6630cc28d87350dbe19dc6d48dd081df07ec17e890481a303a40c0806900ca03bc068892681df03bc0d5820a81df03a40c080ef0d1e23e2077c27501d20604034806501721ab4287834b01de01dc0aa845f1e3a1fd43ff848f097a39f439d86e50386181c0d481d514023d7c5058183164a2862077c8350a2e275c23480b90d5a0d2c26c868f10e221cc343833b0fea1ff473e87690dca181c0c18a190bd20b945928299052e282c0fd826b0a4e03bc4f58e1705fa0ec40b785fe86770a0428b82f506963aa43368eeb1c76310c0ab918a81a31a3c0688a1a860f07ec1718c4684eb01a40c080e903ba0c1c0328069030203a4068827485eb13347728b53162109d60ee88f9143602e44bb807703ba23e450d86ad050202e42348517106a275c104834b09b221cc4388275143217a437e89570f2a06a40a387f509923bac5638e7d140238bc592843d02de282c57383b084eb23e450d88350a1e02e4439887104ea2a9c3ff873b0376051c7758679142d03a60c088d500d20194068818111aa253417a80e9028a262a074c06501720604034850f0d5a03a403b81551e3a117c33a84b9091a123c76387f50ffe1e3c73e873b0f461b940e184791d323ee430384e7071a12cc0668f5f12f22c9420b89890856291a074c06501720604034851709961ab4287883110663ec47dc8fc1019a19b43438ea90fea1ffc3c78e7d0e761b94303894301d225e41ce8041164a051c4c481c30ff2139c782897085eb060403288d5017201a40a2898b05ea25dc03b42f58302253441a851708d214ac418883311aa01947e289c905ea262c1408989130617a41728ce31b290bd62658181129a14ac03288d501720a0418182f505c625641a4910e85eb2ea46a88df114fa3ccc7c3837306a6056c563420b934a01a20c0c06900ca0bd41058b6b09a23e342298bf10a7a209419d8ecb11b206044be433b89a214f47c680d111ad082e10582f589a60512105cb6b041601dc26884531d6e3e3429e81e105ea25444a781550d5a255a17ac8cf11b1096678e89508417144422d8e551df6078421584471f1a2544464894f12921ab42a040d183563c441b6873309b902460a08fd680d30194140806901a226341a5809105ea436c105836907060c2c51e82592101082e03b8155050224a405c8bf504162dea17ac34b118222fc032828103c60da449480b9178a37c417a80771fae3daa17ac835124502461a584d900ca2a2428782f5067601dc0aa867507ce24a41d28a8722121ffc3d184790a160e34534809108ae38da1f3c6750bf6060c543433b90d60cea1d2c34b21250dae06287f102de05cc45e433b88d20bd4544834b09b2230445f8065050224a405c88150e721da441a851713ae0cec54385e90bf60b9414c8325193d0cee5538b7b1556032c6e98daa85eb2a24287834b09b206ac03281e31252205439b873d0f42200417a807702aa19d48848f6508f22a1c534838d1552172422a8dda85eb2a2403281e31252205439e88010e721f9c3b480b90a1e0d2c26c88c1117e0a0441a851713ae082413a8a870bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b46c8863904561d1c3a987010f5e2482036ccef007236546a882910aea16b403f8d03042a1d1c3aa8d350e961d4c25e8dff0e02453c6cb806d0a16349a036c42b00da2b7457082d317be40bc02b8599078e1e2c3d383351b1101fe02e824b0a2901e66a88b47038a01fc103828100f2363c08483db178a2b142168d91046e0f0c2178bdf059e16ac681442f8052028c89990b3017910b65a38d51038a01fc103828100f2363c1ed8bc500522b140848d4d1a06014c10e84411b2e191c09382d317be04bc05180bd0e261c3c38487191146035c217842d1dfe2492220c21d07cf042431a866887b7042420088411b1a084c1df83db1b2218f463343db805e084c68882411afa340c029807d0e0e1e041c785771b320cb46f98d6480f30a042c381f307ea0ff46c68bc5158a00bc08185dd00f2365c32482d317be014405180bd0e261c3c6f3871907fe36442ce80d70822188a03cc5dd07fa2f1408183f51b1a00bc1fc84611b2219447478d4d1a06014c10e90e50eb61c2c03c86b30db63dbc619817d07cd081e03f81c5168e35441038d8f02120f6c5e2802901861c4c38786fb0e12103c220848d1b2208dc1e188a3098e12e2246c1c500fe35445a3820707b62f140148d8f0212030c38986fb0e1e103c220848d1a4e400c2a384e11a06014c10e820c89c3191c2ce85d70b0e07cc16a82411c3212fe6e08622891b01fc0e28d51168e081c1ed8bc50052363c08480c30e261bec387840f0882191c38c82a305a621445ef812f05a21afc02880a31a0607c410e8913098e10b406b4441978a2d1c6a88d9721ca340c2468d971aa22d1c6c7810905460b3c5ef812f084a104c48743db968e081c6c7810908020ad44208d8d077e11041ed89b0888300bc10982411a06014c03e87050e0e37fc3c0838f0a860832103c3f507fa36345e2802f0206030c389870f0e2a1bec6f3840f0ee20ffc6c882071a06014c10e90e51b2e110469390030a8e0832103c3fd178a0fd46c685a30482289c1db838f0a8a400c5948d2680ff07145a38d511b2a01fc5e282930052040c06187170e021c3c38986fb0e2a1dc420788971a4e0a4c1038d970883040c1688d03043a0ba2103d14f21ca29c42b985711a0636446c68d9904820134847407f9b2a07145a38d5100fe0a0452c85e11b1e081c1688d03088236443e0902114a911066c484bf1a05081e5a385e11b1e042431d8d97040e379410986911b2215ac1e184e10f921f3c6ff879b21ca11042d24691842604241208d030cd3382487245e1968e0fdc6c682071b2e0b446818d8917ca364425fcd11065f0cbc6be42079b1a15cc5a391931b2208dc0e9c3dd07fe42dc270407f9b2a354403f8d8f0c76074c4dc865f232607120e9cd51168e01fc6c781091b2a18ec0e280c9054223ac693865b0cbe074c5ef8a3110a9074e0e28b471aa20b54681821d03a501fe6ca81c5168e35441fb8d8d0ae601fc8c98d910c7208dc1ee8b0907fd01fe1fb8d8d0ae607145a38d510542349c2e9807f1b2218e43cf83fe80ff07140648d51168e12fc6cb83f71b1a0fec03f85e10426081a2f0c1c503a7237c0bdc25506f501fe2ce864d038a16045a3802f0ae607cc6a88adf15c603f46518bdf05aa107c6818053043a19a41db8453071e1e1c386807f02f607ac0e985e10c4519a66a881c5168e03f45ef82d51a06167432685810b9e195612a8d7d0bff0cbc6c4450ba2aa1d2a25fc3f71b1a15cc8a787d30fae37fc2078de721ca0ffc6818d91048241941508d2710aa33645ef41c5968e3544677802d045217fc2858bc51fe207140818d8d01860fd4389870f0e2a363c3a786fb081e1dc480a85430a8a19546cb84bf05a60b445ef902f1a0519560818a428a1735446778229005a0ff42008d8f1b1a04242bc83bf0eaa0e3c69287870e1a25a403e8bdf00a6142a2ffcd511b2a33bc2ba8291168e00b411487470ea61c048a78d970e9a1db42ff8645a0722f7a2ffccef1aa20a445a38229005a1d1c3a5840f05a61ef469345fb94c6125a2dfc7130e9e1132230c63308c116a604e809900ba340c11185a888f3193423c45af85aa2f7a2d2c45f1a0508be2b78d8f17be365c31884130baa36dc3ef87cd0b4a084c11791510b531f1c6be45a58b22247c2da8d03076e090c8a9459b8c7a38022cac56f0b26292c3e487cb1bfe1d3410680011b4d152e81b80031b4d1506757874b1bfe103c3bb8e331a062f7c125884e8a7b28545ef4521968e36341ee8519805e15b44b48fab206900de1c780371865145601d8121209d14462c985b50f5e1d72285c2cf1a05139610c82c31a051386315903289a70b2c6cb44c7805202ec8598968806302942e98c330bd600c46f644bfa006349a255c3b70ae6320414984ab0f0a134c26380f90fb2363c0528bdf097e349a26ec58705562c8226dcd97074a349a269c035020e3de406144c7806a33ac1c744bf87a60b4c6c88a711b2d12e60298b9f17bd12ae01a8293190237a4061449985a6365a24bc2c917bd046e08d8098891f0ef41c7448d9a4e029481b444d99de07fc42b844c88f3167412b8ec4838b2f140148d51020633bc7f882290af207140614461846e040c8078d2700520f042b690351c1a1f3c681870b2266117e1678bde88b70b345ef4455818637ac8a643eb814a028c1f5444d842a) (q (ReplayFast.packedGroup 6 0x30ca02cc25d19de15d42e88adf15c6047c05f8d2700fe340c2cb805917be38cc7098767042e1c04426914d1b1e0f4c28a8139013901662ba8059109e14541db83d11b1e36348a680390f060e3a03fc2c900fe2f7c6c78e330d9a453205fc25d19de15d42e8829d0e5e0b141618bdf1a06085c2cb80bf1b1e18b48a6841303161f4a05fc11f04ba0f4c1a5809c812b33bc2ba8d97000600b405f8bc5012a340c164807917be349c82680ba817f15d46cb80030186349c05f857505922f7c71987630ece1d3c6f387010a3e45342f6822d1b1e35f41fb8d8d072619d434c8d98818715d403c80bf9a06025610c8b7480f30b0c001cd5100f2000c04a8d8f040e030c01f8587042a364431e80bf05020814109823f1a0600046c68401178a2b1408382d31c022f7a000c5930c7a15b41de8000817f354404a8d8f042a364431e80c3040e000c03c824b178a041c12f8d27014a02fc38a877105da084c10f8d0300ba414212fc587007e0a8c169820517be08fc19d424b9aa218f420088411b1a084c11f856d077a340c2c980018b6a1f243e58dff0f020834000838e842b12f4061c207012a363c0018d5119de030c6c8863d042a3fc469282d105a610046818bdf1b1a0ef4517421599de35440618d91045602546c783350005030e6778003040e175c04a857b0b3a191c06182811fe2349409382d307e6100c0fb86b30c461b6c21183890cf9030e6a880790006081c1258d03042a02546c7825f1a4e0ad45e28033020e030c389870f0e9e103c6d3854520350ad66a8824b1a0608542008d8d0eaa0edc0ea8e188497191c2ce857b0bae07d41258e1905aa12fa12fc207000601e40fb86470b3a15ec2eb82d30c460dec6e0825f1c31081e04a8d8f000601e41038281056a00fc84b42b58502365c6a88cef1fe210046c680390af20ad46c8822b077a0e3c85b9034856b41243f982dc840f02546c78d511b2e18d40018079040e0ad46c8842d1a4e17541e3840110823634109823f077a15b42888d02885b02546cb8207056a19740018d8f1aa218d415189b8856b02546c7800300f235446b1905b1a4e0ad41e3c5d5178a400c08380a5078e1d92103c0951b1e000c6a88cef040e36441158335891a2f1420082a591423632103ccef012a363c6a88d970c6a000c03c83351a0608541528bc50802081c6c68d270eaa0edc2a042a58066041c5b980c2840f0a9439781d584be0dea054d031099e02f204ac079012a000c2c3803f01520a0410282531afa08fc2ff8d028153000c1fe8bc507ea363401a8d510152349c052843d018102a603c80950152365c23c8d910006161c01f83fd178a0fd46c680351aa20a8c169820517be08fc70f8b651a0502a600180950b0e01e401f83fd178a0fd46c680350152349c15182050243094c1bd40a9814a0754060409580060ff45e283f51b1a01e46a88ff10b7e02546cb800307fa3fc45e283f51b1a00d46a88e1f01822f7c0528206812b000c1fe8ff119de2f141fa8d8d006a01e46a8844d0e961d446ff87151c3e03045ef8005014a349c1678d03042a40b2001cd511b2a131c6c886390ad602546c780a9178a0a4c08380031b2e0484681821f0b26402c22041198232328a001c56b14e211543ec8003078f1c5405f40a9812a363c6ca84c71b2215ac6a8863901520484681821f0b260f1c52c82d317be040470043c788c21102103c2d31a4d04866ca8d5105aa2f7c1688d2714b210b2054c4c7012a197c6c78d511b2a364431c80791b2e1744054828114b20484681821f142a07163f98bde8243365c6c782cf040d02a66ca8d970ba2025421084c70cbe363c6a88d910c7201e40e2803f03e60f1c53880a9022201643e98701004a1eb43b981211a06087c309891508620bb2090c059007e2b7c571823f0132427426b816f215502566ca84c71b2215ac6a88639038a01e401b8bc5052604846cb80951a06087c2c984251a4e0b4c5ef84ab81f2402a090cd9500f207142638037178a04846a882931b2218e453887d90e021c543b984ab1a06087c17544ab807e017411f811b01322f7c07a80a3017d048603c8d5109560f3a01bcd951b220fdc01b84db0ad6354431c80951a06087c2c984251a4e0a841bd82530e5d025602e823f20a100de6c68d951b2235446cb80371a06136c10f85910ad618e45388b590fad00de090803f1b2a354402e823f013202541db803709b70a043f18a58806f15ac48a8a71046a1f5c6be8de7032a00da263c1c5097b0ee403c44b9a29e15c46cc411b80b2046a23cc3d308f1123608380331c82215a220cbdf05a6349c212c5d30f3a1d720e2cd951aa207146c7863b19de0a442ba84251a0608542208d9708c22f7c1698d270ba617ac3e987d7081e1d3c82280030e8d118631d81011bea0bb47019008888308541488575229a1f4c3eb8dff0e9e40b40008746884b36546a881c51b1e18ec67782910aea109416a82d117be349c216c5d31bc22152212cd951aa207146c7863b19de0a4432d83c7059e0ae44dc43c79b2e363c103cbdf084a104c4e541c59b2a354467781c5178a081c68183351b2218e411590130ba2174c6cb82d11a4d081e0198d51052215d410a87470e961d443a9840f0e2a1c0444b8206866b412403c42079c3e453c26d41c59b2a354467782910aea01e41fb8d8d0072) (ReplayFast.packedGroup 6 0x9d203fc003007a365405f8d91026e01fc5e24137826e33bc02282a9031604dc67782c71a4e174c0a58b470596340c2c982a90596340c1638d27188a2f7c0538b171bbd052e09b8cef05520b2c68181ed0296363a0f6c3f702c32f946c6414b94aa1f2c3c083ff06d904de1658d0304360b2c6818593058e349c14585d31c26116a05fcd95007a000c327859d00b2340c03c8bc5029631c409b8003007a0b1c693828d014a00a405f414b800600f402c8d0300f22f146ca8cef052a04e47538d268273000c163803c826f2d1c23c83d108110306052828d018103ee1db8de70e1232044518d8d079a363a03fc29511a61d4438a809517a101e62ce864f1b2a212c67782c71a4e174c145807f042607f410c8b47059a2f7c02a80a704e21d8c07d80791b1903ee01c813880ff212c67782c71a4e0a2c2ce864f059a2f7c8b4874b0a3e07fc5a38d8d04ba01e61e8857e80b300f41658002807b000c6cb8059007a13745a380791b2201fc681822501862f141f5802917ca40f46c6875707ea1c446c781050179030e2c88b4707fa10046c78d8d07ba18c42b68afd07fd01fe03c8d910006016401e84dd168e0aac11d88411bca2f146c683dd07d615b480b80f7092d01e60018059007a0aac48d403d80b2365c0018cef00fe030c6c880791a0600f45ef82c51a4e0a245e283fd080208bc6c78d8d0f0a18c41de87cf149500f667780c31b2201e4681821b03da01646cb800300aa40c43ab87110f0208bc5e283eb0066085405e80fb1b1e328c1fa8d8d070a0e4c37b8471026e052c619803d02c108be2b783fd0802363c6c68039091d01e66cb80c31b2233bc2b7807f00b2000c03c8d2705122f141fe84011b1e363401c83bd071e1dfc3d685fa842b36445a38cdf01ee10bc1e183dd07ea363a061c07f19de030c02c8d9700060854681822f1a4e0a245e283fd0802363c6c6824b040f081c5a3424b8af200e410c8053077e449c816422f8006016467780c300fe085468186531b2e17741628e8f17be01541178bc507d600cc12580bd0e261c3c37d87192062035c10b82190822104c5a38d8f02560f4c34e83770c85092e56f8ae301ee03ec5a38d8f194609741e98a271dae066c0c6859f06ee3ae2117c0591a062b7c57186b31b1238ac1ac8ba2842b15ec3298d9705921fdc5ef83b70586349c14480a7178a0ff42008d8f1b1a104c01c8579071e1dfc38c80bb03a741245a340bb80a203fc06b407f99de016405d8d910ade074c693807f1a06086c10a8bc5012a3e54808421587fa10041528d8e80ff01641058b471b2e1754061800300fe0ff4164803b023e08bc065420b94a61d4438a8785012a0ffc0ca41d399de02ec6c8856f00b2365c00182c517be01e4681821b20621d5c3a681ff202206566c68401178902ee67780c300b2365c00180bb1a4e17540ca81d31a0608645a3820700ff2f141f5807e840f311416f41d380b215ec00186531b2e0b243fb8bdf076e38cc3b187651bce1c5404a8bc50802363401c8579071d06566938d970e5e09741228b471a06229481e8bc50eae10043a681ff1b1902ee001805919de030c6cb82c517be02ec161825d1a061cbc02a821722962f141f5803301821c4c3878719027236341fa8d8f082603ec06b41399bce07b41c283930df211c409b814b0b6230ca05dccef0186000c1628bdf1b2e2d1c0168139178a02ec38986fb09ca1cbc818820a8273000c02c82c517be01441fe840100f2363c6c68d0301fe0efc51240c380b2365c0018281055e0a7c5e28d2707d6175403fcd7b012901660018d9500b20a0403f80c31a4e0a2c7f08cee81870a047f08d9519de0a548a58bc4815301542ba85d1205a1d5c0548d8d032a0fdc3168d8e81531e042cb81ed070a0e4c3d484710ce2198430c8d9880ff01641408d971b2a000c5a380c30152349c1468bc5008a212c6c8856b0c5604e403f818b8426080209cc84b1b2237941fb823b1b1e340c1e18a3681532d1c6ca85d100060b0c681818b1b2215ac315822500fe06545e2802902722f7c07b80a30151062e48d800281872d1c02c8d971b2a17440018cef0aea0a541458bc51a4e030c681821903163644315807f032b0fdc162853d1b1d062e6cb85970432365402c828b1a4e0a545e285d102722f7c8188757031636341fb8d8f0c5a28520c5c7811b2a0a545e2857503da17441c2879907261ea46c784710ce219841fd8d990cf6186209cc2c50005030e6ca805919de0a2c03c8d2680ff2d1c0e98d8c80b3365c6ca800300b2364453887d30fae103c6f3807f01862d1c09c8d271c6640dc5ef80a5178a0aa43f94139849e226414d858b0b1a36646c68731147e30ca061c07f1b2e29c43ec87150fae379c3e98dff07fe363406187c11a05030e001823b0586379469382a9178a029401480c080ff365c53887d3081e37fc0018cef00fe349c7198bdf0592340c10d8776812b00cc711407f94e21f5c3a78cef14a62d1c3e98dff000601e4681821b11a640c45e28bdf053a1fca02ccd9500b22a04001884b178a00a406182510536201202ccd951b2e000c6778095168e01645e2803300fe030e72e8d26817f22ac060407f99de000c6cb8d95012a2d1c02c8bc5006609741618d03058a2f7c05187b10182363c389812b07a61d3c04e88d3042e1a640ca8d990652))) (q (ReplayFast.packedGroup 6 0x2002c11b14b235446818d950002084c0028d910c72046410a81c5168d001608d8a591a4e35446818d950002001431d8d8f07ee36340ae8bdf022e0d24130415d94b2349c109810722d22d1c3a58257052d00162e9821305d61dbc3b5876d0df6103c3c48273000a4024106411b85fa000202cc4ab17be2d1c02c8498823336546a8863914b207b2083cd511b2a349c52c85d301f501b617480fd00da2d1a04ac29104161262040c21301021954677408185220bac3b7876d0df61e24804902e80f302b4150890c80bf0f0463340378e321c12000c0791b2a340c6a8805f0102364431c821f012a057401f80010e5e00dc5e282bd020e12ac5ef82d30236365c1db8914820f354410f8bc51b2a18e46c781072016241c08c8bde806f35446c8821f0e5e365431c809502ba15ac01b82a11b1e349c10c85d3076e1442000c0791a0602046c880951aa2087c6ca815d05020a4c6f28bc51b1a00dc0008d8e82bb354410f8d950c7233bc148872f0582165417583b70ede213c37d8b6917bd02566a88b47043e014c0ae8d94810301e46818081168e0ee40408b471b2a354410382990e5e33bc16080951b1e0fdc0368d8c812b081c10c83b707a21d546c6408180be000c6a882991b2a081c10d80811b1e082c6cb814b076e0f346c68223178a040c04a90051901088e0408d8f040e0a641058d9702960f346c6802f0ae60edc39782a11a4e0e3c136877e81f703f480f408180a60a64103863b021228e402c82f31b2e1dbc0a5870901f60edc03e808100563164070421b9b2a354410382990e5e33bc15c851f0e961d346ff876d21ca365c1698644842f365c105c62f00b1017e6a88d950c52017c6c8865f0cb2164c2b5821f193a16cc5ef87c91bfe103c1ce821705a600dc69388971789017e6a88d950b92081c14c872f00be2d1c105864d1b1e086c15e84610749086e6c78d511b2a0866427846117bd017e14c82070c5201646cb864d1b1e0424179876f0e9e379c28f885d19de37ec6c6405b80b6017a10bcd51043e365467782910e5e0ae41698bdf042b37dc5b4420b9b2a3544103872f0c52196c6cb83d321522f7c08d884f007e0b02103c28105260a445e2906519dd07f601f908e83db37dc3e041618502032a03cc30103da058403c8bc51b2a000c10382f7041507b60b08079178a365410a8cef03da07f210ac29506121cba105c72f1bca02e448385e9015236cc484409580a60252103cd0302c201e45e28d9519de0a5439782bf11a61d2c6ff82c5040e01545ef4207858e40b46cb41fd8c522f146818d9500062d1c01481fd1b2215ac184872f1bca02e41ee8e0c83fb195c0fe804d081107f62c08309040905866818161075a07f45a38d7d04460ee46c841fd8442066a0f6c3092271066e1d68d7c831b2c8482d858b0d4104de2148462815313bc792407980f20c046ca82c71b2e340c056829d1bae2434023803b058a06346778d8d168e2f7c5f282190152364203cc2f71a4e340c6ca813719de01e41458c450e5e08645a341379a0636544258de51b2236345f28137040d01e66938d031b2a33bc145872f0436364403c82de831b146c33d418b87e238920b0c3ad042d052e2c08e04827304e466e831917f504e618b8323183904ae38487de824f08f41bd411f8336063425b40c18cf238ea03fc0c100fd044e77781da818304240818bbe817f00fc83540bd808a0134206406181e601847034095805201f203fcaf7020e2d2a030c06101e501666fb90e4807b168c34e83b0807315d46f1851e806b0f0428c403382260e0a018c1f71ba5000e001803d006200cc26e82ab168e246c6c88035044a09d201ac003007a00c401982ab1236364426e8b47006a2f141f580290596340c029803907ea363c08283c3017a42cc03e4039800600f40188033055613745a3891b1b220b2c0b08d02806b13745a38401109621046c68d9104760c3c2b683ff11ee340a019c03d000600c43258adf15c633bc019821303fa00d45a382cb1a06086c6c8857b079638641db83d507a21a5c6c684b7027200e42bc838f1a4e1e1c38b8059178a0a2404a40598076047c656403599de086413a403399de00c401e8003006a2d1c02c81391a4e01fc5e2803305120254389874f1b4e07fc2b78d8d1b2209741e88e1880ff0b2c6818cef07e60abc1668bdf00fe36442c9822f1782377a03fc5d70c9615ec2ce812707963914211862680b300c401e800307ea0ff46c68bc5058e349c14480951f2a07fa01accef007a000c018864b00b2340c02980351b1e04e4693807f178a0a2404a820b0e263644384857b0b3a228c1db85ff04b635f203fc053005a10046c68579077e0e3c3c3870d00fa03fc22d403599de00c41fa83fd1b1a2f142bc81391a4e0a2404a8f95202900c601e80031b2a02fc6c8856b026e2f1403f818b0426052c5a380351b1e102431b858d1bca226485382810062349a01ac03d0006052c5a3807f007e062c1098d95017e364409b8bc502560b341638bdf1a4e028c14690450eca1c540608035079e16a20c5c003007a365405f8d91026e2f141658d030b260b2c68182cd17be0b1c69385d3051a384a0a5c0bf1b2201646818003007a365409b8bc50052052c5ef80a301ee02f438986fb0f81052e00182cd007901fe05f8d91007a000c677807f0436) (q (ReplayFast.packedGroup 6 0x35440008841012a2f1406a841101f504160008053020a0b546cb8d51168e00646c88237017e354416a8d970c66041e6a88237059e0bc41bd876f047a1d3c6778d2514a504166a88b470032364411b8bdf01fa04146cb85910c661484178876f0ed61f343d681071b1e0f0c2098d4f2069041e1fa8000820b35445a38bdf01fa006403e805281f7373c708407d9aa2364411b82d1024e00f66928cef0fb6294a00ccd5100a62d1c5718adf0032084c119802f807a35f200cc0530b462d1c00c802f00fa437407cc05d00a501f66a88d971b1e18d4000857b0b462f7c209805d146a36f42e7402f8b4600bc5ef805d21b900be000857b0b46354407e805d0b9e00bc3858771020a0ba200cc00100ba0062029c07d060601f43148d03168e00046a8821d020e36440298d9721ca37fc3b582f1017f040c05f40539a062d1c03e8d51020e36442c9821d0c52014c00086491b1e04247008bdf01f203ea083c21d0002191c3288d9707ce363a05fc0c3178901f603e8d031b12328c1bb832e80fb02fc6818b471aa2087403e8d970b2e0f9c6c78d51043a014c0008107000204161fe80d5820a000203ecd03017e03545a38d51043a014c000807d1b22164c07c81111b1e042431e83c305e640940164111843a014c000810781f6040c080c3fd178903ee707820c81f30b4c6928e5b158901f66a8821d00a6000407c8e191b1e0edc08480fb15ca00b600088a300fa2f14016884119dd03565a38d51043a00045ef80fd0202364406a8d9721ca0f9c6ff8d8f0ed60ba41fe81059bf22ca47f841019aa22d1c07e821d00022da42cd875b1bfe363c385876b05d20ff41408b47178a3fc48998de507b9035600085d71c3216746e080d481f73544000828105a634941ed8ac481f3175c20f859d01ab391c31340bf85fa0592017c3b7079a25a40178d8c80ab00340218ce68033412c00c85a30af6173c26a81f50bae27ec2948054814b401c1ff40958bae07cc2c38622810319f45bb407f9f8a140a03dc3890716266a03cc5cb165101b62e585c9013101665ae8bbd08e62f0a026c07f166a2e840828d4a806719dc38f40138b064562000c0330002013400982c3024d0136000801305a20004009845f1b2a00040098033058635446cb862f00da0a041508bc501f20bbc3b6878900b23634026908f097101b61618d51059e37945ef8d8d00b22f1403c906500da36445ec852080b315cc317829301f2453c70182ee80ab3a7c033403399de365402a8013000200cc6a882910aea0b446cb862f014900ce67780331aa1015600982c3000100e614a8bc48027000c6ca80011a4e174c0098629007201546a88a590c7618e43178d8f1b22365c23c824102960b545a383b7079a2f7c0288d8d014e215407d80fd0ae600bc3b187650466379c384871d19020e4403d86d701a9015601c80131a4e3654000805509a5015e11c819a80ab18a42e9862b0c5a36446c785a30592212c6388bdf178a0edc1e680a7051a3634139875f190100e60098d271b2a0004677828b0072354415c86391b220174397822903a500e600080551b2a09146c880130c56134a009c001002600e411d81268073004c1098d951a4e174c0008cef051615d401c8d5100b2015c6cb405d84920dea02cc2eb0ede1dac3a7840f0a95015e02b824706f5015e1098b47020e16ba01cc213048600e45a340139a4e3654000805900ae354452c8081057a017416a8bdf10aa02542078d910ed60bac1778235046e03d46be8b470026328a02ec0570002365469380591aa2296404082bd1b2e02546c8856b00ba0296175876d0f12453a02ecd5115c62b7c0008235046e35f45a380a500ba063c0ce40a58002105c05f409580023654693805900ae354452c868b010337943978d8d010201b683290631b22153411b835e80af3654693805900da015c1d682f71afa37946c680951b2208e40c68b46812b212c040c7d1178901b66ca8d2705020a3469f8bc480b33654693800119de0a2c02a8d5105721cbc019c229045600ca02acd2719de3654145800100ae0eb402a405785ee1cba02acd7d045a0c045a3837d00ba3fdc1918c328067074c6c8401383323b62002c0090026032a000c00104263654681811b1aa200140198bc5052601546c88639042a2f7c02b812100b101566ca8d51178a084c02a8bdf02f6015e6ca8d51178a0a4c67788d305a61d346cb876d0c5e0baa02ac29303de000c56e8ae10426015407c80a31c221dbc3b5874f0df61c2438c88d3205e015c06a8cef0a9216640d5816b04ae09545a38d7d005221a419686f502fe05f409d86fe806735446818d95042600cc6c8863900da2f7c040809500f204441698217168d02566c88d03042633bc1328263022200ec1a38595076e3c8a040c2131a0635446c8863900da2f7c14082910fe633bc5a38be506d901b6700821501fa04041408b470fc6363a019cd511b2a084c019862f0c76365c6c782d317be02040bd8d5107ee363467781ff0e9a1db403640819aa20a440bd8cee80673544109808117be00cc677809503aa2d1a019c07904aa00ca002c11b1aa2365400082131a4e29642e98005178a029480d8a67201a103c67781030ed62d1c17582571425001608d8a591a4e35446818d950002084c0028d910b2615ac31c8424800b046c00282b902f6) (ReplayFast.packedGroup 6 0x442028c009002a040200cc68f1d3a0062020c367210900f613d8cc68033391c00c402b88d231ca010c60f1dd205b41d3877a8033051400c8993007a00844c7868722fa236441e8839036a14ac284852d060601041d780b9005614d463787b30f6a051c73e8e4d219a13a4372860709963a4c0618c530d324472015c42b086a29cc4be4021a2fa236441d88371326071c06787b30f6a1efc73e8e4d0e4e008401583ae804306d41b38020805710fc05c82e5021a00ac087403d803245f446c80771b621ed4726807702aa06ec02985fc804309dc7cc8cc70d5606c459280f112f900660da917d0a5614b401e853300ee132c00c8051020e0c0c0208073107e25ac0108517106a030c5a9834912ba045c1b983068083132c0da804080e71ab41818073104e008433686810cf23aa404a8d090ffe13043dd895f1e36172412640738d5a02e4010866d1d5202543ff84c10f761cec78d81bb085610d40a38a73099225b2010c107099611a40da852b0a2e20d42228e931f8231b4010817501fa20ba028d17d1322035478d87b51cd63aa4336805105ce259a028c0b91bfa31ba00cc4cb036a1424067843f00e61ecc3da87bf1cd61c9c00c896b0a2e0d9c13b8f9906ba1aac09040199d5219b417380190a2e269a01ec1b522fa14b446d86ad060a01dc265805111ae00f4020c3670be209dc00083491f7e0d7466380410286005480c403d8606233401e837b00020d248a8818922723fc201ec8cd0606132c4088813036a14ac28b80c306920dcc46587491f623ee401e802c8187132c0608aa713a501468be88db0d5a1424061814f00a100f62658fc11e66010434c803d014d048640786c2823713c474a41178222045c000828f20b233ba08cc3771fe1045e43a800082230eb46a840f781ee10ba06dc29301b500d611b8034821313544c240c18d120302083c567066104162ab85e4820307440ad40ff930e279207ec4a7139103ee1408d5481f31af40d340db918a22ba06cc68d0f21035e35e8f7681ab235c21d843512e624444bd4019819a03c400c405191b2236c34380510a6a1ecc73e8b251e2e2344303882c80a310ac219871b11a100ae02885090376070401580d88033043400c89608187236446d88cd0d5a29ec34387f50ffe39f43dd8b251e2e234430380f1084e10ac78d40bf9fce343c6e48ce28177343c6e58fe6814f2e345d28dc4814b117432d865d0b7a16da051cb9b052a332a050cc171aa611cc6ab40958a0e394203ec4cb078a3292039c50f00e501e60508cb280e7033c3da8e4d1cd60d0a02ecbbb1a8e0a4c6c2405381720d9c1d7401796d622b4289845309a23e3429d8fef0a7e020c7e381e106ea0da400b805300ba231c46888c911b2236c46b860d0d5a110a02ec4d10856020c00b805d0a5a019202ec931128224dc49a893d127e183435680d31e7a208411387f50d0a137c87d86a280a7144c268853f1f8e3e342298fef01060dd400b805300ba14b4034405d89a20da47f78f8d08a623bc47188e511d6017447640538a26134429f8fc71f1a114c7f7808306ea005c1b4852d00ca014a02ec6ad0829015e1b08a4480a7144c268853f1f8e3e342298fef01060dd400b836903c214ec215805300e6015c4e7899906820dbc61f405786ce05a402b85ad0d4e1a1403c805d134501e61d184c50c1a01e4069836f083a106a03cc99506820b946a340739396267c02ec34107b1015e03984c50bf23aec4d189a1132a1df430687e50d8d014e4e289bf138e265c35680d31df9013682982da807b0b3c3e14037962632241188c46805f11a406d402d9f6205da014ce7d21de1b9200cc437227d000e57a8b43165d000600183030006014c1648b4700022f7c01e805300060b0c693801900062d1c01480571b2100a6026800300a62d1c5718adf000215ec0148cef045a00ba014c2f71ee900665a38053000601345ef805d1b2e00dc6c880510032363c1e18a63025600b200cc04d00062d1c0298bdf00ba365c01b8d9100020ff45e28029003100de02880010af61fdc1db82c31a4e029c03c8d8f082600b401b80ba80f3029c1db800107fa2f1489987070baa1d8202ec0030596014a026c2fd000500f607f80f7007900665a38bdf00a200041fa8d8d07ba0292001c053168e00046a880030c52006402e8229046e33bc6c888410c8e19445e28d971b1e013403c8bdf059e349c56285d51462400a03cc8410c520144051841301ae1c643b582ef00f22b1202ec019000635440298b47000201f45ef805d05aa365c3148b450cba0b3c6a880011a4e403c080407d8032000c3148d51168e03f403e8d9705e21dbc3b587090e3202546c8911d0a41025602880010ca2363c209802d01ae0efc051819480fb03f40288629000219243238d8f1b220f0c016870b0ee20bc200ccd51168e000400c805d8206042401ecbc507fa363a00cc0530032000c3148b4701f2041c6c840198426000c6a88053168e00045ef805d1b2200646cb865d07ea148200ccbdf1aa203f402e807c800735440298b470006000400c8d91046e041401e80cd05aa0dfc6cb86331472025405f8906812b077c0f189ed12b6059c2618ef2807b04146a88b470032364411b805300022f7c07e803d1b2e18cc290890701860fd4097403d9aa203f402882370b4e0b4469380a7007a)))) (q (q (ReplayFast.packedGroup 6 0x3c9c0328019075e145c6298ca50cda025a072c00703563c9c4d283ae812f051c0038c870f6a3c6c21580e50a4e0f8c04b84070bce02d466286c081cb321c3da8f1b01ca23c421a89f281cb143c64387b51d8212443a081ab0752072439e912d14990196032800681a7001c0f8852d1c8e1afc032409386823eba020c9f71d96296a003ce47008226dc4de8007012626543cb886b126501060208eb68127010407280068083001c0f1893303d226dc0ef89950f2e0572003c14f136e024c4708007132a01044de8f110f663f8c0a989b1087e42244dc4041a22a024a003c09301a6024c078814f136e2384424884702e206c4499868702ce1ecc3db8e7d1d420e6c3978f0d1f720d2417e84a30966001c86d83af1e2e181c020842907d213b45788fc10cf23d2a0b3c14f136e024c4708fe3122226c20a7cbf10125034e1ef89bc8127053c5f3899513662384069814f03e2391c04989bc829f26cc47089b7029e26540e78e730c0e36ec5b6414f829e057672389bc829f23844d989b7086a05744dc86870c1a053c0ee8153000e1ecc73e8f1721b60eba0a7c60d0d1e3ee449980cd029d05764db868f1f0224cc4de84c30a6e1ed43db8e6b1d420e6c397834901da26d4336836921e20eba0a9c7791e363f8c03b83af223626c20a7c435098644a476f414b952e41820a4d05f1571051652e8c7c82873b9422e90cf0cbe17147c340c788d2145c06390c682571bcc0958b6e82770a346894131970a38e4233412f9dca32fa095c0ad1e29049e16382c5029100e66ca803919dd048662d8cb3052a2dea044c08912d5046e71688fa8213145c58840e7872a042206ec0e701b9045e2e0820e82271a342ae411190b201bc460410f8b82442a086c1cd0d4d021e0a380871c2d010602084b307660f82020cdc7085213fc089401b80360102085c68d09aa441207ac33f1721032619f8c9e80cf127c25981a480c301bc0344037803201a2014c03702222c3411b8c548037006c01486b3021d00a600d8367023636fa00dc01b00520d9c13b8fbf22f5006e1b3827706ba3efc17b80290a4a0d246ec84d103c2006c0338bf121f203cc064806080cf43e416d82d70b4e414403380c9802a462a01ecb4f169211cc585401b8372006c01e40718aa20c52014c02900e2391c034402980e200a40da868f06920d9c4ed893b04ee0bdc7df835d036628a44e884cb1f8603d483b4071805206d43478e4706920d9c19e801904ee0bdc4a58f9f06ba331c3558313001a06c484f80cd01e202d4064810d135a24fc47689cd00e20e6c21a810a821b049c28388c7126e10d422886070c1a21b449e85bd05f503264a089e3135e23bc6d689ce8053391c1b38277005201a44ce835d062627744ed833d022d00a61b3827706ba3efc17b8349021a00a41a584cb1f8619e41bf80c903d50436723834b021a278c4d08797127d04361a5836704ee0d7418982f71c8e0cf408686ad024224c4093c4c302d21a1c86087b30eea39f419c81530dc904861b38120821b0d9c13b835d1f7e0bdc1a48941145201dc2658fc3021a182c2c1867916360adc2008f40824309dc1ae8313022f05ac1b783371101044601b822b04522c62087c36704ee3e648b7835c81eb043407a860a821b37ec8b5908f090a00347178a2a819309dc7df8b9701920be207ac401056d0386624831918950366260809481132f4c070406f805201dc359836902aa03d41a590e300661f74619886f0cda022413f806e81130044083406f9fb61a841dd8e9e80530224037802900ee12ec72380d9035603d41a585f3075e1fbc761810c81eb14b400c802901ea01dc0aa810e821b06ac0aa84bb017204343f08733087637744018a6c81b3022400c887710f201bc03b8155005203d425d85090a5a3b043ee810f0f6a19b426c834b1ea2393455386a30d42043434485c3075e113c2b4830906ce09e2044c53300ed01be03b86e900ee14240aa84bb00523b043da85bb08ea0e342998e4d021a0ebc3db8ea10f6639f43ee866d003214b450f8e4706ce288c0a7827705ee41541ae8fbf00de13641a58687011206a427490d7198e1b94453801502de181c0d1908b047e0364108408984ee3efc21f801910ee21e42848ec10f721f9c3da8e4d037a02d420685f5170e179c3008e9f0d4a16b431f86072116336416d406f81ea07ac4a8837908160d244f7402980ee1ba403b80190052055472388ff102e206425d8f1d11fa0da403784d906961f7433686d902361a8c88b80131d3d01be00c852d021d00a603b86e900ee391c0148e6510d6045a014c02906d213f401483690bf900a6723807709760064284811703c60d2c0148a2110f6288c0aa86751ca611dc27487a50b761e8439e87b50ff6070c298852f02221b0405a842b140e0224733402983c600642848121143e0554343830100de139c2748f43141a1064502852f00521eca037c0190a1201bc50680e70832281429787b51c9a112c09881c280df00642848459086603343bc87b30f6a1e3c73e8e4d030e070c50280b500dd048625d8f1c822f12ec00c8509022e3b0476a8258822f00640aa8fb5144504462978531140e10cc1d58a0e821f057c0f58bf4821b055471640218c22008203ac0750791041e01183871e4e058a06acfe5193101ce64f8c99065a31aa029c2e106e2) (q (ReplayFast.packedGroup 6 0x1ac2042c011010905d6008867c82e300446e9416d802236d20b3c0110ad10096008802480a30c441b8805081472984879828b0145057626c8f45033e06947ed816f1c35054e8258658829f06c471740e1829e12c4070414f97d22fac18b8be0828b160c88941098fba26a2083cda91885041656c8ab9062e2b52080c1011521013603780d080970044028801b029a001c007804d1152160c5be91030996175c2ec85dd0a2e041405384011e663d0455f840107fa176400d804b19ee2fcc24a404d828a01340838c430dd60d441a9834f03b22b0c7154107828a014400d8007020e029a07ccab915320a3c566404d828a006c003805104d6029c20083f307fa100c0a7804303b2054c0848e8d092a056c24e849f0942050407c86b907022994211804c82a7006c7eb815f1be2078c1c0414f8036001c13580a7146601dc35b828319f633cc2398bfe828b014400d80071dca214472d82b318a601dc35b8145050a05265e68bc708e62d9a0a2cd33181611cc6954127828a323a028c01b00a20bf47ec4051803605340289103188604466d486ea820f177474786a080a3006c28b80510222426462986051dca1774083411180a2145c00d8007056604442658585005e18142ee814882230acc0288355020f0dd400d807d000d0146200851708d20dd400d8cd1029a004c83b82ad155600440218517001e27a467b8dab00a104061428aae81eb127425686a281e32a4c556828f157501fe0788b5700fe11cc5aa40f1850e0a3444f40db81e203d418c80db180103d65cc8b8e81e3230c143828d06322e72075cc0f05262d6a074c04909e206dc0978162819f22ec0728319019d032e06580e91abe0c846c140e981960c9c18c8d7281cb34ec5d882851a31037e61e83191ae9037600d8007051a0a4c0748d1281a70c645d840cf91863022065cc3b18460c6c61440c99a9a34141a7832d1ae902fe5c08d3b051e2ec205bcb7f064604a2047c01b000e023c4584097998241fc5bf408997022ffc18c8640810f0dcc379408386e2310a03fcd0d172901f663e8c5b05122dea03dcc5b19320c7c65a40738dce156a00ec2b908ce001a007c00f06d2438a007c07300f6003c1a4807c801f01ec1a4807b00e6006c007801d0702370c459407d83e607d4131801b000e158c0fb85551162172c302407ba1c601ec00b88831112211400c885b03562694723888a80f707d400d800703f607e40f9807b06e60cca039d0e306e20dd40fa81f900e501ee0f981f503f207ec19f8ce50c4a32e203ac4ef1f75019600881f71119008e3cb89e0803f006c003801f06ea048200fc01b017e001a008c01f0106112c2b380110046037403d401f80ca006c008801f0196020c1c5846b00fa03c47dc8f0d019201d4669801b0ac215942a98605010e0dcc3f4407580ea317203ec01b0022007c06580070aa601f403f808905fa025a03fc07d00ca006c2b085650aa618141b486b310dd01f6032801b0022007c065800700ea020c293838b0ac211ac2a98127019202dc30283690d66146c1bf807d00fd032600d80110aa6082205bc011003e032c043801703d61bca04bc205010e023e1ba8c748113006c00380110aa60824458407580ea0d2c04480110aca008c18a81071a92067c88f904900e501d603a834b0112060a03ac01b000e022403a80110ac2154c302820918ea049c3794089810624e40f385050036001c03a83870022391c0448f2706d201dc0888107011e206c42980b92241022600d800700ea00442b08553041201943028088811f01bc25d8f83108502260438375017d021e0038057024e2e1203ec083070e0e2c8bc40758022007c00d80ca80cb020c2248621084101861fe8e5680af0afc5c9800680970f942ed8404808303740964021a28a316a003c0211c8e01a4003402180c20d2c003801900ae391c4fe868700de436c1d786ad10c2217c43180610a1214740208387009623c441a89d7072a27c426087c5087602543d987b50f6e2274336866f0ce639f4726877d0bce3bac78b814702ae181c0df8c6f14f2138c0d681af016e3a7c010807d13e60e841f180eb0851012e003806f0032015c430806100820e1c0f180c90e5e3d3c047804b02ae0dac17f4057800e391c0d5806f21b60ebc4d2889b00c2132c020838700ca078c02b883514be2a9c0608a1680cb001c0d5806f21b60ebc4d28e4700c2060c52f805702a603246284057800e391c0d5806f21b60ebc4d2889b02d60184265801900820e341c38919019e10fc3c689d7072a1ed43db887d00ae39343be8a4d098201d41d4802b010e1cba030c00700de436c1d78e470032053a020ce47000e018479380651e4e0ebc04486ad000e0064020850f012e0394430886501a60d2c0ae80f5037e06ec27380b502ce05640ab810101921cbc7648867096a037c7a989f31e8627e20b3cf4f17d60cfc39740f5899603d20aec00700321a1c28787331c9a1cf473e87b510023c5c78d90fd212618b44fc4089800e00640208f27075e132c4fe81ab0112025c1a5815301eb051c7408f4f091205bc39787491c5e03d20a9c007069600644fe889b075e143c1d48e4d21261ed452f852f0732015a020cf27075e001c04b81df03c601040a7c0d313fa06ac04440d39d963a744a24041800e025c0ef8f27075e034c0204097800e) (ReplayFast.packedGroup 6 0x454886855f122e036c02e81f504262f5410781d5063203dc0be8155006a082406980e51ad6040c44280c91add00d60fa81ef007e017419e85cb04ce18a40ea8bd501b6033c08a8917221a0c6407b81550cca009c109820f0b16074414281bf06aa0b4416780350352126c0864155842634ec69b814d0c52172c02f8d3881ef033c08a891703de00fc07b8b32822b2f540ea8c5281ef009c2c580cf0926036c0f7803f041e245c8868b3f151e2bcc3328285165a037e1aa81a90a05009e067805d067a07d410981ef007e009c5ea820f03aa162c27680f520ee037c0a685cb07da099c0de831901ee2d2c5998b3d16762bcc08a828516820b4459640f7863218a40be80f71a72017c69b40f78c5207441428103037e0b3c30486f102aa075c6b48d6d17b60efc07b41d780be16e41e18d6683a32ebc02f8bac837f345c02f8d14837b07d40f7803f00ba0cf40ea8bd501be05342e5826707da18a4109820f0cba0b4407d81a10356017c602828516bd06ae580828515dd0686603828516c103ee60a8b0300be304a06fc0cf09da162c0ea8bd501ea036c06f805c806b35bc59f8d6b1a7635c401a8bdc819f036c02e833d03de00fc10781f503aa07cc36881a103a2033c2f180fa83431b4c36586d101b6017410781d503a20cf406781a106aa140c56883191545068656783191541034e0698b6281b706842f3805d041e07542c581d101b506861a7805d041e07540d58293034106ae19e81e283432ed418c8b66822f2f945c540bd97360a1c5e5405d80ba0dcc10780bd16f632cc1498c8e80bb083c05e805c81f7045c0ba40eb81d630a205ec1f503de00fc0ea8bd5029a1b4405e81a10352080c33288a90b1603d433185cb06e641b4353849d0236197416880fa835307545ea814d09de1b440f7803f03ea145c1fc891706ca172c83682d10cb906860ea8bd5029a06840fa414d8da20534629910283430d240c140bd97aa083c0fa84f109fe02f4368835504060534203864908ba06840d490a1070106a600b8fc48343080c3318f5303e902f60f784f109fe02f2073c25322cd036607380d9072e06a20c7ce2f163645b206ac0d5193d05fe0bf86350c76368a0bfcd9d0c5e367a0b5cad3156e0c7c575415195aa2ae418f8aec82370fe475140f58cce3d02074caab215501ce0398ce11aee0ca461240d98cf2120a066c1ff0d4102e630f818e8143161c0e0407f80fe0282049c55707ca05fa037cbb516ce0c845e640379b6219d485a4023806e01bc4f0802300ee024c3478f89133d024e011807700de278449e80931302277a049c03700de008c03b89e102be24f40a883410f2e267c0eb8c2b11d60d240df4023a1b600dc0378023133e27844ef868f127a06d435684c3218202543db866d1f3e3a84783848304dd008e01b806f13c21a1c1b78023127a21ac47590db13be1ab44aa8e731dfa13044e580cd1b82270a011c06f004600da037c037003203a40498a2100de3a744a7406f80de001c43584cd11f602e406c8a1f06d21acc07a40d98d5a0362049c0e9006e01bc0038093023605ac545899110d624b440a8e4d0f6a13247f18a6a82d7024c0d58509000e3c447658733131e4334435892a823700dc074848700dd03a601b806f21b603a207acae304322f12074c037028e3134007801900de001c0b5811b0cda132c4a7834b02ae3f6c06080f5062a1a3462180e9035105ae01b8093101a05ac1b781bc823700dc00c80071442287c87881a10ffe253c39d886b023506f6435899082870a040de40c985020322074c28101d104c61408142825f0a04097401b850204c2003c01b000d06261408188805f0a040174005850200120a6c2810299088e1408702843f0a0417a421d850234fa10dc2811e2908661408a7c842f0a045044215850236e2107c2811ab508361408d0684170a046f8420985022df2103c281147d0816140880484070a0423d4201850231120ffc281123507d61408fec83e30a047c341ef85023cea0f6c281212d07a614090a483c70a0466b41df85023d8a0eec2811fb107561408f6e83a70a046f241d1850237ca0e7c2ab000d0736140820883970a9c00341c98502080a0e3c28104010716160800683870aec00341c185021812034cdcd002e19fc7b08f26806f00dc0348be713c2267c00b8e88837f006c00381b113560b8c0fd8345220106f678a81d90016145c6d5403793b206f450c8e47006d06f60df8e47037906fe4ec8e4500d105ae0b581ab03960ea41b787331c9a24b46ee87b51e7207243e28a77019a370453541818036001c2448180837b27645438ecb150906ee025801e81b3145c74884c90cda036450141b995822b241418ab083672b8c71541b180363fb443f405997f2304402c8285180611cc6904181830201da095c01b0256001a0a9d05102a506066088059052630bc6c584731b25056e33c868101fd026e636809a818f0c44435815f030220d40ad8141018e19e434486bb0cd5031e68480a48023004406340c38022030a052c011014900b6008802c810300440404031802200c207fc01101fd06be00889f4835b004450b40fd802203f20d4c01113a5069e00885b6833b004474f419b802232320ccc0110c2906560088962831f004430d418d802224020c3c0110bbd05fe0088f1882f7004470b41778022))) (q (q (ReplayFast.packedGroup 6 0x26e7a9809786d2022c1a68380812306441c0408b8006001a044c57d030d01fe1108cb680e30d6c7154037806e2fbc5f18aff17ca2fb201bc07f006e0c846348071163900de58a8c6117ca324a00cc0d1003200dc497407f995e0c8464a407197ca32a2037c091162238a202ecab5069e052a015c0cb00560a4c04d8c96803f007c18e402b80ba148a011c2e11a1e01bc05e8bc5004e2f545e6802b00462f1c0e68581069e2f245da831b1776039c11e811715f101be1708293050a365469880271b4a01bc024834f01f501be1498d9517aa366c17080271b4a0a1469881cd038e16041a78da11aea0c6c6c280e7047a2d340a68d0480470124011402b840e008e1a7806e803f022c044400380fe000c017837506e62b1c04b8375005e000c031807100fe0dcc00f80ad06ae0d540ec821b10d6049408e815f020a3f7c2408517005611f401186b91b761a4c168813905220c5c6c24023804605fc0898dd481170a3c1488bb7062e02fa03fc063000600bc1ba8373069e037c56b807f10d6082c717407f81be38a405b407180e2000c0178375069e2ff2038c37506e6078a031c00306e605041b98003005e0dd46648ad7064a2dfa001c02f06ea009c5ea83730116018c0388077013e01fc0018293069e032a04fc37506e6009c10a86a080ff01fc1a7809b14fe03aa04dc09b064e0c6469e409b98320c6c60640718116018c5ea802f01520dcc1ba80270a2e01c4206848b09420f8c1f28223042a1bbc2a686270046037467191411b41022e1ba8027001e08740f8854f0aa2066a038c517025d018e1ba802f00c602f45d4406386e60dd4013834f179a2eec18d8bb480bb01745d983191771017619383211755010612a820480070a141498002805f0dcc02540039a5e010460482230aa2081c10a8d2d005e000c18d8da91a3100be5ea8d2901ce00bc598404197aa34a419383211a3a34640738b3100e200be12a823d1a5a2f9467e402d803223ba014c0290da61b4433d4029801e1a6c34a8699223e0d24014808b02be026c240845707ae0362014c3490d321a5488f8371067a001c02e83730d36005c014804102be31b4631846908fe120410d80f9005e3dcc016402f800e06d474c802f0229010688f917d008204d4096845701c6162488f8f7302be11a4016404183b2389c0af8c6d027a1204016c0e902a900a634c8695223e0dcc003800f0052389c063820a80531a5404f83490d32447c1b8833d000e01741b980290f8632840648759008231b401640418d320dc419e800700ba0dcc295812b115204041aa835705a6046c32e402d800e03243ac888705a602c474580f280531a5404f83490d32447c1b8833d000e01741b9869b001e00a40c2802d01e200540318041030103c6354800720a2054c7b9865d115212dc22e80f1059e06020c2c0070012414432e845d01921d64167888680531a641b8833d000e01741b9802883031d64064410185b2185c30e800f000e160c68480db0cca0404021836509ee1254435814282030acc00383030201043e26c834d021d05de7138cec82db114c75684471b9a3d520b3caa702cd05a60bb816d0db905566558cb1163e2f94635413999ea33cc65e8be5164d041e2ee8d2281f735d41908c3c81a3005c06840c98032242a001c8bb13762edc6bc88e702aa000c6c083c10ada03246c186b50476340452787c0819335e40aa8d810ada19b4064820700e2032a064c3c1042608ec8928d00812b04e4856401981f606041b48095118e236400c80c8812b05a41a0836903021eac47689810de21ab426190c1012a1edc3368ea113aa061207dc181035603ec00c85090dc60da402688fd1f060dbc260880d17ae247207dc34b03561ab40c083050de2030400381ab0d5a060418286f10a2e087c41a8ecb0d0e0d2c00c8509001e041c3fa87ff1cfa1eec78b860701f623ec592852f11ea3d7c47940fb869603ec0d641079d5219b40838eea8357060400383690d1e23b446e86ad1cf6201c73590f10cda19d4378834b0a2e3bac060821f020d060600b86e301a3034447440fd89a2005c003834906ee033c07e81d3040e06020d4c34b01f603040078f510d0206b20d0c27f02cd05f60ee81ce82ab2f540e5414d820631da080c373110d03c6078810105120a0c54a40ed83ba009c07641198232004a0a0c34f188501ae25484a508de01aa08acfb721e903f6003834903e903ee26c8aa680e3071c0e4800d00e103d601d8043033d024e2c1840101e9023e3598f931f4d01562a78092808b011402a4057811e015a07bc21d000d0396073820c80a30da402840df9162070a06dc1f90cce059a069c4ad01f9033e5c281c481933b2c464406b80d6009202fc017114e17340af81411f9100d65588adb05222b22013c1d50b1607bc0fa820f17aa00fc06d80cf0926009c08a910d0cca00d4064805f160e2a3406f81aa8193084c60b814d0c52172c07d405f83aa07d45ea80db019e045448b910d006a03242af805d00be08241958c3480bf07d42e58629006a036c1098bd503aa034c61b805f1871034e0fa85cb0c5200d40678115221a1994013858b0926084c5ea820f03aa034c02f8a9d16be0a1406f8c0481a700d40678115221a1994013858b0926083c0ea81a1153e037a064c2131846307c0a686290b96017c6104035819e) (ReplayFast.packedGroup 6 0x240288e5b005e00d2001c003005600240058003041e0ac4185813100c601e2005c0030016007400f400b8012000c02880a703ba0d24076804a8013002c001800f002a005c003837506e60da40538023003e009c0258bd503d2161c2f381991fa201dc0048018802f0054001800706d2049c03c807d06e205f4186804a802b0054003820b1c4e005c003820b1c4e0dd41b983690042083c016402180421bac56384030125005e003800300f2396c7fe83710069002e01980170006003c003800b15322eec0148b8900ae0c9418b8bcd189e1b441a881450186012a014c0290017001c072800b0006001c015c021003b0dd403c400b8066100c200800b0dd601bc621400b800e00cc00785830da2012c2f7801d0056041401e814304361404061800a807b04748494033806643240038371006f0dcc01a402180062dfc0108c78806b000c63e8c5b0506323a019c003000e0dc407380a6802f005c003402b804a444a00ec0250039005e05a802b0006029c18180b50056000c05380a306e2005a015c0b50053239c01f8007004707b400f402180062dfc6328438803f000c0118d5902762ea2004c6b7007a040c0a44003800e002400183710606005e1b4804a80130024001837506e20d3c17e81f501a9000e001801f0042005c001804b069e03b45634025801e0092010c017000617740078021009617dc00a815f004b030426581668043000c00fc6d50da21cd200bc003002e07a41b9834f005201ea00bc349069e000c0ee83730041000e00b8009004e021c0048027002e00540078369069e0d5402e801f0702057c0018469018211fc2658681154e06ba00bc00906aa0da400a800f002e00941c08003005615f42de85c9006613ac29584f303d604941cf80c1035900ce1b480250702000c00a8355005615f4013800f0186057c00e402b86ae005c09186590cbe07ac16983ef07f614ac28681da804b009c1b98029069e0082004c007004a00241b880cc801300940168007069e00243508215005500261a78025000e03945ea804106e60d240e481c7040e15340048211006d00b600382b1032e2b2a012c34f002a001c1ab8355010601cc0a8816b0176057c0c58ca4803b2b1c88986ea8037160c022400d9d6e3e3400d80690019006e003800d042e009400b801b003a003400382170092006e00681e7115a001c1058176801b0034012800703920d2400b82fd06f500360f3800d06ee006c02f401d820e070200dc01b0a2600741fe8efa803b003400e85130cf500762298f8d0039006e229801a803b13441bb80250d06043417e802c8037003417e8f8d001a009400b83770a26134400d802d0d0633fc364917103ce057c456809d0a263bec00b80251f1a00341bb84d1003600b43418cff07ea013c36483ed0fee003c29282c5003a01ac28183590129007601286830d92005c29280b315be046a00dc00f021a1a9c019868d02d1003600380171fe200342688060801b00740f381e1004a22b400380170a4a00d400d80cf00120034289816d08a619ec34185590d1213441da401d804a003c02385131df6005c00e853904fe001c456801708a63e3400d800d001200d40f381e10a4a0dec1a4819d02f23cd434f4047804a3e342898007002e349400385dd0e6a0702022c5dd03810096012858b0b0e16042a8854f001e066c35080f701fa3ada012ceb7004a001c00b8e6307fa0462012c007115a005c01c8005008e4584056820b001e00942be85510089011e4568007002e3adc0f38047009a082c7138e2f2285011e00380170b1e00e44568007002e011c00d8dd722c101360038049802e00e201dc0231aa100b62a885590b9d00561b4886b00aa00b4717816f001a005458d84d900761a640c781a300da022a01dc055009200b4717800d211e05bc1a78b1b0cce003c0039075223e000c10583750d1a069c06f402d869621ac03a84d900762a9c02a8049060600b410890dd02e6068c0ad8c56805b00ec18180550092001c0fa807500ce1364553866d001e01340b981a3005a19e434081a11671013601d80550092001c0fa807500ce2b1c18180550092001c0fa84d9154e19b4007802d0cf21a040ab815901fe019459c402d828e001c00b8077009a00b408482e303f6333c03f8b2280eb015402481fd158e00ec0c8818280cf00ec00780b8807700ec26c8049000e0da40018f45034a12bc80e8a5100ce067c02a81f50096003c00b815d011a03d40ef8161028602bc3328171011201d40858136811b0da40dd403b800e01241b4800300aa07f4070805500920da4025803b03fa0da4001804b024100ee02a8049001e00ec1058005031205ec04c80af1fae1a0423f916301a645ca02ac00700920d2c35082051fb61a2408880070d420814621404989b20d3402480550d4239240d182570dd50156024834d00aa0dd43a18afa80ab025c024834d1eb23d4c2e584b50d121194003836906ea009c0d491030d5e037c56b812904160c6418a8cc080930bf4087834d001e026c25384ad0122023404f86930cfe05d4134804900a9027e048809b0d12043c1a6800f01510236048809b0d12043c1a6800f011a027c054c6a10b8e065204fc4ad094e003c33f817500ab058c09f805481230d34048809b069a3d1404f8f5100c6001a04fc34d01361a4c13481d5000d)) (q (ReplayFast.packedGroup 4 0xa400a82c704fe003c26c8007002601140ce851b0e6a19fc040901d021616847a48463000613cc01a8cd51de9000e28d803909f213ec0014039805a047c00540298072001c006821d005100e617e8349005500a601480072046002a001c003011d00de00180d6806b000c27a4033800626d2018c00319dd00be0018362805b000c1be402b80060dea014c003005601dc01480070076000c00381dd005a0d244da402d80062f540f488510142180c02c402b8006001c01d800717aa07a46294029800605940d8401b8522006a013c00315c500960018d228003000c000402386b201c2000ce610002450a010c0031aa1006e0018d948023000c7f84001800607547f880110d920754000821b000602b40558ab3037238aa000c0110d9e1b240ea8003003a07dc062800108de04fc0d940018006389c0f280850001004600181d51a4a160c2ee801b07fa0fcc201800303ee02b4021821b004206b401880db0022058c0db8ae303190046331846d03aa11f40018ae3000602b410d81f70086051c00880ef01c6016c0c98132804307dc2ac861d0149007e0018ade803b000c69240198006328a00bc00322c1005600180388017000c0004009a2a20622001c00706d20024435800b0006396c02880150bee17bc01b8021004a057a00ac00b0006) (ReplayFast.packedGroup 3 0xa40018301000e0074002801f004e004401180008007000c00c83770052001c0088009015a003401a8006801300a4001800700a60072001c00d00050016010801b0061000e00182fd0055000e0158003006600a4003802d1f8a00dc004800b000a0052005c033000e00a4001802d1f8a003c162882903d63c340a78e488013002c00380030011003e01b802f0d66005c002c0130381000e0148007000600940018033000e00ac0078e47005200e40028201001500e626c81130072189c84688b5033a004c00b40398bae005a002c003000e001416f881f0421000e003827d000600d60c4800a800700ac0198007058a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24613 : (runProg 6 (evenMask 217) (s24613,get4 s24613 0) p24613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h64 h78 h87 h90 h91 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u95 := (R u96 (R u93 (R u87 Z1600 87) 93) 96)
  have u32 := (R u96 Z1625 96)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u90 90),Z5280,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u102 Z1988 102),Z7215,(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2779 102)⟩,⟨⟨Z166,Z4256,Z166,Z166⟩,⟨Z1095,Z5859,Z1095,Z1095⟩,⟨Z2201,(R Z7333 u16 16),Z2201,Z2201⟩,(R u124 Z2986 124)⟩,⟨⟨Z363,Z4784,Z363,Z363⟩,⟨(R u96 (R u87 Z1235 87) 96),Z6751,(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨(R u109 Z2327 109),Z7527,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3328⟩,⟨⟨(R Z586 u16 16),Z5042,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R u96 (R Z1676 u95 95) 96) u128 128),Z6935,(R (R u96 (R Z1676 u95 95) 96) u128 128),(R (R u96 (R Z1676 u95 95) 96) u128 128)⟩,⟨(R u113 Z2552 113),Z7750,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z5309,Z997,Z997⟩,⟨Z2043,Z7243,Z2043,Z2043⟩,(R u87 Z2823 87)⟩,⟨⟨Z194,Z4608,Z194,Z194⟩,⟨Z1127,Z6218,Z1127,Z1127⟩,⟨(R u107 Z2229 107),(R (R Z7363 u16 16) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨Z392,Z4892,Z392,Z392⟩,⟨(R u26 Z1317 26),Z6779,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7598 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3392⟩,⟨⟨Z614,(R Z5071 u78 78),Z614,Z614⟩,⟨Z1784,(R Z6973 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z5476,Z1019,Z1019⟩,⟨(R Z2072 u38 38),(R (R Z7292 u64 64) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z272 u38 38),Z4708,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1147,(R (R Z6446 u64 64) u128 128),Z1147,Z1147⟩,⟨(R u43 Z2247 43),Z7412,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4920 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R u26 Z1416 26) 27),Z6836,(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R Z2485 u128 128),Z7645,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3462⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5159 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1853,(R Z7005 u30 30),Z1853,Z1853⟩,(R u124 Z2663 124),Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1036,Z5508,Z1036,Z1036⟩,⟨Z2094,(R Z7309 u16 16),Z2094,Z2094⟩,Z2893⟩,⟨⟨Z331,(R Z4753 u78 78),Z331,Z331⟩,⟨Z1201,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1201,Z1201⟩,⟨(R u45 Z2306 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z509 u90 90),Z4959,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R u93 Z1515 93) u95 95),Z6912,(R (R u93 Z1515 93) u95 95),(R (R u93 Z1515 93) u95 95)⟩,⟨(R u113 Z2516 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3519⟩,⟨⟨(R u96 Z813 96),(R Z5189 u78 78),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1889,(R Z7173 u16 16),Z1889,Z1889⟩,(R u113 Z2719 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),Z5292,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u102 Z1992 102),Z7223,(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2789⟩,⟨⟨Z176,Z4306,Z176,Z176⟩,⟨Z1101,Z5868,Z1101,Z1101⟩,⟨Z2205,(R Z7338 u16 16),Z2205,Z2205⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z372,Z4797,Z372,Z372⟩,⟨(R u96 Z1242 96),Z6761,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u45 Z2333 45),Z7568,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3353⟩,⟨⟨(R Z591 u16 16),Z5047,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6945 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),(R (R (R (R Z7775 u30 30) u64 64) u95 95) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4088,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5321,Z1001,Z1001⟩,⟨Z2048,Z7253,Z2048,Z2048⟩,Z2840⟩,⟨⟨(R u65 Z221 65),Z4656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,(R (R Z6260 u16 16) u30 30),Z1133,Z1133⟩,⟨(R u107 Z2234 107),(R Z7381 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨Z397,Z4897,Z397,Z397⟩,⟨(R u26 Z1327 26),Z6794,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7614,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3403⟩,⟨⟨Z618,(R Z5083 u78 78),Z618,Z618⟩,⟨Z1807,(R (R Z6981 u64 64) u128 128),Z1807,Z1807⟩,(R u113 Z2616 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4132 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z5489,Z1024,Z1024⟩,⟨(R u102 Z2078 102),(R Z7296 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2869⟩,⟨⟨(R u102 Z289 102),Z4734,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u87 Z1180 87),(R Z6458 u30 30),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2270 107),Z7421,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3189⟩,⟨⟨(R u26 Z465 26),Z4930,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u124 (R u96 Z1457 96) 124),(R (R Z6868 u64 64) u128 128),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u49 Z2497 49),(R Z7653 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨(R Z746 u16 16),(R Z5172 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1863,(R (R Z7030 u64 64) u128 128),Z1863,Z1863⟩,(R u124 Z2671 124),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4228,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1041,Z5810,Z1041,Z1041⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7318 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u87 Z340 87),(R Z4763 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z6700 u64 64) u128 128),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R u45 Z2311 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4964,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u96 (R u93 Z1549 93) 96),(R Z6917 u16 16),(R u96 (R u93 Z1549 93) 96),(R u96 (R u93 Z1549 93) 96)⟩,⟨(R u113 Z2521 113),Z7713,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3531⟩,⟨⟨(R u96 Z823 96),Z5202,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u109 Z1930 109),(R Z7177 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2749,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3974,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u91 91),Z5298,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1996,(R Z7229 u30 30),Z1996,Z1996⟩,Z2804⟩,⟨⟨Z185,Z4350,Z185,Z185⟩,⟨Z1108,Z6044,Z1108,Z1108⟩,⟨(R u43 Z2214 43),(R Z7343 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z380,Z4807,Z380,Z380⟩,⟨(R u96 Z1247 96),(R Z6766 u16 16),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u109 Z2356 109),Z7576,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩,⟨⟨Z602,Z5053,Z602,Z602⟩,⟨Z1755,Z6961,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4102,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z5326,Z1005,Z1005⟩,⟨Z2056,(R Z7263 u30 30),Z2056,Z2056⟩,Z2846⟩,⟨⟨(R u65 Z232 65),Z4680,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1138,(R Z6314 u30 30),Z1138,Z1138⟩,⟨(R u107 Z2238 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z403,(R Z4904 u78 78),Z403,Z403⟩,⟨(R u27 Z1367 27),Z6814,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2457 u16 16),(R (R Z7629 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3439⟩,⟨⟨(R u109 Z657 109),(R Z5093 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),Z6988,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2649 u60 60),Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1028,Z5495,Z1028,Z1028⟩,⟨Z2082,(R Z7300 u16 16),Z2082,Z2082⟩,Z2878⟩,⟨⟨Z305,Z4744,Z305,Z305⟩,⟨(R u87 Z1187 87),Z6520,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7425 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3202⟩,⟨⟨(R u26 Z475 26),Z4935,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1498 93),(R Z6885 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z750,(R Z5178 u78 78),Z750,Z750⟩,⟨Z1879,(R (R Z7052 u64 64) u128 128),Z1879,Z1879⟩,(R u49 Z2682 49),Z3800⟩⟩,⟨⟨⟨Z158,Z4234,Z158,Z158⟩,⟨(R Z1065 u23 23),Z5841,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2155,(R Z7322 u16 16),Z2155,Z2155⟩,(R u26 Z2956 26)⟩,⟨⟨(R u87 Z346 87),Z4769,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1226 u23 23) u32 32),(R Z6715 u16 16),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u109 Z2317 109),(R (R (R Z7467 u64 64) u95 95) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u107 Z545 107),Z5024,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1662 96),(R Z6922 u16 16),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u49 Z2527 49),Z7727,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3550⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5213,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1976 102),(R Z7184 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2764,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5303,Z992,Z992⟩,⟨Z2020,Z7236,Z2020,Z2020⟩,Z2818⟩,⟨⟨Z190,Z4364,Z190,Z190⟩,⟨(R Z1121 u30 30),(R (R Z6100 u64 64) u128 128),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u43 Z2225 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3093 124)⟩,⟨⟨Z384,Z4812,Z384,Z384⟩,⟨(R u26 Z1310 26),(R Z6774 u16 16),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 Z2361 109),Z7584,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3382⟩,⟨⟨Z608,(R Z5066 u78 78),Z608,Z608⟩,⟨Z1772,Z6969,Z1772,Z1772⟩,⟨(R u49 Z2590 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z5408,Z1009,Z1009⟩,⟨Z2066,Z7283,Z2066,Z2066⟩,Z2853⟩,⟨⟨Z261,Z4692,Z261,Z261⟩,⟨Z1143,(R (R Z6348 u64 64) u128 128),Z1143,Z1143⟩,⟨Z2242,Z7401,Z2242,Z2242⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z414 1),(R Z4915 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1384 27),(R (R Z6828 u64 64) u128 128),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨Z2479,Z7638,Z2479,Z2479⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5098 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,Z6999,Z1838,Z1838⟩,(R Z2653 u60 60),Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4188 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,Z5501,Z1032,Z1032⟩,⟨(R u102 Z2089 102),(R Z7304 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z326 u23 23),Z4749,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u87 Z1196 87) u95 95),(R (R Z6568 u64 64) u128 128),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z7433 u64 64) u128 128),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3206 u128 128)⟩,⟨⟨Z500,Z4947,Z500,Z500⟩,⟨(R u93 Z1509 93),Z6906,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u113 Z2512 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R Z775 u95 95),(R Z5183 u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1885,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2712 113),Z3816⟩⟩,⟨⟨⟨Z162,Z4248,Z162,Z162⟩,⟨(R u87 Z1072 87),Z5853,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2180,(R Z7328 u16 16),Z2180,Z2180⟩,(R u124 Z2975 124)⟩,⟨⟨Z356,Z4779,Z356,Z356⟩,⟨(R u87 Z1230 87),(R (R Z6730 u64 64) u128 128),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2322 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3321⟩,⟨⟨(R Z559 u91 91),Z5037,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u96 (R Z1672 u95 95) 96),(R Z6930 u16 16),(R u96 (R Z1672 u95 95) 96),(R u96 (R Z1672 u95 95) 96)⟩,⟨(R u49 Z2532 49),(R Z7737 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5218,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1983 102),Z7190,(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2773,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z931 u90 90),Z5281,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u102 Z1989 102),(R Z7218 u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2780 102)⟩,⟨⟨Z167,Z4294,Z167,Z167⟩,⟨Z1096,Z5862,Z1096,Z1096⟩,⟨Z2202,(R (R Z7334 u16 16) u30 30),Z2202,Z2202⟩,(R Z2997 u90 90)⟩,⟨⟨Z365,Z4793,Z365,Z365⟩,⟨(R u96 (R u87 Z1236 87) 96),Z6752,(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨(R u109 Z2328 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3339⟩,⟨⟨(R Z587 u16 16),Z5043,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u96 Z1677 96) u128 128),Z6936,(R (R u96 Z1677 96) u128 128),(R (R u96 Z1677 96) u128 128)⟩,⟨(R u113 Z2553 113),Z7764,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z5312,Z998,Z998⟩,⟨Z2044,Z7244,Z2044,Z2044⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z195 1),Z4616,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z6220,Z1128,Z1128⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z393,Z4893,Z393,Z393⟩,⟨(R u26 Z1321 26),Z6781,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7601 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3393⟩,⟨⟨Z615,(R Z5072 u78 78),Z615,Z615⟩,⟨(R u43 Z1789 43),Z6975,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1021,Z5479,Z1021,Z1021⟩,⟨(R Z2075 u38 38),(R Z7293 u16 16),(R Z2075 u38 38),(R Z2075 u38 38)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z273 u38 38),Z4720,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u87 Z1175 87),(R (R Z6448 u64 64) u128 128),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2249 43),Z7413,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4921,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1421 27),Z6844,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2490 49),Z7648,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3463⟩,⟨⟨(R Z696 u30 30),(R Z5161 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1856,(R Z7007 u30 30),Z1856,Z1856⟩,(R u124 Z2665 124),Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1037,Z5803,Z1037,Z1037⟩,⟨Z2100,(R Z7310 u16 16),Z2100,Z2100⟩,(R u113 Z2921 113)⟩,⟨⟨(R u87 Z332 87),(R Z4759 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1213,Z1213⟩,⟨(R u45 Z2308 45),(R Z7444 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3211⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4960,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R u93 Z1516 93) u95 95),Z6913,(R (R u93 Z1516 93) u95 95),(R (R u93 Z1516 93) u95 95)⟩,⟨(R u113 Z2517 113),(R Z7703 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨(R u96 Z820 96),(R Z5192 u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7174 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2726 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5293,Z936,Z936⟩,⟨(R u102 Z1993 102),(R (R Z7226 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2792⟩,⟨⟨Z178,Z4310,Z178,Z178⟩,⟨Z1102,Z5871,Z1102,Z1102⟩,⟨Z2206,(R Z7339 u16 16),Z2206,Z2206⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R Z375 u16 16),Z4798,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u96 Z1244 96),(R (R Z6763 u64 64) u128 128),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u45 Z2335 45),(R Z7569 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩,⟨⟨Z593,Z5049,Z593,Z593⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6958 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7778 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4096,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5322,Z1002,Z1002⟩,⟨Z2049,(R (R Z7256 u64 64) u128 128),Z2049,Z2049⟩,Z2841⟩,⟨⟨(R u65 Z225 65),Z4668,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1134,Z1134⟩,⟨(R u107 Z2235 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩,⟨⟨Z398,Z4899,Z398,Z398⟩,⟨(R u27 Z1361 27),Z6801,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7617 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3432⟩,⟨⟨(R u45 Z622 45),(R Z5084 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1815 107),Z6982,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5492,Z1025,Z1025⟩,⟨(R u102 Z2079 102),(R Z7297 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2870⟩,⟨⟨(R Z294 u78 78),Z4735,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1181 87),(R Z6460 u30 30),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7422 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3191⟩,⟨⟨(R u26 Z469 26),Z4931,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u124 (R u96 Z1458 96) 124),(R (R Z6873 u64 64) u128 128),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R u49 Z2505 49),(R Z7654 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨(R Z747 u16 16),(R Z5174 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1873,(R (R Z7033 u64 64) u128 128),Z1873,Z1873⟩,(R u124 Z2672 124),Z3794⟩⟩,⟨⟨⟨Z139,Z4230,Z139,Z139⟩,⟨Z1042,Z5813,Z1042,Z1042⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨(R u87 Z342 87),(R Z4764 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R Z6710 u64 64) u128 128),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R u109 Z2313 109),(R Z7457 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3237⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4965,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1554 93),(R Z6918 u16 16),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2523 49),Z7714,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3545⟩,⟨⟨(R Z825 u78 78),Z5203,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1931 109),(R Z7178 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2757 u38 38),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3976,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5299,Z989,Z989⟩,⟨Z2006,Z7231,Z2006,Z2006⟩,(R Z2810 u23 23)⟩,⟨⟨Z187,Z4351,Z187,Z187⟩,⟨Z1111,Z6052,Z1111,Z1111⟩,⟨(R u43 Z2222 43),(R Z7346 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3080 124)⟩,⟨⟨Z381,Z4808,Z381,Z381⟩,⟨Z1254,(R Z6767 u16 16),Z1254,Z1254⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3375⟩,⟨⟨Z603,Z5056,Z603,Z603⟩,⟨(R Z1756 u38 38),(R Z6962 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2579 49),(R Z7792 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1006,Z5384,Z1006,Z1006⟩,⟨Z2057,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2057,Z2057⟩,Z2847⟩,⟨⟨(R u65 Z237 65),Z4689,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,(R Z6316 u30 30),Z1139,Z1139⟩,⟨(R u107 Z2239 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z404,(R Z4906 u78 78),Z404,Z404⟩,⟨(R u27 Z1371 27),Z6818,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u109 Z659 109),(R Z5095 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),Z6990,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2650 u60 60),Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4172 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z5497,Z1029,Z1029⟩,⟨(R u102 Z2086 102),(R Z7301 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2879⟩,⟨⟨Z309,Z4745,Z309,Z309⟩,⟨(R u87 Z1190 87),(R (R Z6530 u64 64) u128 128),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2275 107),Z7429,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3203⟩,⟨⟨(R u26 Z476 26),Z4936,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1499 93),(R Z6901 u16 16),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),Z7669,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨Z752,(R Z5179 u78 78),Z752,Z752⟩,⟨Z1882,(R Z7053 u16 16),Z1882,Z1882⟩,(R u49 Z2688 49),Z3810⟩⟩,⟨⟨⟨Z159,Z4236,Z159,Z159⟩,⟨(R Z1067 u29 29),Z5842,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2175,(R (R Z7323 u16 16) u30 30),Z2175,Z2175⟩,(R u26 Z2964 26)⟩,⟨⟨Z348,Z4775,Z348,Z348⟩,⟨(R Z1227 u32 32),Z6720,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 Z2319 109),(R (R Z7473 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u107 Z547 107),Z5025,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 Z1663 96),(R Z6925 u16 16),(R u96 Z1663 96),(R u96 Z1663 96)⟩,⟨(R u49 Z2528 49),Z7728,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3551⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5215,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1979 102),(R Z7185 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u102 Z2768 102),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5305,Z993,Z993⟩,⟨Z2021,(R (R Z7237 u64 64) u128 128),Z2021,Z2021⟩,Z2819⟩,⟨⟨Z191,Z4366,Z191,Z191⟩,⟨Z1122,(R Z6172 u16 16),Z1122,Z1122⟩,⟨(R u107 Z2226 107),(R Z7357 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3094 124)⟩,⟨⟨Z386,Z4870,Z386,Z386⟩,⟨(R u26 Z1311 26),(R Z6775 u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3384⟩,⟨⟨Z609,(R Z5067 u78 78),Z609,Z609⟩,⟨(R u102 Z1774 102),(R (R Z6970 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2591 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5410,Z1016,Z1016⟩,⟨Z2067,Z7288,Z2067,Z2067⟩,Z2856⟩,⟨⟨Z268,Z4696,Z268,Z268⟩,⟨Z1144,Z6404,Z1144,Z1144⟩,⟨(R u43 Z2243 43),Z7406,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z429,(R Z4916 u78 78),Z429,Z429⟩,⟨(R u27 Z1386 27),Z6832,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R Z2482 u128 128),Z7639,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3456⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5100 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1841,(R (R Z7000 u64 64) u128 128),Z1841,Z1841⟩,(R Z2654 u60 60),Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,Z5502,Z1033,Z1033⟩,⟨(R u102 Z2090 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R Z2890 u128 128)⟩,⟨⟨Z328,Z4750,Z328,Z328⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z6586 u30 30),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u45 Z2299 45),Z7434,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4948,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u93 Z1510 93),Z6907,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u113 Z2513 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨(R Z776 u95 95),(R Z5185 u78 78),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1886,Z7123,Z1886,Z1886⟩,(R u113 Z2713 113),Z3817⟩⟩,⟨⟨⟨Z163,Z4250,Z163,Z163⟩,⟨(R u93 Z1076 93),Z5855,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2195,(R Z7330 u16 16),Z2195,Z2195⟩,Z2978⟩,⟨⟨Z357,Z4780,Z357,Z357⟩,⟨(R u87 Z1231 87),(R Z6732 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2324 109),(R (R Z7488 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3322⟩,⟨⟨Z565,Z5038,Z565,Z565⟩,⟨(R (R u96 (R Z1673 u95 95) 96) u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R u96 (R Z1673 u95 95) 96) u128 128),(R (R u96 (R Z1673 u95 95) 96) u128 128)⟩,⟨(R u113 Z2549 113),(R Z7739 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u26 Z894 26),Z5220,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u102 Z1984 102),(R Z7193 u30 30),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R u102 Z2774 102),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,Z5283,Z932,Z932⟩,⟨(R u102 Z1990 102),Z7220,(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2782⟩,⟨⟨Z172,Z4296,Z172,Z172⟩,⟨Z1098,Z5864,Z1098,Z1098⟩,⟨Z2203,(R Z7336 u16 16),Z2203,Z2203⟩,Z2999⟩,⟨⟨Z366,Z4794,Z366,Z366⟩,⟨(R u87 Z1237 87),(R Z6755 u30 30),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2330 45),(R (R Z7563 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3351⟩,⟨⟨(R Z588 u16 16),Z5045,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6937 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z5318,Z999,Z999⟩,⟨Z2046,(R (R Z7247 u64 64) u128 128),Z2046,Z2046⟩,(R u87 Z2833 87)⟩,⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,(R Z6234 u16 16),Z1131,Z1131⟩,⟨(R u107 Z2232 107),(R (R (R (R Z7376 u16 16) u64 64) u95 95) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3102 124)⟩,⟨⟨Z394,Z4894,Z394,Z394⟩,⟨(R u26 Z1322 26),Z6788,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7603 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3394⟩,⟨⟨Z616,(R Z5073 u78 78),Z616,Z616⟩,⟨(R u43 Z1793 43),Z6978,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2613 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4126 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1022,Z5480,Z1022,Z1022⟩,⟨(R u102 Z2076 102),(R Z7294 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u102 Z277 102),Z4732,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1177 87),Z6452,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2251 43),(R Z7414 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4922,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1427 26),(R (R Z6847 u64 64) u128 128),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u49 Z2491 49),Z7650,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3464⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5163 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1858,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1858,Z1858⟩,Z2667,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,Z5805,Z1038,Z1038⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7315 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z334 87),(R Z4761 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1217,(R (R Z6669 u64 64) u128 128),Z1217,Z1217⟩,⟨(R u45 Z2309 45),(R Z7445 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4961,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R u93 Z1518 93) u95 95),Z6915,(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u113 Z2518 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3524⟩,⟨⟨Z821,Z5193,Z821,Z821⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7175 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2731,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),Z5296,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1994 102),Z7227,(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2795⟩,⟨⟨Z181,Z4333,Z181,Z181⟩,⟨Z1105,Z5964,Z1105,Z1105⟩,⟨(R u43 Z2212 43),(R Z7341 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z377 u16 16),Z4804,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1245 96),(R Z6764 u16 16),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2336 45),Z7571,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩,⟨⟨Z596,Z5050,Z596,Z596⟩,⟨Z1731,Z6959,Z1731,Z1731⟩,⟨(R u113 Z2558 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z5323,Z1003,Z1003⟩,⟨Z2054,(R (R Z7257 u30 30) u95 95),Z2054,Z2054⟩,Z2843⟩,⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1136,Z6300,Z1136,Z1136⟩,⟨(R u107 Z2236 107),(R Z7388 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z400,Z4900,Z400,Z400⟩,⟨(R u27 Z1362 27),Z6807,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2435,Z7623,Z2435,Z2435⟩,Z3433⟩,⟨⟨(R u45 Z625 45),(R Z5086 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1818 107),Z6985,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4164 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,Z5493,Z1026,Z1026⟩,⟨Z2080,(R (R Z7298 u16 16) u30 30),Z2080,Z2080⟩,Z2872⟩,⟨⟨Z300,Z4736,Z300,Z300⟩,⟨(R u87 Z1184 87),(R (R Z6492 u64 64) u128 128),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2272 107),Z7423,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3193⟩,⟨⟨(R u26 Z471 26),Z4932,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u124 Z1459 124),(R (R Z6880 u64 64) u128 128),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2506 113),(R Z7656 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨(R Z748 u16 16),(R Z5176 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1875,(R (R Z7036 u64 64) u128 128),Z1875,Z1875⟩,(R u124 Z2674 124),Z3795⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨(R (R Z1063 u23 23) u29 29),Z5816,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7320 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u87 Z343 87),(R Z4766 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1224 u23 23),(R (R Z6712 u64 64) u128 128),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 Z2315 109),(R Z7459 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5022,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u96 Z1560 96),(R Z6919 u16 16),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u49 Z2525 49),Z7718,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1972 102),(R Z7181 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2759 u38 38),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3980 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z5301,Z990,Z990⟩,⟨Z2017,Z7233,Z2017,Z2017⟩,Z2815⟩,⟨⟨Z188,Z4352,Z188,Z188⟩,⟨Z1114,Z6056,Z1114,Z1114⟩,⟨(R u43 Z2223 43),(R Z7348 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3082 124)⟩,⟨⟨Z382,Z4809,Z382,Z382⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6768 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2358 109),Z7581,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3378⟩,⟨⟨Z605,(R Z5058 u78 78),Z605,Z605⟩,⟨(R u102 Z1768 102),Z6964,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2587 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4108,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1007,Z5399,Z1007,Z1007⟩,⟨Z2058,(R Z7268 u95 95),Z2058,Z2058⟩,Z2850⟩,⟨⟨Z247,Z4690,Z247,Z247⟩,⟨Z1140,Z6336,Z1140,Z1140⟩,⟨(R u107 Z2240 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z405,(R Z4912 u78 78),Z405,Z405⟩,⟨(R u27 Z1377 27),(R Z6820 u30 30),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7633,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5096 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1833,(R (R Z6991 u64 64) u128 128),Z1833,Z1833⟩,Z2651,Z3759⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4176 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5498,Z1030,Z1030⟩,⟨(R u102 Z2087 102),(R Z7302 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2882⟩,⟨⟨(R Z321 u23 23),Z4746,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R (R Z6532 u64 64) u128 128),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7430,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3204⟩,⟨⟨(R u26 Z478 26),Z4937,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1500 93),Z6904,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u113 Z2510 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨(R Z773 u95 95),(R Z5181 u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1883,(R Z7055 u16 16),Z1883,Z1883⟩,(R u49 Z2694 49),Z3811⟩⟩,⟨⟨⟨Z160,Z4240,Z160,Z160⟩,⟨(R (R Z1068 u23 23) u29 29),Z5846,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2177,(R Z7325 u16 16),Z2177,Z2177⟩,(R u26 Z2965 26)⟩,⟨⟨Z353,Z4777,Z353,Z353⟩,⟨(R u87 Z1228 87),Z6721,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 Z2320 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3317⟩,⟨⟨(R u107 Z551 107),Z5028,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1665 96),(R Z6927 u16 16),(R u96 Z1665 96),(R u96 Z1665 96)⟩,⟨(R u49 Z2529 49),(R (R Z7729 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1981 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u102 Z2770 102),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,Z5306,Z995,Z995⟩,⟨Z2022,(R Z7239 u30 30),Z2022,Z2022⟩,(R u87 Z2820 87)⟩,⟨⟨Z192,Z4368,Z192,Z192⟩,⟨Z1124,Z6208,Z1124,Z1124⟩,⟨(R u107 Z2227 107),(R Z7358 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3098 124)⟩,⟨⟨Z390,Z4874,Z390,Z390⟩,⟨(R u26 Z1315 26),(R Z6777 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7593,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3388⟩,⟨⟨Z611,(R Z5068 u78 78),Z611,Z611⟩,⟨(R u102 Z1775 102),Z6971,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2602 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,Z5411,Z1017,Z1017⟩,⟨Z2068,(R (R Z7289 u64 64) u128 128),Z2068,Z2068⟩,Z2859⟩,⟨⟨(R Z269 u38 38),Z4704,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1145,(R Z6416 u30 30),Z1145,Z1145⟩,⟨(R u43 Z2244 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),(R Z4917 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z6834,Z1413,Z1413⟩,⟨Z2483,Z7641,Z2483,Z2483⟩,Z3458⟩,⟨⟨(R Z693 u16 16),(R Z5101 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1849,(R Z7002 u30 30),Z1849,Z1849⟩,(R u124 Z2659 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4192,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,Z5504,Z1034,Z1034⟩,⟨(R u102 Z2091 102),(R Z7307 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u87 Z329 87),(R Z4751 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u45 Z2300 45),(R Z7435 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z507 u78 78),Z4951,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u93 Z1513 93) u95 95),(R Z6908 u30 30),(R (R u93 Z1513 93) u95 95),(R (R u93 Z1513 93) u95 95)⟩,⟨(R u113 Z2514 113),(R Z7688 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨(R u96 Z809 96),(R Z5186 u78 78),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1887,Z7124,Z1887,Z1887⟩,(R u113 Z2714 113),Z3818⟩⟩,⟨⟨⟨Z164,Z4252,Z164,Z164⟩,⟨(R u93 (R u87 Z1082 87) 93),Z5856,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2197,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2197,Z2197⟩,(R u124 Z2983 124)⟩,⟨⟨Z359,Z4782,Z359,Z359⟩,⟨(R u96 (R u87 Z1232 87) 96),Z6745,(R u96 (R u87 Z1232 87) 96),(R u96 (R u87 Z1232 87) 96)⟩,⟨(R u109 Z2325 109),Z7497,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨Z579,Z5040,Z579,Z579⟩,⟨(R (R u96 (R Z1674 u95 95) 96) u128 128),Z6933,(R (R u96 (R Z1674 u95 95) 96) u128 128),(R (R u96 (R Z1674 u95 95) 96) u128 128)⟩,⟨(R u113 Z2550 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨(R u26 Z901 26),Z5221,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨(R u102 Z1985 102),Z7198,(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u102 Z2776 102),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),Z5284,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u102 Z1991 102),Z7222,(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2787⟩,⟨⟨Z175,Z4300,Z175,Z175⟩,⟨Z1099,Z5865,Z1099,Z1099⟩,⟨Z2204,(R Z7337 u16 16),Z2204,Z2204⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z369,Z4795,Z369,Z369⟩,⟨(R u96 Z1238 96),Z6760,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u45 Z2332 45),Z7567,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3352⟩,⟨⟨(R Z590 u16 16),Z5046,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6942,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z4062,Z35,Z35⟩,⟨Z1000,Z5320,Z1000,Z1000⟩,⟨Z2047,(R Z7248 u30 30),Z2047,Z2047⟩,Z2834⟩,⟨⟨(R u1 Z206 1),Z4652,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1132,(R Z6236 u16 16),Z1132,Z1132⟩,⟨(R u107 Z2233 107),(R Z7379 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨Z395,Z4896,Z395,Z395⟩,⟨(R u26 Z1323 26),(R (R Z6792 u64 64) u128 128),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3399⟩,⟨⟨Z617,(R Z5082 u78 78),Z617,Z617⟩,⟨(R u43 Z1802 43),Z6980,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2614 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5488,Z1023,Z1023⟩,⟨(R u102 Z2077 102),(R Z7295 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2867⟩,⟨⟨(R u102 Z286 102),(R Z4733 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1178 87),Z6456,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2269 107),Z7419,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z459,Z4928,Z459,Z459⟩,⟨(R u96 Z1456 96),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u49 Z2495 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3465⟩,⟨⟨Z724,(R Z5164 u78 78),Z724,Z724⟩,⟨Z1862,(R (R Z7021 u64 64) u128 128),Z1862,Z1862⟩,(R u124 Z2669 124),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1040,Z5806,Z1040,Z1040⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u87 Z336 87),(R Z4762 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1220,(R (R Z6672 u64 64) u128 128),Z1220,Z1220⟩,⟨(R u45 Z2310 45),Z7449,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 Z519 43),Z4962,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 (R u93 Z1547 93) 96),(R (R Z6916 u64 64) u128 128),(R u96 (R u93 Z1547 93) 96),(R u96 (R u93 Z1547 93) 96)⟩,⟨(R u113 Z2520 113),Z7712,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3525⟩,⟨⟨(R u96 Z822 96),Z5199,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7176 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2734,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z969 87),Z5297,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1995 102),Z7228,(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2801⟩,⟨⟨Z184,Z4349,Z184,Z184⟩,⟨Z1107,Z5988,Z1107,Z1107⟩,⟨(R u43 Z2213 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z379 u16 16),Z4806,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1246,(R Z6765 u16 16),Z1246,Z1246⟩,⟨(R u45 Z2339 45),Z7574,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3372⟩,⟨⟨Z599,Z5052,Z599,Z599⟩,⟨(R Z1754 u38 38),Z6960,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2574,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2574,Z2574⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z5325,Z1004,Z1004⟩,⟨Z2055,(R Z7261 u30 30),Z2055,Z2055⟩,Z2844⟩,⟨⟨(R u65 Z227 65),Z4676,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1137,Z6304,Z1137,Z1137⟩,⟨(R u107 Z2237 107),(R Z7390 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z402,Z4903,Z402,Z402⟩,⟨(R u27 Z1365 27),Z6808,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2456 u64 64),Z7628,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3434⟩,⟨⟨(R u45 Z627 45),(R Z5087 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1819 107),Z6987,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2647,Z3724⟩⟩,⟨⟨⟨Z87,(R Z4166 u78 78),Z87,Z87⟩,⟨Z1027,Z5494,Z1027,Z1027⟩,⟨Z2081,(R (R Z7299 u16 16) u95 95),Z2081,Z2081⟩,Z2873⟩,⟨⟨Z302,Z4742,Z302,Z302⟩,⟨(R u87 Z1186 87),Z6518,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2273 107),Z7424,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3201⟩,⟨⟨Z472,Z4933,Z472,Z472⟩,⟨(R u93 Z1497 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),(R Z7658 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R Z749 u16 16),(R Z5177 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1876,Z7050,Z1876,Z1876⟩,Z2677,Z3799⟩⟩,⟨⟨⟨Z146,Z4232,Z146,Z146⟩,⟨(R (R Z1064 u23 23) u29 29),Z5839,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u87 Z345 87),(R Z4767 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1225 u23 23) u32 32),Z6714,(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨(R u109 Z2316 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u107 Z542 107),Z5023,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1591 27),(R Z6920 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2526 49),Z7723,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5206,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1973 102),(R Z7183 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u102 Z2763 102),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5302,Z991,Z991⟩,⟨Z2018,Z7234,Z2018,Z2018⟩,(R u87 Z2817 87)⟩,⟨⟨Z189,Z4362,Z189,Z189⟩,⟨(R Z1119 u30 30),Z6088,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u43 Z2224 43),(R Z7349 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3087 124)⟩,⟨⟨Z383,Z4811,Z383,Z383⟩,⟨(R u26 Z1309 26),(R Z6773 u16 16),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7583,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3380⟩,⟨⟨Z606,(R Z5064 u78 78),Z606,Z606⟩,⟨(R u102 Z1770 102),Z6967,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u49 Z2588 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4113,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z5407,Z1008,Z1008⟩,⟨Z2059,Z7274,Z2059,Z2059⟩,Z2852⟩,⟨⟨Z258,Z4691,Z258,Z258⟩,⟨Z1142,(R (R Z6346 u64 64) u128 128),Z1142,Z1142⟩,⟨(R u107 Z2241 107),Z7399,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z406,(R Z4914 u78 78),Z406,Z406⟩,⟨(R u27 Z1383 27),Z6824,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7636,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5097 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,Z6997,Z1837,Z1837⟩,(R Z2652 u60 60),Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4184 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z5499,Z1031,Z1031⟩,⟨(R u102 Z2088 102),(R Z7303 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2885⟩,⟨⟨(R Z323 u23 23),Z4747,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1195 87) u95 95),Z6556,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u107 Z2277 107),Z7432,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3205 u128 128)⟩,⟨⟨Z489,Z4946,Z489,Z489⟩,⟨(R u93 Z1501 93),Z6905,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u113 Z2511 113),Z7683,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R Z774 u95 95),(R Z5182 u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1884,(R Z7056 u16 16),Z1884,Z1884⟩,(R u113 Z2708 113),Z3813⟩⟩,⟨⟨⟨Z161,Z4246,Z161,Z161⟩,⟨(R u93 (R u87 Z1070 87) 93),Z5849,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z2178,(R Z7327 u16 16),Z2178,Z2178⟩,(R u124 Z2973 124)⟩,⟨⟨Z354,Z4778,Z354,Z354⟩,⟨(R u96 (R u87 Z1229 87) 96),(R Z6722 u30 30),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,⟨(R u109 Z2321 109),Z7484,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3319⟩,⟨⟨(R u107 Z556 107),Z5036,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1668 96),(R Z6928 u16 16),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u49 Z2530 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5217,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1982 102),Z7189,(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u102 Z2772 102),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,Z5308,Z996,Z996⟩,⟨Z2032,Z7241,Z2032,Z2032⟩,(R u87 Z2822 87)⟩,⟨⟨Z193,Z4600,Z193,Z193⟩,⟨Z1125,Z6216,Z1125,Z1125⟩,⟨(R u107 Z2228 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z391,Z4889,Z391,Z391⟩,⟨(R u26 Z1316 26),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7596 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3390⟩,⟨⟨Z612,(R Z5069 u78 78),Z612,Z612⟩,⟨Z1781,Z6972,Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5475,Z1018,Z1018⟩,⟨Z2069,(R (R Z7291 u64 64) u128 128),Z2069,Z2069⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z271 u38 38),Z4706,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1146,Z6436,Z1146,Z1146⟩,⟨(R u43 Z2246 43),Z7411,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3158⟩,⟨⟨(R u65 Z437 65),(R Z4919 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 (R u26 Z1415 26) 27),Z6835,(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R Z2484 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3460⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5158 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1850,(R Z7003 u30 30),Z1850,Z1850⟩,(R u124 Z2662 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4193,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,Z5505,Z1035,Z1035⟩,⟨Z2092,(R Z7308 u16 16),Z2092,Z2092⟩,(R Z2892 u128 128)⟩,⟨⟨Z330,(R Z4752 u78 78),Z330,Z330⟩,⟨(R (R u87 Z1200 87) u95 95),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨(R u45 Z2301 45),Z7440,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3209⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4957,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R u93 Z1514 93) u95 95),Z6910,(R (R u93 Z1514 93) u95 95),(R (R u93 Z1514 93) u95 95)⟩,⟨(R u113 Z2515 113),Z7693,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨(R u96 Z811 96),(R Z5188 u78 78),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1888,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1888,Z1888⟩,(R u113 Z2718 113),Z3821⟩⟩,⟨⟨⟨Z165,Z4254,Z165,Z165⟩,⟨(R u93 (R u87 Z1083 87) 93),Z5858,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2200,(R Z7332 u16 16),Z2200,Z2200⟩,(R u124 Z2984 124)⟩,⟨⟨Z360,Z4783,Z360,Z360⟩,⟨(R u87 Z1233 87),(R Z6748 u16 16),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 Z2326 109),Z7507,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3327⟩,⟨⟨Z585,Z5041,Z585,Z585⟩,⟨(R (R u96 (R Z1675 u95 95) 96) u128 128),Z6934,(R (R u96 (R Z1675 u95 95) 96) u128 128),(R (R u96 (R Z1675 u95 95) 96) u128 128)⟩,⟨(R u113 Z2551 113),(R (R (R Z7747 u64 64) u95 95) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z906,Z5279,Z906,Z906⟩,⟨(R u102 Z1987 102),(R (R Z7201 u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2777 102),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24613 ok24613)
