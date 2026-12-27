import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s15378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112162266251316) (lf 57349) (lf 57349)) (lf 12685058197) (lf 1990887) (lf 3359031)) (node (node (lf 13758734481) (lf 100063611977782) (lf 13758734481) (lf 13758734481)) (lf 565315) (lf 16040943787) (lf 3441023)) (node (node (lf 118757323341960) (lf 140752455172156) (lf 118757323341960) (lf 118757323341960)) (lf 61028331806735) (lf 132507057856721) (lf 7822131135164449013776)) (node (node (lf 11611234469) (lf 8781587032269226901566) (lf 11611234469) (lf 11611234469)) (lf 1777863) (lf 9445872513900345000124) (lf 116554675683356))) (node (node (node (lf 7158066364012550996100) (lf 131955086458956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1499317) (lf 6778560549) (lf 3375445)) (node (node (lf 96217938927759) (lf 116561118429268) (lf 96217938927759) (lf 96217938927759)) (lf 8412670172895966150788) (lf 139104127590573) (lf 13087522846)) (node (node (lf 8191210140077751713934) (lf 8707628904894762926116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535523156041) (lf 68727329169461) (lf 1135012668878323728)) (node (lf 61026184060943) (lf 1007709) (lf 141304359002353) (lf 113260301500446))) (node (node (node (lf 2617319431) (lf 900825490267897902) (lf 2617319431) (lf 2617319431)) (lf 33538661785629) (lf 16040927463) (lf 3211625)) (node (node (lf 5436219409) (lf 8855365009061525962828) (lf 5436219409) (lf 5436219409)) (lf 128107132035269) (lf 140203907735783) (lf 107215270084660)) (node (node (lf 1026915284114751620) (lf 1153055656166457382) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 132505178595529) (lf 16577880247) (lf 786460)) (node (lf 1071961176664227982) (lf 6510321749) (lf 3162383) (lf 9371756724247253647390))) (node (node (node (lf 13490004103) (lf 918833286473154612) (lf 13490004103) (lf 13490004103)) (lf 12953575607) (lf 1080992019110461640) (lf 3375481)) (node (node (lf 12147925125) (lf 1004400584444756004) (lf 12147925125) (lf 12147925125)) (lf 13758980235) (lf 62129856946281) (lf 138551552901244)) (node (node (lf 11745468587) (lf 140753461166128) (lf 11745468587) (lf 11745468587)) (lf 1728659) (lf 2072827) (lf 12885688348)) (node (lf 1482805) (lf 1040479) (lf 3162407) (lf 918821193455861790)))) (node (node (node (node (lf 1138821) (lf 139650191573046) (lf 1138821) (lf 1138821)) (lf 16443154581) (lf 1925315) (lf 3195205)) (node (node (lf 112161729937546) (lf 927851487286640712) (lf 112161729937546) (lf 112161729937546)) (lf 1613893) (lf 68727060930605) (lf 878288798419763216)) (node (node (lf 1302683) (lf 1153024867827154952) (lf 1302683) (lf 1302683)) (lf 100949364644900102929465358) (lf 1153054011731804368) (lf 112159850332176)) (node (node (lf 12684992677) (lf 1153052360450097232) (lf 12684992677) (lf 12684992677)) (lf 1630359) (lf 2089087) (lf 138546787385372))) (node (node (node (lf 4630814725) (lf 16107044960) (lf 4630814725) (lf 4630814725)) (lf 12685041835) (lf 15638241445) (lf 3539285)) (node (node (lf 96217938911367) (lf 139650862661728) (lf 96217938911367) (lf 96217938911367)) (lf 13490512007) (lf 8855504637150434525356) (lf 927848736225869854)) (node (node (lf 6509797393) (lf 1062939679261065252) (lf 6509797393) (lf 6509797393)) (lf 62127843434569) (lf 139104664330421) (lf 105563719712796)) (node (lf 105015105904807) (lf 104576584825608356753915930) (lf 141304291885296) (lf 10604183582))) (node (node (node (lf 11208302727) (lf 1080969475363045422) (lf 11208302727) (lf 11208302727)) (lf 12953559221) (lf 16577847527) (lf 3178861)) (node (node (lf 14026940553) (lf 1080977167783559246) (lf 14026940553) (lf 14026940553)) (lf 128107132035209) (lf 140203907735727) (lf 112163072270412)) (node (node (lf 10846928735012479320070) (lf 8707709972986590625834) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 114912724066449) (lf 1144050111280365750) (lf 17046683676)) (node (lf 1369155862660497452) (lf 6241820749) (lf 3391773) (lf 8855256897381701435422))) (node (node (node (lf 1138699) (lf 1135006070466150452) (lf 1138699) (lf 1138699)) (lf 106115691307167) (lf 7449976939) (lf 3506553)) (node (node (lf 3691241495) (lf 122606955397162) (lf 3691241495) (lf 3691241495)) (lf 1679437) (lf 62129856913457) (lf 13087211616)) (node (node (lf 8633859947400709554314) (lf 8560145037491505184828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102762974726248130400632852) (lf 2056435) (lf 918844280247222300)) (node (lf 29140480991253) (lf 1826975) (lf 3326247) (lf 1134993975838244894)))) (node (node (node (node (lf 1138823) (lf 16107700336) (lf 1138823) (lf 1138823)) (lf 30239992635415) (lf 7315726437) (lf 3375433)) (node (node (lf 43433863667727) (lf 1144024269400817736) (lf 43433863667727) (lf 43433863667727)) (lf 97926681115943859833552900) (lf 110016382146554406048989228) (lf 107212987154460)) (node (node (lf 6241624093) (lf 1153011674492731412) (lf 6241624093) (lf 6241624093)) (lf 131405532717199) (lf 16577880243) (lf 810727104206766096)) (node (lf 26941189349415) (lf 5973385289) (lf 14093884494345342271550) (lf 139646433427484))) (node (node (node (lf 13221568645) (lf 16107110512) (lf 13221568645) (lf 13221568645)) (lf 16845889707) (lf 16443547845) (lf 3375457)) (node (node (lf 7600842263877932630150) (lf 1144052856703139964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 57729796874309) (lf 69826572574799) (lf 1144021518340046878)) (node (node (lf 1351843) (lf 8707709969688055742500) (lf 1351843) (lf 1351843)) (lf 53331750395977) (lf 1135041812513849524) (lf 11677319196)) (node (lf 131403384971407) (lf 1810587) (lf 141304157569216) (lf 864786796570329118))) (node (node (node (lf 7305658333200028598407) (lf 918829987938271278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16980091061) (lf 1908841) (lf 3342701)) (node (node (lf 12013707411) (lf 1135039055815114848) (lf 12013707411) (lf 12013707411)) (lf 8560226109437932765320) (lf 140203773255855) (lf 116561118781524)) (node (node (lf 819750800901554310) (lf 1153052357899960362) (lf 819750800901554310) (lf 819750800901554310)) (lf 941365585509941392) (lf 13872496543863466164312) (lf 918833285130780700)) (node (lf 1369155862660481040) (lf 6241755165) (lf 3359007) (lf 918839887703670814))) (node (node (node (lf 1400971) (lf 1080969475899916342) (lf 1400971) (lf 1400971)) (lf 17114325175) (lf 7449960491) (lf 3391869)) (node (node (lf 1499287) (lf 130856849883184) (lf 1499287) (lf 1499287)) (lf 15906480331) (lf 62129722499121) (lf 918813493921284112)) (node (node (lf 59926672416811) (lf 1153035866433257532) (lf 59926672416811) (lf 59926672416811)) (lf 9003002018649834406036) (lf 14020088513050675347516) (lf 954875276826345500)) (node (lf 64325524299813) (lf 876647) (lf 3309867) (lf 11543511084)))) (node (node (node (node (lf 1204363) (lf 131954818023496) (lf 1204363) (lf 1204363)) (lf 12282388647) (lf 7315693637) (lf 3490125)) (node (node (lf 113809185431691) (lf 113262583545934) (lf 113809185431691) (lf 113809185431691)) (lf 125908377247941) (lf 139104396091621) (lf 113262784528412)) (node (node (lf 999886538786652302) (lf 1153051256911921172) (lf 999886538786652302) (lf 999886538786652302)) (lf 8781650092566125297806) (lf 68727597867123) (lf 954868683783176208)) (node (lf 26941189316623) (lf 8120901705) (lf 9445881521099733975230) (lf 100066161770526))) (node (node (node (lf 11074183301) (lf 8855355984270085161004) (lf 11074183301) (lf 11074183301)) (lf 1126004373065121946) (lf 7047274535) (lf 3490145)) (node (node (lf 3288473615) (lf 927851480844189768) (lf 3288473615) (lf 3288473615)) (lf 99135754527527676485877768) (lf 110620845065368920025317422) (lf 16107044931)) (node (node (lf 1351717) (lf 1153051257985663012) (lf 1351717) (lf 1351717)) (lf 62128917192777) (lf 8523817079) (lf 13422362652)) (node (lf 855780147877691534) (lf 1663131) (lf 3211529) (lf 810734800788160542))) (node (node (node (lf 1188989884648439812) (lf 819754094670823476) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 34638307647519) (lf 132506789404873) (lf 3441009)) (node (node (lf 46732801187861) (lf 122605076348942) (lf 46732801187861) (lf 46732801187861)) (lf 5302231115) (lf 9372026984762365821102) (lf 131954483134576)) (node (node (lf 8486322024707295297670) (lf 140750105313328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 696403) (lf 8523849851) (lf 100062001020956)) (node (lf 12148170899) (lf 16980353229) (lf 3227941) (lf 1080969474289303582))) (node (node (node (lf 11611021451) (lf 918834385984782390) (lf 11611021451) (lf 11611021451)) (lf 12953575613) (lf 15906726091) (lf 3506557)) (node (node (lf 1237141) (lf 1099000917242314812) (lf 1237141) (lf 1237141)) (lf 15906480325) (lf 132507192107241) (lf 86871082516496)) (node (node (lf 33538393350181) (lf 1153055657642852412) (lf 33538393350181) (lf 33538393350181)) (lf 974937) (lf 141304224719085) (lf 113256140750876)) (node (lf 12148170901) (lf 1990885) (lf 3244337) (lf 112161863598126))))) (node (node (node (node (node (lf 90117) (lf 12080382004) (lf 90117) (lf 90117)) (lf 16443220149) (lf 1892547) (lf 3424567)) (node (node (lf 94567664795780) (lf 1135007169977778230) (lf 94567664795780) (lf 94567664795780)) (lf 1614019) (lf 16846250155) (lf 3473791)) (node (node (lf 2080612379) (lf 140753327874156) (lf 2080612379) (lf 2080612379)) (lf 61028197523471) (lf 1153054011731837160) (lf 711647914015047696)) (node (node (lf 130303739125925) (lf 1153051259730493502) (lf 130303739125925) (lf 130303739125925)) (lf 1777815) (lf 9445872513899808129212) (lf 1080980466318344220))) (node (node (node (lf 2483101701) (lf 13825212494) (lf 2483101701) (lf 2483101701)) (lf 1581239) (lf 15906709733) (lf 3391829)) (node (node (lf 113810124972175) (lf 1144030866470584404) (lf 113810124972175) (lf 113810124972175)) (lf 5302198343) (lf 139104127393965) (lf 105564056305694)) (node (node (lf 2080612369) (lf 1153014974101405732) (lf 2080612369) (lf 2080612369)) (lf 53331750412365) (lf 139104664576213) (lf 1144019868133081104)) (node (lf 61026049810471) (lf 1007699) (lf 141304359002305) (lf 116558836432926))) (node (node (node (lf 2617368583) (lf 918839888777412654) (lf 2617368583) (lf 2617368583)) (lf 68723570810925) (lf 16577798375) (lf 3228009)) (node (node (lf 9731956873) (lf 1080976068271931468) (lf 9731956873) (lf 9731956873)) (lf 114912455598217) (lf 132507192058063) (lf 107215270101046)) (node (node (lf 1026919682161262724) (lf 846770192460939306) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 114912858284177) (lf 17114783975) (lf 16107044892)) (node (lf 62125695688749) (lf 6510321741) (lf 3293455) (lf 864791194616905758))) (node (node (node (lf 9731907717) (lf 9298077846437966217268) (lf 9731907717) (lf 9731907717)) (lf 12953575599) (lf 128108541542600) (lf 3408249)) (node (node (lf 14295408773) (lf 1004406082002976804) (lf 14295408773) (lf 14295408773)) (lf 15772278987) (lf 62129856946257) (lf 139650862964862)) (node (node (lf 11611234443) (lf 140753863868464) (lf 11611234443) (lf 11611234443)) (lf 1744981) (lf 17114816755) (lf 12885884956)) (node (lf 33538661834789) (lf 778271) (lf 3211559) (lf 927828392710619166)))) (node (node (node (node (lf 1204357) (lf 13423345736) (lf 1204357) (lf 1204357)) (lf 134702859460757) (lf 1925283) (lf 3227973)) (node (node (lf 112161729888388) (lf 954873085050912840) (lf 112161729888388) (lf 112161729888388)) (lf 46734412161093) (lf 62129722466349) (lf 105564056190992)) (node (node (lf 1269907) (lf 7674701293364533772296) (lf 1269907) (lf 1269907)) (lf 100949364644900102929432590) (lf 1153054011597586640) (lf 9664462864)) (node (node (lf 15906218149) (lf 1153051262549065832) (lf 15906218149) (lf 15906218149)) (lf 9076798002143725928598) (lf 14093884496544902529118) (lf 139646433230876))) (node (node (node (lf 1122437) (lf 983136) (lf 1122437) (lf 1122437)) (lf 12684976283) (lf 16443613413) (lf 3359063)) (node (node (lf 113811198828687) (lf 1144046259633373296) (lf 113811198828687) (lf 113811198828687)) (lf 13893165191) (lf 9298240007368015970476) (lf 107212987695134)) (node (node (lf 303139) (lf 140748494602276) (lf 303139) (lf 303139)) (lf 44535523123217) (lf 134705544077493) (lf 86867861291036)) (node (lf 96218744414351) (lf 1827037) (lf 141304291885248) (lf 138549069316126))) (node (node (node (lf 11208351879) (lf 105564794191918) (lf 11208351879) (lf 11208351879)) (lf 12953559213) (lf 16040911015) (lf 3195245)) (node (node (lf 114358941237384) (lf 113257751511118) (lf 114358941237384) (lf 114358941237384)) (lf 128107668906121) (lf 132507191861423) (lf 112163273834572)) (node (node (lf 10847144907794593103878) (lf 1153024870108856362) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 132505178579089) (lf 13872496543863466164312) (lf 1080958476085461020)) (node (lf 11216124826914795126800) (lf 8389369941) (lf 3440925) (lf 9297978755151535980574))) (node (node (node (lf 2885804043) (lf 1144013269855109172) (lf 2885804043) (lf 2885804043)) (lf 140200686117039) (lf 8255283307) (lf 3187075)) (node (node (lf 1237139) (lf 1004406082405629994) (lf 1237139) (lf 1237139)) (lf 59928820162629) (lf 62129856716849) (lf 9663905808)) (node (node (lf 1417261) (lf 8707718990081450033212) (lf 1417261) (lf 1417261)) (lf 134704470204565) (lf 2056427) (lf 927851479636181020)) (node (lf 64324987412517) (lf 12986944728738600517712) (lf 3162411) (lf 1080950780041494558)))) (node (node (node (node (lf 1204359) (lf 1572984) (lf 1204359) (lf 1204359)) (lf 34638307581975) (lf 7047258181) (lf 3375437)) (node (node (lf 81605370723237347941498886) (lf 927853686309896268) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 117111747322053) (lf 110016824881924623227781164) (lf 1335324)) (node (node (lf 10478164998020038606868) (lf 140747420860436) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 131405532684431) (lf 16846315699) (lf 864791193677381648)) (node (lf 26941189349391) (lf 8120901717) (lf 141304358985975) (lf 94568603549726))) (node (node (node (lf 1220741) (lf 138554572243056) (lf 1220741) (lf 1220741)) (lf 855787295240175770) (lf 16443547813) (lf 3408225)) (node (node (lf 7600842271574514024582) (lf 7600977402648716738632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 44535120437257) (lf 69826572574767) (lf 1573027)) (node (node (lf 1368227) (lf 1153024869706203172) (lf 1368227) (lf 1368227)) (lf 62127843418185) (lf 1103514964915290292) (lf 12080021532)) (node (lf 105015105872015) (lf 2056415) (lf 3252619) (lf 6715425577628246376478))) (node (node (node (lf 1122313) (lf 927837187193028654) (lf 1122313) (lf 1122313)) (lf 16980091053) (lf 66528037642313) (lf 3162479)) (node (node (lf 12013723795) (lf 138546787582048) (lf 12013723795) (lf 12013723795)) (lf 8560262138234951729288) (lf 9372026984762366017742) (lf 116561320345684)) (node (node (lf 1035927981531652258) (lf 140749434142768) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1080978823360118928) (lf 1693419988264484952) (lf 1080962874132037660)) (node (lf 1466419) (lf 8389369885) (lf 3473695) (lf 927847086958428190))) (node (node (node (lf 1663115) (lf 105565331062838) (lf 1663115) (lf 1663115)) (lf 12819226783) (lf 7181262891) (lf 3416479)) (node (node (lf 10671546515) (lf 17181696048) (lf 10671546515) (lf 10671546515)) (lf 130306155323589) (lf 62129454063665) (lf 927820693310242832)) (node (node (lf 33538124898341) (lf 1153049060572987452) (lf 33538124898341) (lf 33538124898341)) (lf 9002984002601856041108) (lf 14020088513050675216444) (lf 1080976068271767580)) (node (lf 11363716799950764670996) (lf 106994141370981130044981282) (lf 3326251) (lf 98967723868206)))) (node (node (node (node (lf 1335435) (lf 113263388508236) (lf 1335435) (lf 1335435)) (lf 12282388631) (lf 7315693605) (lf 3539277)) (node (node (lf 87420906365063) (lf 1135020368680943694) (lf 87420906365063) (lf 87420906365063)) (lf 117111747289221) (lf 132507057823949) (lf 13087014940)) (node (node (lf 999903581552459926) (lf 1153012775078117412) (lf 999903581552459926) (lf 999903581552459926)) (lf 8781650092566125265038) (lf 68727597867093) (lf 105562780729360)) (node (lf 61026184060967) (lf 14564368585) (lf 9445881521099197104318) (lf 12886196254))) (node (node (node (lf 13221666949) (lf 8855364991469339918380) (lf 13221666949) (lf 13221666949)) (lf 1126003272882405530) (lf 7449927719) (lf 3514795)) (node (node (lf 44533509398543) (lf 8855365006862502707272) (lf 44533509398543) (lf 44533509398543)) (lf 128107132035271) (lf 140203907735787) (lf 105564794544174)) (node (node (lf 10773132750418740527108) (lf 1153052357497307172) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62128917192721) (lf 8121147447) (lf 13690830876)) (node (lf 1071961176664260774) (lf 2056347) (lf 3227913) (lf 8855247890182446678046))) (node (node (node (lf 1188989885118226438) (lf 105565196845108) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 69823216672815) (lf 132506789388489) (lf 3457393)) (node (node (lf 10182836931262867980292) (lf 1071979316391034894) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 5167996939) (lf 9372026984762097385646) (lf 12886237304)) (node (node (lf 10994466657705893576714) (lf 1062953972912341040) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1745107) (lf 17114833147) (lf 1080963973643681820)) (node (lf 12282388627) (lf 138553297895628) (lf 3260709) (lf 105563720450078))) (node (node (node (lf 13758505099) (lf 9298077847537477845046) (lf 13758505099) (lf 13758505099)) (lf 17248559295) (lf 15906726059) (lf 3359103)) (node (node (lf 1237129) (lf 140750105501756) (lf 1237129) (lf 1237129)) (lf 15906611405) (lf 141303419363565) (lf 6641539514444890226704)) (node (node (lf 59926672416805) (lf 7674728344649111994430) (lf 59926672416805) (lf 59926672416805)) (lf 729111) (lf 141304224719069) (lf 1080977167783411740)) (node (lf 16443154611) (lf 1876163) (lf 3309873) (lf 11677728814))))) (node (node (node (node (node (lf 90119) (lf 138550545711156) (lf 90119) (lf 90119)) (lf 12148056213) (lf 1892515) (lf 3350935)) (node (node (lf 112159850840196) (lf 1144014369366736950) (lf 112159850840196) (lf 112159850840196)) (lf 1630403) (lf 1941613) (lf 3506559)) (node (node (lf 10671579283) (lf 140753462091886) (lf 10671579283) (lf 10671579283)) (lf 100949364644900102929465414) (lf 1085498367919587536) (lf 98965710602256)) (node (node (lf 12684992683) (lf 1153055657777070142) (lf 12684992683) (lf 12684992683)) (lf 1827015) (lf 9335178535360133824700) (lf 116556286296092))) (node (node (node (lf 4630585349) (lf 14227865684) (lf 4630585349) (lf 4630585349)) (lf 1581237) (lf 16443580645) (lf 3424597)) (node (node (lf 113811198713999) (lf 12885885024) (lf 113811198713999) (lf 113811198713999)) (lf 13893181639) (lf 9298240007368016167116) (lf 107215269904414)) (node (node (lf 6509813789) (lf 846766893926055972) (lf 6509813789) (lf 6509813789)) (lf 62127843434573) (lf 139104664461525) (lf 954842292282884112)) (node (lf 61026049810447) (lf 1007691) (lf 141304358904001) (lf 10603986974))) (node (node (node (lf 4765048839) (lf 927847088032170030) (lf 4765048839) (lf 4765048839)) (lf 68723570810909) (lf 15638257863) (lf 3309929)) (node (node (lf 14026940559) (lf 112158239883340) (lf 14026940559) (lf 14026940559)) (lf 128106595131529) (lf 132507192058031) (lf 109964049014856)) (node (node (lf 8412526040113556504708) (lf 1062942977795948586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 132505178595473) (lf 17114783927) (lf 983068)) (node (lf 62125695672337) (lf 8389402717) (lf 3277077) (lf 7379517371482252951582))) (node (node (node (lf 13490069641) (lf 1080962874132398132) (lf 13490069641) (lf 13490069641)) (lf 12953575583) (lf 131957033582792) (lf 3424633)) (node (node (lf 14295670933) (lf 1099000915631702052) (lf 14295670933) (lf 14295670933)) (lf 13893197963) (lf 62129856946225) (lf 139651064529022)) (node (node (lf 15772000427) (lf 1153024870645727282) (lf 15772000427) (lf 15772000427)) (lf 64327135043605) (lf 17114816747) (lf 138551351017500)) (node (lf 33538661834773) (lf 1827023) (lf 3227943) (lf 954849990474891294)))) (node (node (node (node (lf 1335429) (lf 13825998926) (lf 1335429) (lf 1335429)) (lf 134702322458773) (lf 1990851) (lf 3293509)) (node (node (lf 112161729937540) (lf 109964048662600) (lf 112161729937540) (lf 112161729937540)) (lf 97926681079912863791333380) (lf 68726792233005) (lf 107215269789712)) (node (node (lf 1269899) (lf 1153024868229808142) (lf 1269899) (lf 1269899)) (lf 114912858300559) (lf 16577896691) (lf 131951059927056)) (node (node (lf 1062952877763674276) (lf 1153055660998295662) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1777753) (lf 14093884496544902398014) (lf 131949449314332))) (node (node (node (lf 10000343173) (lf 16912449632) (lf 10000343173) (lf 10000343173)) (lf 12819259563) (lf 15906676933) (lf 3359067)) (node (node (lf 6420178585566483398790) (lf 138551351017592) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15503777927) (lf 9298226494919463764140) (lf 1080971123556745246)) (node (node (lf 319523) (lf 1153019372147982372) (lf 319523) (lf 319523)) (lf 62128917192783) (lf 1135041812513980628) (lf 86869471903772)) (node (lf 131403384971431) (lf 1810635) (lf 1157564759124345024) (lf 139648580960286))) (node (node (node (lf 13355835527) (lf 1135012670891589678) (lf 13355835527) (lf 13355835527)) (lf 16980123837) (lf 16577781927) (lf 3244397)) (node (node (lf 1812111379) (lf 1135020364117311566) (lf 1812111379) (lf 1812111379)) (lf 8560262142083443769540) (lf 140203773485231) (lf 113262583898190)) (node (node (lf 127005875364007) (lf 1153025969620500522) (lf 127005875364007) (lf 127005875364007)) (lf 132505178546321) (lf 1693419988264583272) (lf 900815587817930780)) (node (lf 11216124826914795126800) (lf 6241820701) (lf 3473693) (lf 9371765731446508404766))) (node (node (node (lf 1171595) (lf 900825490804768822) (lf 1171595) (lf 1171595)) (lf 12819292335) (lf 7315742795) (lf 3219847)) (node (node (lf 1302679) (lf 1071979318270083114) (lf 1302679) (lf 1302679)) (lf 12249052440094493458500) (lf 62129722695761) (lf 105562780172304)) (node (node (lf 26941055131685) (lf 1153025970828460092) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834406084) (lf 2072701) (lf 1080973869248479260)) (node (lf 64324987412501) (lf 843877) (lf 3195179) (lf 1134993975838441502)))) (node (node (node (node (lf 1335431) (lf 17047224446) (lf 1335431) (lf 1335431)) (lf 11437512784544503578646) (lf 7047258149) (lf 3391821)) (node (node (lf 87420906365067) (lf 954876383585796174) (lf 87420906365067) (lf 87420906365067)) (lf 125908377215173) (lf 139104396091627) (lf 1597468)) (node (node (lf 4228112399) (lf 1153019371074240532) (lf 4228112399) (lf 4228112399)) (lf 8781650092566125297862) (lf 9224480056519836713138) (lf 918839886764146704)) (node (lf 61026184060971) (lf 6510288969) (lf 141304358953199) (lf 95668115193886))) (node (node (node (lf 1351813) (lf 7527082324569524437036) (lf 1351813) (lf 1351813)) (lf 1126004373065187498) (lf 15369543845) (lf 3440993)) (node (node (lf 1187857) (lf 918844281589432392) (lf 1187857) (lf 1187857)) (lf 57729259970569) (lf 62129856700463) (lf 1335392)) (node (node (lf 1400995) (lf 8707718976887310499876) (lf 1400995) (lf 1400995)) (lf 62128917192781) (lf 1135041811574325428) (lf 12214255644)) (node (lf 131403384938639) (lf 1826971) (lf 3350935) (lf 7379508364282998194206))) (node (node (node (lf 1188959098322862084) (lf 1080959575597514798) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 139101174472877) (lf 13282196226605860044900) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 139646433427552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560262142083443769480) (lf 9372026984762366017710) (lf 13087801440)) (node (node (lf 1035923583015338118) (lf 855787287454646320) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1080978823360086160) (lf 1693419988130267224) (lf 98964099989532)) (node (lf 12282405043) (lf 14832804045) (lf 3178789) (lf 954868684722700318))) (node (node (node (lf 11476787339) (lf 1135012671428460598) (lf 11476787339) (lf 11476787339)) (lf 17114325167) (lf 16040960235) (lf 3441021)) (node (node (lf 10671546503) (lf 1004406082942500914) (lf 10671546503) (lf 10671546503)) (lf 14027432133) (lf 13577312605488510992464) (lf 954842291477118992)) (node (node (lf 59926403964965) (lf 1153051259596275772) (lf 59926403964965) (lf 59926403964965)) (lf 9003002017000365523092) (lf 14020088513050138345532) (lf 112158239719452)) (node (lf 12685058227) (lf 1892581) (lf 3178801) (lf 100067235512366)))) (node (node (node (node (lf 1597579) (lf 116561923440716) (lf 1597579) (lf 1597579)) (lf 12819292327) (lf 7852564549) (lf 3359055)) (node (node (lf 96216999387271) (lf 1144027567935701070) (lf 96216999387271) (lf 96216999387271)) (lf 8412634141899923931268) (lf 139104396091597) (lf 13087211548)) (node (node (lf 999903581552459918) (lf 765702099828031524) (lf 999903581552459918) (lf 999903581552459918)) (lf 8781650092016033906830) (lf 68727597867061) (lf 1080969473349779472)) (node (lf 34637904994319) (lf 1777877) (lf 9445881518900173848766) (lf 109961766567966))) (node (node (node (lf 13221798021) (lf 810743596881182766) (lf 13221798021) (lf 13221798021)) (lf 1126004372394033306) (lf 7986798631) (lf 3342691)) (node (node (lf 3288473609) (lf 1080973869248675912) (lf 3288473609) (lf 3288473609)) (lf 114912455614601) (lf 132507192090831) (lf 107215270035502)) (node (node (lf 10773348923200854310916) (lf 1153055656032239652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 114912858317001) (lf 8523800631) (lf 13825064988)) (node (lf 1071952929991475342) (lf 9224371956932425629850) (lf 3293449) (lf 810734802398773278))) (node (node (node (lf 1188989885118226436) (lf 1135012671294242868) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 69823216672799) (lf 1080992019110461640) (lf 3482023)) (node (node (lf 12147925139) (lf 1004396186398179364) (lf 12147925139) (lf 12147925139)) (lf 13893214411) (lf 9372022478413690945710) (lf 13087801464)) (node (node (lf 10994736874783114616866) (lf 140750239547440) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1728707) (lf 16980599027) (lf 100063611633692)) (node (lf 16308953267) (lf 794719) (lf 3309861) (lf 1135012669817847838))) (node (node (node (lf 11611021445) (lf 927841585239539766) (lf 11611021445) (lf 11611021445)) (lf 17248559293) (lf 16846282987) (lf 3383707)) (node (node (lf 1220745) (lf 140751649865788) (lf 1220745) (lf 1220745)) (lf 8707854109071898132676) (lf 132507192107217) (lf 6715326490739862650896)) (node (node (lf 59927477755949) (lf 8560226103384309628990) (lf 59927477755949) (lf 59927477755949)) (lf 974919) (lf 139104664527037) (lf 113257751363612)) (node (lf 134702322573461) (lf 1876131) (lf 3326257) (lf 131953073193006))))) (node (node (node (node (node (lf 1106053) (lf 12214599734) (lf 1106053) (lf 1106053)) (lf 16443154597) (lf 1990891) (lf 3547567)) (node (node (lf 918828891648376964) (lf 918844288031883336) (lf 918828891648376964) (lf 918828891648376964)) (lf 1663171) (lf 68727060930637) (lf 107212047613968)) (node (node (lf 10671579275) (lf 140753864745076) (lf 10671579275) (lf 10671579275)) (lf 100948774286038799349235726) (lf 1153054011731837136) (lf 12886081552)) (node (node (lf 15906218155) (lf 1153051260938453072) (lf 15906218155) (lf 15906218155)) (lf 2023623) (lf 9445872510601273245884) (lf 8053850140))) (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 12886393012) (lf 15638241477) (lf 3490133)) (node (node (lf 96217938911371) (lf 138551351017568) (lf 96217938911371) (lf 96217938911371)) (lf 15503794375) (lf 9298240007368016167084) (lf 900827138461597726)) (node (node (lf 6509813777) (lf 855774093315014692) (lf 6509813777) (lf 6509813777)) (lf 53331750412361) (lf 139104664461493) (lf 10603446300)) (node (lf 61026049777679) (lf 1007643) (lf 141304224686273) (lf 131951999451166))) (node (node (node (lf 9597689991) (lf 954868685796442158) (lf 9597689991) (lf 9597689991)) (lf 68723570745373) (lf 15638257831) (lf 3342697)) (node (node (lf 114908697059465) (lf 1135019264605683788) (lf 114908697059465) (lf 114908697059465)) (lf 119311039013001) (lf 140203907735759) (lf 109964250579016)) (node (node (lf 1368103) (lf 140748897255466) (lf 1368103) (lf 1368103)) (lf 132505178579145) (lf 16577781943) (lf 16912449564)) (node (lf 1369121227842879504) (lf 6510321693) (lf 3375389) (lf 7600878300367170224158))) (node (node (node (lf 900799099506311300) (lf 98964100350004) (lf 900799099506311300) (lf 900799099506311300)) (lf 17114341567) (lf 131957033566408) (lf 3449251)) (node (node (lf 954862087049461892) (lf 1004396186532397094) (lf 954862087049461892) (lf 954862087049461892)) (lf 8634004080183119200394) (lf 62129856913489) (lf 113262784675918)) (node (node (lf 15772016811) (lf 1153051258925187122) (lf 15772016811) (lf 15772016811)) (lf 102762974726248130400632900) (lf 2089211) (lf 139650862661660)) (node (lf 64325524299827) (lf 2089183) (lf 3309863) (lf 9298113863140357341214)))) (node (node (node (node (lf 1597573) (lf 1572960) (lf 1597573) (lf 1597573)) (lf 34638307680295) (lf 8929278100447367282850) (lf 3342661)) (node (node (lf 1171471) (lf 1135017070146060360) (lf 1171471) (lf 1171471)) (lf 97926681115941660810297348) (lf 110016824881924623630630956) (lf 107212048171024)) (node (node (lf 4093878293) (lf 1153051256509267982) (lf 4093878293) (lf 4093878293)) (lf 131405666967695) (lf 16443662515) (lf 864786795630805008)) (node (lf 1433647) (lf 6510288981) (lf 14093884496544365527102) (lf 138546787581980))) (node (node (node (lf 11074084997) (lf 17046683744) (lf 11074084997) (lf 11074084997)) (lf 12819194011) (lf 15906676901) (lf 3318163)) (node (node (lf 7600770206283894702214) (lf 139650862661752) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1646665) (lf 9298240007367613317292) (lf 107212987891742)) (node (node (lf 352291) (lf 7010609514903689986084) (lf 352291) (lf 352291)) (lf 53331750412305) (lf 1135041812513980596) (lf 11543085084)) (node (lf 131404458746027) (lf 2056413) (lf 141304291786944) (lf 6641611579735509680158))) (node (node (node (lf 11208417415) (lf 1144019870146347054) (lf 11208417415) (lf 11208417415)) (lf 12685058221) (lf 15503777959) (lf 3309933)) (node (node (lf 10403094675) (lf 131949449314400) (lf 10403094675) (lf 10403094675)) (lf 7969930299079227113608) (lf 140203773452463) (lf 113262785462350)) (node (node (lf 127005338427527) (lf 1153051258388316202) (lf 127005338427527) (lf 127005338427527)) (lf 1080978823360118984) (lf 1693419988264583256) (lf 1080959575597105180)) (node (lf 1369155862660497424) (lf 8389369933) (lf 3522845) (lf 900825489194156062))) (node (node (node (lf 1269899) (lf 954868686333313078) (lf 1269899) (lf 1269899)) (lf 12819292319) (lf 7315742763) (lf 3375485)) (node (node (lf 1237127) (lf 122608163455024) (lf 1237127) (lf 1237127)) (lf 12249124504285802504266) (lf 62129722695729) (lf 900799095143366672)) (node (node (lf 33538393350187) (lf 1153029269363392572) (lf 33538393350187) (lf 33538393350187)) (lf 8117540287063797563540) (lf 14020088513050675347548) (lf 927853678659469340)) (node (lf 33538661720085) (lf 876645) (lf 3244331) (lf 12886310956)))) (node (node (node (node (lf 1597575) (lf 13422559304) (lf 1597575) (lf 1597575)) (lf 11437512784544503480342) (lf 7852630117) (lf 3457357)) (node (node (lf 96216999387275) (lf 1080977173152399438) (lf 96216999387275) (lf 96216999387275)) (lf 117111478853765) (lf 139104127639725) (lf 13087801372)) (node (node (lf 86441664369572064459407374) (lf 1153024868632461332) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8191291231262545068174) (lf 2007157) (lf 927847086018904080)) (node (lf 34637904994343) (lf 8120967257) (lf 140204578889919) (lf 98966650126366))) (node (node (node (lf 1613957) (lf 9297969755648862617644) (lf 1613957) (lf 1613957)) (lf 1126004373065187482) (lf 7449944167) (lf 3473761)) (node (node (lf 26939175854089) (lf 8855355999663247949896) (lf 26939175854089) (lf 26939175854089)) (lf 57729796874249) (lf 69826438094895) (lf 1597536)) (node (node (lf 1466531) (lf 1153025969217847332) (lf 1466531) (lf 1466531)) (lf 53331750395921) (lf 2023543) (lf 1572892)) (node (lf 131404458745999) (lf 1728667) (lf 3178761) (lf 7822230222052832739358))) (node (node (node (lf 9740205138888510980100) (lf 1135002771931267118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1564735) (lf 13282160193960349040712) (lf 3342703)) (node (node (lf 1220629) (lf 1004396184921784334) (lf 1220629) (lf 1220629)) (lf 8560262142083443753096) (lf 8855513644349823500462) (lf 131954281570416)) (node (node (lf 1035927981061849222) (lf 1062952873400696880) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1080978823225868432) (lf 2056315) (lf 918834384642424860)) (node (lf 100617462112403) (lf 16980353237) (lf 3195173) (lf 105563720253470))) (node (node (node (lf 13624270987) (lf 1144019870683217974) (lf 13624270987) (lf 13624270987)) (lf 17114325151) (lf 16846266603) (lf 3473789)) (node (node (lf 12282224791) (lf 1099000916571226162) (lf 12282224791) (lf 12282224791)) (lf 15906513101) (lf 13577312604388730732592) (lf 1080943082922541072)) (node (node (lf 59927477723179) (lf 1153052359107919932) (lf 59927477723179) (lf 59927477723179)) (lf 729159) (lf 14020088509751603462204) (lf 1135019264605519900)) (node (lf 12148170917) (lf 1925349) (lf 3211569) (lf 12886327342)))) (node (node (node (node (lf 1335443) (lf 13690994764) (lf 1335443) (lf 1335443)) (lf 16577388711) (lf 7852564517) (lf 3457359)) (node (node (lf 113809185431687) (lf 116561118232660) (lf 113809185431687) (lf 113809185431687)) (lf 8412670170696942895236) (lf 139104396091565) (lf 10940039198)) (node (node (lf 999903581552427150) (lf 6936741473815424745508) (lf 999903581552427150) (lf 999903581552427150)) (lf 1712209) (lf 66528305913909) (lf 105562780925968)) (node (lf 61027123601455) (lf 1777865) (lf 9408965512754617893054) (lf 112160789856286))) (node (node (node (lf 1006706695) (lf 819750796135940142) (lf 1006706695) (lf 1006706695)) (lf 1548349) (lf 6912794663) (lf 3178857)) (node (node (lf 44533509398537) (lf 927853679867445324) (lf 44533509398537) (lf 44533509398537)) (lf 128106595147913) (lf 132507192090799) (lf 105565197197364)) (node (node (lf 810742502000967812) (lf 1153024869840420902) (lf 810742502000967812) (lf 810742502000967812)) (lf 132505178595533) (lf 17114783987) (lf 14227767324)) (node (lf 1071961176664260750) (lf 1810525) (lf 3326217) (lf 9297969747952281223198))) (node (node (node (lf 9731907719) (lf 1144019870549000244) (lf 9731907719) (lf 9731907719)) (lf 69823216607263) (lf 131957033582820) (lf 3252619)) (node (node (lf 14295408787) (lf 122606552743972) (lf 14295408787) (lf 14295408787)) (lf 15772262603) (lf 1974385) (lf 138551351337084)) (node (node (lf 90068884478223274941366282) (lf 140753326932016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1990867) (lf 16980599019) (lf 1135007169977434140)) (node (lf 8929043885775664726162) (lf 778319) (lf 3326245) (lf 1144019869072605214))) (node (node (node (lf 13758505093) (lf 1080963973644025910) (lf 13758505093) (lf 13758505093)) (lf 140750441922748) (lf 16040943819) (lf 3408255)) (node (node (lf 1777801) (lf 140750105600060) (lf 1777801) (lf 1777801)) (lf 1695823) (lf 132507192074449) (lf 864777999537651728)) (node (node (lf 59927477723173) (lf 8707800055974254477374) (lf 59927477723173) (lf 59927477723173)) (lf 103367511432038938879508502) (lf 9445872513900345131196) (lf 1135020364117164060)) (node (lf 12685058213) (lf 1925351) (lf 3522869) (lf 139649654702126))))))
set_option maxRecDepth 524288 in
private def p15378 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2e1ef830a860b0f7c182430987be0c2209dc12b027517fe30385fe8b77197c2dd46098cda18222ebc66d0bad192e336864a8c2f197430b46478cce199230ac6730c290ea633e83a88c0b181432b462f8c0a191a307c6050c1d170e31785c28b7b18bc2de45c58caa1712316c66b0ca5170633585c0875318b41d4421b87ba282a069c1fb0a1e034c10d81de93fb0e6c1ea89fc8b230f842c8436d87ae0db24edc39f146926661a089988b0f009c2c349bd825e276a28ac1331379113e09a844e890704d424144db87ce136a0a2c1310289050e0988142853f0a0c14f435f86be145206ac36101a905060988140827f04c409f41578266055a0acc13302b10556099815482a704cc0a94151826605421bac35b06e90dbe1ad836e86e70d6c1b942e7850e0b9a14ec28305390c5e1f2831682d304d40b4431987ca0c6218ac3e506290c761f2831c8b3f0f9c2cf459b87ce166a0efc13703bd264609b8990823f0fa408f411987d2046208dc3e9023516661f385988b3b0f9c2ce40f784de03da521c0eb020104861f48120930f0cd4243898694830a941a182d4947f041c01049f18142271e0848273023b0fa408e462b8c56153a338c3c50ab214e4338436d86b614941b64495892a1fba083c3e9020d18ee29089f08c1712444e3860a8c3318ec30c49f186b20f4c12289f0947b189c33c4a1d885211824f8c57301b227c22a8ca1d0aa128ee04a809b004119c61cb8670947314ec2a74a138a7215641e982450a3a19c651385728c4714e42ac83930a36153c33186730c4619c45094a378abe157420745cf8c0e173a4fdc34d13f528d6076806502012666265899880bf03b41f480a10196046402f8063020a0b5a1b8c39d06e126661f48998946701fc01049998156266232cc6650cce19621b8c52906e128c60328a2f869a032a138c3e704e127ee1cf8065019601b4045803700660b3c1c481008c4f18ec313461d8cfa18720eac56104a207521bdc13513f5085e1bd8379042d28b61ac839301b2147c1e6836893fb0d6c4fe49a586b6269232dc65d0cb50db614a836c93cb09dc1f389e494570fa44f2499387d2264a1b8c35b07ae0dc2514c35b06e1289e2a78a21944219c2512ca1d0a9d03de1f480f702120482511c2dd077928863398662943f0ebc1d8823693df0d6428d836893c30fa44f7427184e2278250ec9a10cc5286e031805f004127b629c89ec943315644fa47f18fe20852300c67d0c01272626687ee8fe32724300462b8cf619821bfc67d0c560dfa3f7c53f0a86103a3c9c6830c3f197430f472f8e5e1fbc3f88792942f099c126827e8fe304943f84a158726284e1e983590a3615cc08783688fdf1fbc508c0ed1411283e1f4827713250dc60728370941b114c2a941678702059a505c39506720faa0eec35f0779059e1368237047207740b3431b868a0c6a504c3e904ca264a1ddc3bb0b01281e10a86038cce180a502c67d0c020852501c5650ac6103a500c35b07aa0dc24ffc35b06e127f6149836c93970d6c1b646398c7618e2267c4410846272a260c4cd099e103a0eac1d5046d12ee25d84c1081d041e0838095023127ae4f5862293f711ec0b449f98c6219ee33e867a93ef0f6424e858293eb0f8429e825d0b19059e0b3840e93e719cc33849f18cea27c41b446258c4a15cc333867493e3199c31249ef84de03dc4c949ed87c215644f3858d0ce227ae339867e8b9319cc2e449e98c7218ec33449e78ab215ca2e8c5d10cfa171a4f2c0ed132504f6014813c934b0f54149836e889f01c40d689a4889b113c226838a93c7120426a49e18ace15142cc49df8066022a328c1c7011b19442eb40898112002404649ab889612044d5815893bb10c429749db88e20694035815e93b3110426a49d7826e07ec28781de8c1b18bc306448f89c2123a4eac2a90041274e1408365051d274606880e6891f11a424749cf87360e2a4e6c42308bd272e27c846086d700ec1b546438cbe190a086c10d021600824e4c67d0cc117862f0866b0bea071a4dbc481026201d40d889b6938f197c32649c59362073a150c28305f20a822c3c281083a0d94148457f8afe0ebc2c349c3888e117a4e0c283054126fe0e481ff8ca2192a0c4c1ff026200d40c4813e937b012c0aa46518cda17da2dac5b50ca126ee33585e0937304c401e8435028518f60988433006a050a2f2c44108bd16ce2d985e487e70fcc2da863c936f06040b449b588de057223bc4a508ee11e41de49b3839226c62f0866b0be926be0988035028917b633685ec935b0a0c01e8435053917ae33585ea935700440b449a98cbe182a4d3c131007a10d40a045d98cbe17624d2c48102d120c624884af8bd619ac32444ab89560fdc25748278cfa17422b5c0410872052a233c8331062146c413446588ce0fd423245698902135a241c48302d111fe11d83818ad615a420742d7820e0082168c2d707020b421b5c28306d610c4150447d88fe11f41de49a38c6626863398622933f21fc243888285db0b64176459387ce0e2c2c983bc8b2f0f9c1c58597077926761f282a505ba0cf418b499b8ac20584129823893330a9418d44db8ace166a26cc5610b0908d626d83ff09b108ce11a83bb0465265e21b847109712656212845c9327042408d407380de01cc1de499181a2077a4c7c12b0279) (q (ReplayFast.packedGroup 6 0x2952471c283050a01941cf82ce91bf0d1446ec287050a292234ec1250d392366131827e85cb026417283168aef0e3c1ee456f879615bc1ac45718ae20e842bb48d780ea120454e41a591ae23a447881a511b105ce0b988df11d605e446e48df82de238a0b9c8ef11be05cc47444c580e2098c53142a1806e10b415044bf898a12fc2074afb80e2298a4d8c043136115ae096856a95f3032404148e382da238a57bc00d0115257601a895c95eb10a4579c03502812bc62148aef805e0502576c5bd0bb92bae1ff84a88b8317040494a5f876a0ecc52f4ae9824e1d82573c44b02ad2b96164806695c7049434b414f8806053c0104ae18092011c0de4adf8baa17ac4de4add888e01240ab4adb88de057a56cc8a715af1f74092876495ab112c0a94ad38096054246dc46909210556024815491af235c46d4ad18122208a567cacf0f5a09644044acf84be096c3cc4acd872a222a3cdc1250f352b2e09288a49593010455f4ac78bee072a562c1290fad23b617b8a7c91b723b40c988da958711c40af4ac189d2239e21b845691af0f941f4818f032a066c0d088e711ae012c03680b2834f010c0d38abf8876052a55ec1250ecd2a7e238819500d62a7a50bc0b9142d2aee02b8ab98b7617e255bc14b156b115c559c62f0bd12ac64168aaf824a1eaa556c06b03262a7e54f81c6955704943984aa988961452553c075035605a2552c16d1547008c4c74aa188e206540e58a9f8a4e057a50bc043142d2a760d88168942f10e44d8c199039626c40a543ed87da0fc424848c180ae183c2df48bb85460c9c18348b78a1e077a431c02b0186218a45ac8bb116e0c9c46048b3866a22ca194c325065222d2459c32d067222ca45dc323066222ea14fc2c5084e00c414f4683872a0c9c1ee458b865a12c430f858b06f20df41ee8a170609187e34186850c3e18e4182837707b926be1ce806301c6040214ec031084e0b1414e496b88f610bc0c184a892cf114c40b495b830200d40454955885a10c42bf49358902293a266c397066a239200ac54302a6055c2668014925f13e44e64017803a003c0454015802a005c3f74927924e255449a817d125d25560bc817b12d5249e493895b02fe25524aec42f028125360d681528bff10cc4d741f38a3e28b406c86290bfe07ca47bc94d12ba05b40b8893711ee260a470c8e10aa5254e4a9892d02f6259a54dc1250eb52a6621789ae8887110c2a44a9787860f7254ac3c3066a0f72549c03710c701b4042483786a2142c18785028f671ef429d87b2807b00e401e836e906b20dc2448487106920de431848b106d2a4626884da951f10ac2974a8d875e0ec411c4a8b82c206324d2c39b1349268e1cd82d485af05a4240847b0a0d00ce019803706dd03d607980f4823b08e44d1823281eb28ec079811f023a03d416b459d8fde167204bc097013a008247bc03511ed2a2650189c98b3227242cd4a8782120472542c38307120b4a155c2ab013e0c5a4fbc4070a6504162d389f681e70414079811a9507291c1404657820a195a504c0f3141128862a78a210aed2a0622b805714ff16f43224a7d861e0d4a53dc2d9061129e624f858294ef05841194a758216077a289c51303bd09a613480a1023d29ce13f826b09ad15461c9855106b129c620384a8940f14ec5034a6f891a15d24a4c16d02f605e44a4495782e605d44ab4a6d880214ca535c039028b10cc0a24a69893e0632533c03b1381299605280ca93f316444fc83dc888b1114221838a94a71094529412f825e05b409e48f982e605e44a348f7885e062c0a243c98726147c1e489b491eb0e4c1e4851f0a7626d2315c51d07c7156431583e291cb153c470c9e907b9120e29c853b110907c611b8483046507ae035819302b5079e0f388f911c607ac47a41e783ce23dc0f888e083cf079c0f188e494c7061c1bd4a6184c6297e0b0823894bb05942074a078726146c1e589b48bdb14f450386808a4f17b42fb44958b32166c29f84950976149c2bf4a5b8b6a124252cc4c90b39295e264859a94ab0f6424e82fc94a7108c2bf40ab81560c72528c5590c75293e0388168949b0a1c1de4a4b84ce132426d4a49898e0c520eac10903a9291e30785de948b10b414e4a3d880214ba51ac06d0105167e2b3859e8ad30a9418a43a5874a0bba24cc1b10ad1125624c8494944b027c01040a98242029e05380a90041199e29e8666942f187c31b4a0b88ea12a24daca2506b126ae01b829c9347144c4c8456f947a15ba33ec6170b99174e30f85d2897b0e942c542e3881e0b8c25e83148ce711a420884570922192e325864088fb14e41f1431188fa0c44173466d93460d9a32ec3c10a3e19722c7c30b0f26163a335c5390ccf15641f146658212046229ac431053914c629a83f90a6102364c7808d03a1197e20a898e8cbb0f744d183588caf03cc06a4655884e0a72329c071011510d601e84350289181e01d829c8b1b12cc12d8590805b00b4018836e891f00e41b9431b87ca0c6a1f5c5a3142d04f6210813c87bf10442474369826a26aa146c12f136905260968148829704b40a5415f825e057a0adc12f02b50576097815c85030a04146428f85020a3a148c28105210c1e1ef830686b30d641b4436786b20d9a1eec3dd07d50f8e1f0858c822f0f8c08b458f87c2163a2c5c3e10b15) (ReplayFast.packedGroup 6 0x44c2e5864714710bb6032839f10fa0b6417682ef05122c3c4cf4635824a234439a461b872e2382309c7770ea21d5c28e853b162515d613480651326283404f853f01ca01f411180d701020c7c065808f012e15d409286018e7a0c8c39d45d18eee0c8c3bf4575905a201c3fd88030e8203a412c810307a6091408b85d1022509a608a80651326283404f839f0a7e039403e807913aa03bc111835b010209a452b85750f4a1e84191879e8aeb019404f839f0aea0d3416a84510f4a1eac1cb83c507ba18d4323855306f214743d9409f8686027a134c22300ca09a42978097019628c418f85758f4a051c1e183c7078a1dda0a3c79f0f56051c16c87a0828f0e5c54b86330c6a185432382ef090e1f2458d87ba822b01944c98a0d0a7e039403e807913aa03bc11180d701022964134852f012e032c5188793063e051c08a87e10fda1ef439687e30fd60f3c16c8245090e0bbc30d86170b9e19dc08983a70ae9045608a88d311961e1c4628867119e040c1e982d9048a121c17782178cfa044a08ac1250eba1df43c687750f1e121c1e782d905de184c30a86010c3a18cc1ee8377022a085a52cc22306b601941cf8a5713d11fbe3f7874494af0fa404d804f0f2528a64dc814308520b4a2e9c85704b2174a468c7470a762c4c28e8732919b147458945d391a223342e988c693d31d143d487ef824a20aa2b7c8090fde1e94417881f1052208c12e856e8fdf18943ca879f0f5a1e9c3d0825b0add189631281250e91189612e81250e7a1d0c2b7873a8a9701941cf82cf05a60d34062845f088e1e4a10dc39708a6086c4f4854a841b00bc21481428073083401c44ed882210e415b84ed08ad178e209856b050218242f1437d873a28a2184c61d0cf60c22103c20715f90c2e021819902950c26185830906fa12f20b3c5a502cd0ee615a828080ef0ee403b4105849a04120edc10b03b50176061805c8a7f0e7c29f416784d6059c2648a590aca141c24d87ee85e71424179850284db0f141c78624820b158408241678b4a295a0a6c26d029a059a224c4490a910b961a182e488b3116c22c840e9177023c45d4a4d86ba29320edc1db12ad0c6616e83189663128c2c24a238a3e28e228cc3e514450a6e14d836e829b05340e043f38c1219021c0c51907e50cf616e833d0ad10776207838103b929261a28a48965f0a9418d44f788a613da581c44508bd280e1e18b0280e701cc045459994061662596c42d138129de1298a768c0b18142f4453586de14d44ff41d981ba0762595c39f00652ca609b813504650c6e05284cb06352c9e31485cf02252c961228112964706fc02581569643264c0104b1f8e6e04944074b1d885a10ac4e54b1b8a3a28e24f5c66b13d627ba587c34d059d076608581d88a57093c58742998a560a641ba4b19891215c258bc24f14ed27be1e589ee962b18142ef4b13878a23961cb88e493bb0dbc4ee89fe96230d342854b0f82c22a32586c0ef05512c2e0c08a24961314ec5104a55854a0d0c2a649d5850a275232cc16d126515ce28d85728ba70c9404881170ba6295227ac3790cb213d251ec3f514791136226815694e30fec201845e8ef3100c20685490ef10c76201828508120a1c18e49b5872626d2056c06d008e02b2102c205007300e40a14a6585921192297c34314c91436286852f07ea1522027c15102a6013c2264115822a0c1a4e7c561047608dc262827b0b05243e08a890e85530aa44e7483f87f229c212fc25f04ba20fa54ec5a3153919561608654960f03440fc81de93df0e4c4f74b0587ee101c29748098a7614e44044b0385b20c8c25b861f8c3e1642580c323152d292e2d28a4a813f027c0654a2580e2021a04cc09914492bfe0b1823895fb10cc0a1462b8a7218aa0bcc94b128e05e44914a9d8ab6160a53dc3e5054a273a535c5a504fd29860b081ba89b7099c26d428b872e0f0c28f828a8cdb123417742e5854a0b92145c331051619b41ee49f787ee27da52ac4b514f50e961d083a4928b24a44a68944948714ec29c88768ef30a141ae838a8ed71de4191876a941b01e403e802093270e7406f8a428ef30c84198877883b307644ab495b87ee0ffc231495781d603523c9c0ef00a11a3e15480508aab019452a868e8a9b0b54167842713810176023802b00cd016e02d800100b90de62a683790aa915be25885910f2629ea2a2c3930add14fe0778061020111f6139899287c3151429f81de87470f8433d837f074611f21cac395141901de1d680768cbb0e5c32e414f8266053a45ac8b3116900562a2801486530cb4194458d8a7a16324a6c16d12ad24be1258a608aef0f042bb465b888224ba137c44b12990756038895a827b09bc0ea412b825604f21b4c1ad06d118de1068a6a86db0e6c1b644f784360ce431b865b09ed280e2a1853f140612ec2cd49cf86b6273a182c32705460c12188c3bd00ef01dc1884a278a72289c4f34a6382120fa42b083d9077923c6141828508060fec1cd88f094ab100c1fd84630d6e117a312c5210c4a0d62478c45f0599238e141840d07f60e741b789cb01ca14ba2b7c51b0add0c7626a831c899b0f0c26646b7869a238a34dc6b7024a1a52347c283050a0e7c16946878d0e0494091868e8d0f1a6c093868691df08bc1de48eb898a09fa474c5610b050cfe19f8283050e))) (q (q (ReplayFast.packedGroup 6 0x27e012809f00ad051e2f485f3029600140af40f3884e118a030c39f13aa008403082ce81af1fbc3d48a1110250346077809b0231033e032839f07aa0a4c4d2834916560b3c06f807b13a902ce05980cf1222079449640cf83de078c48a40b39266245c0f489648123242415a896e80f310c44d5407783fa264200ac24b019e09fc13382631422088c1128077002a0194040839f00fa01e452a80d10166032c518831f100e20ac41187a50ff602442b740cf819e092c2aa8225029e00540328081073e09ec50f823302c6034403e81d5030e29540868147139e08dc51885670b510346003801301ce14fa067c555044a053c00a807d13a201941cf853f020203ac5064077829e155403b80eb01de283203bc07d0446089400a8065010201dc06881dd019e128459682d1063e09a2067c1dd01a201dc1fb806501020e7c00a8a550202035c111822501ce004c00c8361019e282417380f3069a28c42828b1105a202cc0d8827d13720632079c08104da0a542c482a7036e03cc1548734836f0cd40db42a985521dc432e8750855309740748539072e162454b86310cf60e8c39e862506061642153c75d0eea1df4396825d0a7a0f0c16c83350962187a14ac2950ada0f6c3a483e705510a5614a879107d61e3a14ac74907d61744468875e84db1e343a9875b0ee623d43c141dd80ca00541cf8101044a01dc1fb80d101ce28240408a5500320b9c0ee83e7052a0a9c13642a98ace0ef2153c34d0b4a142a136c0650102005403b839f14aa0fdc112810101ce00641738a0903ba0f9c067836101ae0fac1ed83bd0aae09b409287ab0f4e121c3cf4295844a0e7c08080e7019e0d8406b848509420f6c1de855704db04943d587a90a8a1e8a0eec223044a01941cf8101002a020406b8295024a03ce40487a30f3e0f243cb40d1844a01941cf810100ee0fe41fb83f50102005452a842908b6108c212842701ce004c00c82e701a203cc15d8147019506de196876e828f284412581dc81e70e7c08080cf06c2114406b8223044a0b3c18f838b0a6e110c0a383db077a165c2c9855701e609fc11f81b7078e049430d87bd0fda09b43f241b7836e1d543c7826d0f0906de30983c30c35051e12a85a30afd03461f384d301a216a44798905120e240c272846681a30ecc1d582550b0901de111822500ca0e7c08080150102299c03b82a705a60b3c228831f028e06dc22283e70e8a03441e083c3103906de1b080e6828f11441128223078e039c1b0844507d20f9c14a80d19012186a03bc24b044a01dc2aa814f00ca0e7c080801501ce033c068847e80ef08940328081073e040400a80e700320d8406780d10026050c52a8555029e061c0a3834d146215341c281b707b601dc13d80f303bb2a2c05940778a0e120403b81dc836f169c283827f090206dc0d2c3eb09b9051e0328081073e040400a8a6701ae088c1128555029e117c16882d3063e03141c383850232069413489e9078e04940a342698e6a23443a241a5946e2974111840706be0b9c28b83bd077e06941348295824a1ea2134c8e50a76085e092879883cf04943d341a58e6a1d1439f853b1369053e00a806501020e7c1fe8405001a007c4e08225029e039c080414f80ca0e7c1c48a85161e117a08ac1250d3d005600a86b51422005434f81250d2500562aa8014813f2bb4095401580ca264c1ad8081073e01f403c8a0d13aa14fc111801504aa0db41eb854b06d6027c52b84d9093e061c08a81a503ce012c0a741e787ae03bc111853f01ca01944c9835b073e1a3c06282d5139a100422281df076a273a0d2caab0f29045629f825507ae02041b6854b06d613643fd853f00ca02041b6854b06d609541cf80e500fa28a4111835b093e061c08a80c50f26053e0278ad50349045629f80e501de01944c9835b073e0b544e68401088a200c0ef81e6813f09540328a0d013e01f403c89d5012e28c43c9814f146e16142c08497030e168c13d84d3037d00560328993141a088c29f80e5022a09a42ba86350e8201940408993141a14fc0728223022a09a42ba8635022e005410b82451005085e0328993141a14fc0728223022a09a42ba86351059045e1e883d3118d00560328081132601f403c89d5141a14fc06b80e50446027c2ba811504d218d408182170226171c2e688270c3a185c08b80651326283429f80e5044615d408a82690c6a00541bb82a9052a215a154c0650102264c506853f01ca088c04f811504d215d431a82950552214214ac24b05290aa642982d905de0c1c243808f1462215210bc88310b221e41e98216802b09a408180650102264c03e807913aa283429f80d701ca088c04f81150aea18d42e583d1002a220c42c821785da091410b401580ca02044c98a0d0a7e035c0728223022a09a404f85750c6a172c1e88103002a198433188270b92044c11f8117052a215c122883c852b01944c98a0d01de01f404b816104c6297c51881bf04fe0aa42ca85a8822f03a412c8ad1022d00561348103022a14ec0328081132601f403c89d5141a14fc0728223013e09a42ba8635002a098c074853b00ca0e7c2a9854f08a20b541a685d30a3a200a00ac24b01de088c1ad8065073e09fc2a9845105aa0b4c1a680c5052a16a43c983e7009e0aa40b08015037d172e081887910c2231c28e824507a6) (ReplayFast.packedGroup 6 0x9342bf8105044a294c231817d82fa29b218bc07113bd0416082801513f50a860cc82a0862b05bc39742a1938a19da008c2a105a1001e003801101150c0e0208439150108ee2b0823a82f30a1c18b416f82f205bc32c895882df23e40b7892a82ff0a141438315023505f61eb86f482ef0c0c0bf817702de05f44904177925205dc48e417f860625240bf89448a9701c42a581688dcf01c437346f5849a23a2376c07104d91ba625f85068abb0f5c2ae85230b010c5e1428317023512fe265811b097d006e00d8af680330064005808a8dcf00ac045443186b610c20b8c92302e224aa18bc345062d1b763cb8125100500f61ce803c8d9f140c1a6895a85db031417641e3805619540f1403d87ae10d401e856e82e305b40b889388d8711d427c89d88d8305ec48c4445888a118a2a1c26708be17942a1859e8d7b259c41445138466144c11c46af8ac20f661ec8b308d571aac38683350e111aae19d833710411676093859c82870fe40a1459d8df216743d24127824e048c092870a824f1bac09387408d1f2b3c34787f48d53201c10bc2170e6919ce3cb81250e65167609381290e4d0c461cf8a4082430c4409040c78362011c18780c700e9159627088da81631384339407580ea02c22b1c3f515d514661ea851889af046c26b8a8909a5149e0b880b70326148429381ca8983218c48441bb8ac61594260859c826704cc09a81ba8977158c2b284bb0b391a86014808c8d3f03b40688a3e884f2c7c3944425884e10944e5469d9436040234cc39d13b902a613980a88d1f1ffc12e87948d1306840e54687849e1cba0d9c21d03662b4a33ec1951585193e306864f0c8a0fb422b467b87e6115a33bc4390615161e0238066883b105421c845686cb0d942c3841d06621e02325c03f016e01521aac30f018a0d52312c4ff14f918160cd8ac88bc70ad42f145a3807e02dc02b44b9817e016a0d3c43b034e181425c4231846223ba2adc2b10c2d14562ad811a809701b4062830f0096168a1efc411086e0f7c325845682cf14540b345e3804a178a30bc0290c49152e2d3854a851f00a414741fd883207f2148c421052114860b88616894f11d425343db818a0f6a056c0c30159107620e8520822f0f1c08b431d863a046a336c02f040d062e0c5895c8a2b237408d43ff91be046a19fc33f023506f60d5851507fe2a9a0a6c1bd0299199612689ce879f0f3c33646618726288a148c029052103d607689af01e919560158a348c6b00ac0388af88c4b1084541812a854300dc15082f9134629120dac1b51551187e20d898e8c2f064c0358ada8c2707a40f6893c85370f5414d45f388362a8a2d0c27d1271166e3ee858f8faa146c3ed455b84ca028c54344958b421252296c55b0b42166a08dc69b02350e0e57186d482371a8450886d50d422844350811b13ca0fa4076839d13c21de21aec3d70b25046e2c785d313ca046c372840d07f614b42d585f30706102420186d30dc2146c23e84dd0d7a12dc4c6411b8be60e0c4f281090ba60e5c2c7828706ba298c36586970da61b9458085390c66268451686c1027a1b0c12d86bd04e6046a2f9c9e507d227842e6458b83be287a07bc63101ee023c18443c387860b642ac858a8ba7174c3578a110db9174e34e86e8859b0e7c141828514e20b322e8c51b131917360768778870b02841c245cb929625640b889748b8f0f5447145a3836a02c22cbc69b0d55165634386ab0d1204a434845938ac2164a2c7c58f0d9d164e1f481091499163e34c86e7024a2844354457d88f62a9a25ac89d096a213a2bac1290e4515be1eb89ca8aaf093412584aa83e307c40b4840703bd15564f0822684b7096c501455381460b3a1d9c0d9079a0eca2a7c0ed08f905161c9851b161100f601e81448a9b0b241ab40778a1e01da1dcc0250771152e12688d8894f108c27c84a68a8b0bd432a453f884e26aa29bc62d097114d61ce89ca8a6710e415a80250832178c2b5848b1569148601389d28a0b10e40218ab6877f10e41df403180622912271c57d160a12b225ec40709590a3e210828f0947291c09542558b4e095453c44a1896e163a24bc53d0609119e29c830487c7146c29c83e288b70f4c1238a6e860b1a0c25b86310c3a19ec25e830488870f6425182a68867148c2b08991046d10c61eb83bc87fb08cc11c810b116d0f9e1f38a1110e10f9e43f8a9b0f910f6e17a8a9287a30c3c11a43c988522c0a01cc43300710ee620983b8877f052c559845485fb0f5414982fc834725dc4a581a3127d0ece29c835e87570f2c28d89ec8747012c0d5815086bf147c4da406f80de0212183c35f060d0e2609b813504790e16076811886ef1cbc40881c50e0d0d861af87bc860f0c1c3df435f86be1fb429087e486bf147428f87e6860f146c3db41bd826604d40de4303860625244a68942860724944988171123d0bb617b808885ab00840868afe85a7066c25c42cf81da199215dc53904350aa6392871914221c0409286f4854f15841298582805b00b429a4295839217e42d981a684db098c0b442698356111c28a41fd85d60acc14041ef88ca109406981fb0a1e117c222839b0a6507961318b1681e70b1407941e3810601bc08c41dd8a362c4a0dbc1b703ba2ba437641dd8246049438d41b78e522b1437f416389ca236a0a7c4e311b5)) (q (ReplayFast.packedGroup 6 0x282c23c89770ad213ac238432992661054484803f12b2008c4b780910b46027c2db85bf02de26ec317867715820c7649f844f12ed0b6e49989590846140424e84a9141625bc23d89770842252c0b78adf1549087e157802309be13e44bb872f030e252c0ca8aa10396001455d41ed882a008c2ee85df0b7a18bc2d18ac1121a0ca44bb41eb92661054484895900460d5c27e897704aa25bc0488ac10c7e190432289bb0bae16f409585a302d605bc486857d0c0a24fa0d1c93312b2108c28081a302d607aa0d1c49d12de10842808357055e0c7c011848515460a3c30b85d50bba0f042bb89bb0bd616f431985a30c2a2434177832905b625dc33e8605129624fc0d58afa82e7087c1c540278502009c48b4123817225c40158b0b1296048c28586aa824725c44ac8975053a25bc35582eb0a0e1c240f6832f0ff2132c40d40b992b200ac4ba80c91616252c2e58123055e0b242318973121a13bc03580b90755048e01580c91616252c4ac897506ae0d4417f831d121a05cc29089730a0617bc26184cb0b660554091417389be2bc424c84ff030201244bb81a302e5126601580c915c912561758616890726b4129896f004a23040fe447190720c8c41d446392ea25cc208895909de00d403680c5010e06044a5846f087e24fc02589770a062b0421b819506a618fc17f8536887f064421c84570c5e051a21ac0c5106e0d5a206c03506ae137c2938b0b12950fc60c7816887df02dc34443e392b225c412984b88767138447343ab954225dc0f681cb0bf217d432185eb02be0fbc1f8845683db064c0c881ed12190ca627e8a7c863b00bc2c342fd8882287212fc16b097d095621689aa84a70adc15989730a7e25ba11cc42908c50856180877a83d712a423d816e82bb064c4a5415b937617ac0f5815b02ba243400283f108e2052c0f9c97703db06d449f4173927e11a40d3413987560aa2022c43f008a052a091c677127d044e187849882070ca445c8333117d00f605d80bf0982243200cc2151422006436e401b8bfe10d409f40198246085441781030472088c0b58019027200f41fa81f301ad006600c83f5076620aa00cc82b073a0f5c2b0824d02d6044c00b801b000e00640398033004201c40b9411387ae28442b0824d020a1e941298b29019e11940f6811284a709ec0b784c50b0508e610a8223105e14140f6882d063a20aa0f6c25d100d06961fc84bc82471414091870a824f2c7c3eb41038e5e085408185050496088c1fa882b09060d7c435885904ba0f8c09188690e22041400a886512ce11944b4827b12e5040e10a8505044620bc08180d7034a097c2b0824b024e0f5c12a801508ca044e089827b0d7a25a2089c6bd12e5040e417824b0206098c0b0827f151a08cc2d4838700ee264429a840113720bf418941039006097c081823911a622041e980e90a7a286433f86810b9227cc301849503da044a11cc25f063a20b20d2c5610496098c0b081a504a6103411c4387873a0e1a129c56107ae0e741258252870f0e1c4ff4215963e14120f6c1ed0429143e28784b309622112287c897096e2122282c50514221e92129c16104c629dc4cd8a5f04720fe4288852304a627fc2b780e3077a181a282c5550fad12561e989e6863b14740bcc3d313d904861f481208147046c05181790639075e06e81d70cad02a608480a8814f029c4d243df935e2c820fac1f50cad0f361ea837c84ef09dc24a436184ae28aa1afc3cd01b20d7a183c4e107bd0b4e21d82d281570c1c1b0405f8156017a271c4110ac90f8e1c983e281570a140554075836201d2263c567098d0c5e0c28316897f008c32f44a3818619520fec02503f90a6e1ce829a893b00dc2a244338a5210ca0a2c3cb02890a560cc8294891f1054282442b8856138a058c437016111de101837c85c7151c17143bd961a04321c3c50f0d31082e4d2820b13f90bf627d818c85c70e1c2a082e283b7037c0ed4293893a0d1c17e82e1134a0a4c1a380df00c10e2607681070d3902ae1fd840d015506ee0dd89c886270584251429b81c60a6a11cc23314ea08e2139c10904e60e240544075809a0c4c03a40a781be038c0534297852e0dca18ac35b163a11da173c0ed020e0fa408485610aa603441de831505cd10d621a848e812f046c04b409d813a2832055c4bf050e02ac08d44a39646298224ac495094614b224ac5670929131e13b8109047912ee31e818c8947131c08d4119876e046224ac2510929026e04d805085bb114416e449f80ca14ba12dc53d04b50fd604a8824868b12ec2cc43158816008204ac73f062a049404a854f0fa9025604a89e10fa9025611381d910de211c3ea88a1021214ec1a280ed0da61b441e3812902320aa404d80950146008444a80e1060a276c445425384a61aba1a2c9e511450c560928a110f450c2625b8308862301ec51942dd80ca0c42148c4a3052106be1f8815e834b04d409b8263046505f615582dd000d0416082849f049a169c1128a9904fe131418a402d873a03f4016407386b600cc03941058b4e09342bf822507ea0f5c4fb827f020a142c1a2817d0a0618f42a5872f14d206bc0d2454b82d6152c0bb43f58b4e0894126857f0c7a169c0828503049a09fc28583450b06157c112817d153a13740d7817714d21cba0bec5a70afe0fd40be41058b4e) (ReplayFast.packedGroup 6 0x144432b409382f6106c0a7819b0c9219344dd85d9157e000430f408792ea2564021897109e224cc0bd841b00620014174844702aa021c0da81ad121a252c044c46f10621482043c03102aa25d44ac804312e213c4499817b0a0e01a40d5806b831a1d2a034c97712e20014029c90d06320852021c97512b224cc0bd841b0062001417488fb11fe0bd44b78029008625cc277861f0522176c2ef83630b8a16d431783ed0926124422a856d079611ac236851b0ae625e433786790a620ea431381e113de033406d4043926600a44ba895902f6106c228803d127e187c30b82910baa177c1c889bb0b6a058c4bb8043008b06343974043863e014c47d88ff018e24340cc8043061601140a4843d057218441bf8213042225b41168964807b012424c40318062062c01e405b829606444a5404b85ee001201ec9750062242401e816b0b96016c4b8804b126a113c0c7893f15ea25cc2b58ab309d9012e4bb89a70095016e484800505d20bd44b7804b12ee24d4227818f127e178c57a8972809725bc20c8909000a0ba457a897301220ee41f983b2807b25d44ac804b12e213c401e874b0a162bd4018403d92b224240258971017e00f4002404b92ea00c44848959000a0ba417a896f0832012c57a897309de024432783b88097001417a896f083200c4484895905d206044a5846f009625cc277860b0771012e018800512b224240258977085213fc2f2404b85ea25bc20c82e902c6192432685eb13520ee44b98af50302252c0ca828c80632424002803112b224cc01182e905ee0be44b8896f017e10841598617050205ac0b7860f0b7e168c02b890d008215f449f4031800a0ba44ac89751266106c0bd89090046187c2ef85b502c625dc2eb85f7006225c427880bf0922072c237818f129624d401ec0810dd500c600282e912b225d4499841b02f62424011861f0bbe16d40b189770bae17dc2ee860d0baa17ac17a896f05020ee41578973002200c41aa890d016e14844a58935031e071a018c00505d225644ba8933083605ec011861f0bbe16d40b189770bba183417a896f077225cc22080110b7a0634089864b1219004626f84ff092211a44bb40058022256402d8971007a24cc002804b0e82218c015890d00d225cc20a84f300620abc035808901160b94300406b82d6061c4a5819300d6072c2fc85f50c8617ac0d78456806325644b8897309e60014431890d00961d04018896f05621da43b6876b0a12132c57d815d0e9901a602589591266016c4b880050e8201a404380650009021e002804b084623f448080ff01f61112034c12f0111016e002804b010e1d02002c0050023062c0254005921200440348093055e24cc002897305a200dc02d816b0ca605ba02dc0b500b612fa002c09312e225640258741084600140b5816f15f611ec2548b2f0c01001615780b51266008c47e8901043e0cbc0c3894b013e25bc0028aa30276107c4bc836b03de02ca002c0b50baa17742f585bd0b46015c4868005008219f40f9409f816a04ac02dc5dd0b7a016a049c2af009625644998023018a24342d185b70b7216fc4dd85d70c5e024c4b98415097e19dc560816b063a05ba049c933093a0b6c4b7816b025501a603489711212094c39c40698022012c05a890912660954062896f121a00fc034897301220ca40b5809e80d300fc12a896f12b224cc28082db069e05ac0c382ff0256252c2ea806b03261702008c93312b224240258741011205ac03482af012625c401e86f106460cd437986f7054a087c0084093926625640d1897303da12fa034c9591212012c3a0806912e200f412986ee80d324240d181eb12e5015627f82fc8097012c03480c912ea25644b884f100aa0a744b782eb0e7501a6025802b0e82022404280710246063202ac50b0e85012e4ba89591212012c0ea894b0b9600d402a806912e213c405a8527121a024c0da893f0082064424181cb055e17e42fa85bb0bd6015c0018ada812725d44ac897109e21d044bb8507032a1dcc3a78323014a1dea034c0b508de0314556890c80ab1d04042806900da243405b803f0a42064c37885f10bd6170c2fa809305fe0c8c4b8835309be0732025c90912b225d4499802302f617cc2ee85bd009602d402a80b507c60abc02d4055818a243401f8054809724244ba8959126605ec2f985df0c5e17742de860d004602240c68071010a00dc4b781fd12e20bbc4bb830112e613bc048841d0b4624fc025890c860313fc3128357121a0abc2d142ef921205ec2f985d70bee177c31785d51376106c272860507de24fc486826912e602441d942c3882a10e420e863f0c8226ec2eb814b0002263a097c187129605ac14e896f025e196c4bb412f89d6065414782af025e185c2eb8337158d0a3e09785d50bd626f40afc05d1219021e49989590056121418f80c9051e2894043894b02de01a40368301121a25dc0c984fd14160d5c2558955055e057a147c0c9063e12140b5818712960c044bb84fd14fa0d5c48682af0586064c035815f92de04bc14786170baa0f042bb85eb0c66057c30a847305dd0c061808973082a0d4415782c3158225bc32085d7025d0d460ca830112e613a41a8803105fe25bc4cb8b15025d0c06280854c834f0c040d343ab921225bc04880250826168c53f8ac0865f108c4b8821f0952)))) (q (q (ReplayFast.packedGroup 6 0x9fa000c93f009600044ac89730e5e000c4ba84ef102200140148829082201540c089711296016c23782af087d000649f8003009625cc002895912ea13bc4088029005e05ac2e589a7028225bc1fb8055094601c40ea897102d209b41748001038100a64ac897509de24cc0bd80290586072415785f900ba16cc33b890c8053063c0cb819912da243413280ac800b256421c8909000a00a4397804112ea13bc35c8411087204b401a8181040e252c2bf8979032211bc0a3883307020efa014c97502d6172c4d3896f15e601c429983f707e100164848975082225642778933000a05ec011802912e1012e49f80030095016e278881900ba0cc404f890c809725d44ac80af120223f423282af0096242453282c5059625c44b78495126603ec1e4404b88ca0abc4ba8959015e1cbc025805b12ee1394018404b808225644ba8933031a008c2f985d50bba26ec2de860500ae168c4bb80bf121a110408989708007137c00189730a16140c025806900ab015405c406992b225d4499817b0e5e06340638a171219012e001897312ea104421c850b09be2424002804b016a2c441a589ad12de0244049404b89be000c4b9850b08720014484895912e625d420884390a16137c02582af068e115c0ea862f1296172c0c88068809700d44ac897312ea104421c804b121a28d421a816b03020ba4059404b881a066417482f50bc625ba002c90912ea10444ac893302f6008c25f808d0bbe02dc317890d08ae0f6c048400392b225d40578003121202c422084ff01e625c44b782eb013e243405d804b00ca25d44ac80af09fe25c422080f312de02ec1068005044a01b205dc97512661254157805c816325d44ac80af09be141c4bb82c9052a057a001c0af0e5e137c020803112ee13fc4b880bf03a217e42fa85d90b7617ac2f9893300960abc02b80030302252c0c88ada815f05ac0bd8af51265024e01283028113255c50d407582521c82036c80f02521c1a035c27104dd01a6237814680cf0f54212405b88521792029c1811269012e2208238808f10a44e14043856a0c1a018c605033626ca015c1a904fd00a605f808c804f02dc0464011886e242417482f705f225c44b7809109ce104c33d83b8800310e427984130562115c31f86411376182433b8281121a000446b805a800b00140c58010800b00a40138971002225640028933005625cc279803102d605bc22788d705f22bec49f890d12de063c158848e806324cc0158973004e25c4008800505d2011a015c933002200a423a800511fa2404211844109f200ac0b5816f094e235c17882fb026a08c42b084d70b0226744ca402b800a004401482e905f225bc30b82af099d00a60138971002200c4002817f008605ac014842f15dd00a60b5897712b20ba447e8901126605bc17c896f00521084015897305620a041f98ac080570bec178823115f600ac25181c08057108c09a8afb00922b74134802a808700440c58042808f0be42ad896e8087010c499402b805604340a6404392b225dc0088031000a0ba417c804312de252c30b82af051d010e0c3872e804f012c008c06b12e225d40088973082225642778043006200141748027008e24fc21c805302d6172c46b890d0cee17a431784570562269c4b74053813e024c48689b71295011e4ba8959036a112c4868155035a252c2e58088804f0044035850b12e225644ba897309de00c44bb8469004e05ac2e58047127e066c0d384a31219011e4bb8971000a06f4029402792ea25dc234806b02fe0044285897112b225cc2778031008600bc098800505d201a4271806d0186011c32485b5004218b42fe8027127e066c16980b10656072a013c04712ee00bc17488fd1202019c157833d073e03ac01380af089a25bc0eb89b880d700440218031000a01564ba897305d20bd402a8075019210444ac84ef05d201ac49f84390126252c043c1810e5d01ae01788fd12020124573806701e20af4163817280ab25bc4ba897312b225dc2818055127e01ac03ac16b0c6a172a035c19b09de26fc2714055819200bc4ba89590092019c157802702d604fc1128376804f1044271864d135203f401340118062010c578816b085225d44ac800505d206044a5846f002201544b884f10cda081407f89791402245c20b829f092225bc32689a906c90156164805480232564021803115e206044a5890111fa04c40178429000a0204035893f032205ac4ba897709ca00444b88507010d00464ac897709ca252c018800505d20b2424c82f500ba2b844b7890d0e9e10644de84af002101ae024803d088e2b740aa8067057e0b2c078838b08be150437440439266256403a80430a1625d44b884f102f600c400282e900d624fc04f890d0186021a059c94b012711bc0c88a5b028d021e06086f680d724cc4ac80750086142c4ba897109e200c4015817b0092021c035844b090206b40ac827109a9021e018804912b225cc4b884f102f60014174897700d202c406182af00cd01d64ba8959008625c42788031000a00ac499817b08360ba4043893f012625dc04f890d00ea252c23781910922192432685eb0bb22b6c001861e80eb01d446b409f89e202ec0cc89b1039607fc1f64075800a02042408071026a00c447e8901008e01d40d880ad01f603fc34a874300ba0e2c010845901fa) (q (ReplayFast.packedGroup 6 0x1a404a40359456278412b803480d319fc34289a113e618e42bb8a1500d1021e50a885b00fe1c7a036c5530e4501ae359805f93b6037c032834d0d6e03b44d7839d020e03d402f806d043a01aa03fc06513b60e7c076810701c20374110806b00d901d619a832d0d9a033c449400586760012036c02113aa026a035c3e915a60464027406186b6146202ec3971425016e0f8851280b3028c346405787620eea018c03706e500ae26f8030804f0cfc01540038006009a025c0230855010617c8254805f164c173402b85360a4a011c25100460184015802f00460894458402f804600bc1128ad6805f03b423e802304921d9403a8023049222b429c8765078e21340208553111e0c1444d4023805e00ac0118249115100be01782490046049a017c02304921d841248023114a012c017889e809708fc28d836102f1008e01580230096015c1248abc80af09243ef404b849e1cbc02b80230492076411f81b70fb619c43ed83970e521a94351851700ba163c3e880e506fa016419183ad063e0cc43e987cf05ca0aac0258020807b0cc402c40238492008c01587670aea092437286e30082154c4f0803d1122227445788a3064e290c0ee4023804600be01780e5073a03b412781e3020100be076824f020e11dc4d783d50115008e11f8023049200962ac8a2b13c2095c0128035025219fc3b1802f07e9008e2ac83c5047e092402089e11456154c02d8257006a19fc34289f30c720f7404a802300d322341938898804b009438f40618492229a02dc38f1599015609b8135098d014e19c84530c35010610089da807b0e7407281f5071100ae34389e50056092456c402b93ca09242138249005600f44f287da807b0924565802b93ca00ac124816b03b208841e98053072e01541ff80410f86016c1a5805d1472198c33489a10c72018401e87d480c31a8c1cb8367051201fc188807b00c205f43e786830fa5017628b83cd0b35016e0b587d100b20cc44fd87ce80b312341e983dd0c6618544f983a508b501060928052807b03941ce8203140100ae4f282490b6205ac11083d3047e014c01e8b1f0fb21ec424481c309ee1f3c015820b0956257a01ec053072e09242d883d3047e00f413a811b00ae1f6435187d3091206ec19683dd0c6618544f980470ae21f44020859a80af092458f4055849206da029c249024d0106072804080970e6c14b4047864a0b641e7404584d6059c264813280830f5414c403f8a760d7a01ec275152100d6335866710e500ae3ed802b0fa900c628784b4805f27cc011402b828a1f0a014c51d1611009609c872080470f2c2b940118796146c1c98a26800b0cd438a4001800a0004015890c8003004426f8959000a242400080b7005225dc0d08025039e17e42dd802f12e60eac17980230306269a017c03f0002108c2808971007a0abc159896f05f226aa014c0b7007e137c00084fd09f225c44b982b7007a16f42fd81cf03a206740c9816b12da00d44a540239266008c2d182af04a90046002802b12b224240178973000a000448680b7005225dc27483ab0342073c21685f90bb20094008804500010096000818b004900a64ac80b7000211d401480410062062c000404588f625ac254825f12650106225818f033a014c26a403182de24cc32884be805f000421189c3000900964ac894b02de2a7a002c02509be24fc4848959000a25dc0cd8605137617d405e81ce800b24fc484802512b200144b9843909be010400084fd12e202fc150890d008e012c0c7819115f6252a002c00109f214044bb800512e1009649f890912b200bc0228977033610ec30280050bce25c42de802512e613a402a8030804b2564020800100aa012c05a82f700490156000816b05d9011649f802f121225640208001008a25cc21c804700aa25c405f84f3056e074455c803c80ab01040008055009602d44764055831e065c02983d0809717840a5404592b201040008423008a133c4b882af017e012c01e85bd0bf6071c0c785430d8500f600080570046062c499402f92122564000890d016e066402c8973084601544bb8605000a179c4dd89710b7a17d401781c708c205ac01e405992b2066448480b7000219dc4dd85f5038e062c475816e80ab196c0004005817e066c002405384ce25b2025c001008f05ac46b818b02dd00961ab82af058225bc0128058808b11d4187844114e6134a002c4eb000900f617b8562805f0abc16085a3004a25ba015c1b304fd00a622581ad0051009e45a88bd11860c8446440039166040a000c027008a0004015818100e22bcc1fb8002805700ac0d68052805725d44ac897709ca20444ba89590a0602bc0434027926625d44ac817b08360114000802712ee00bc01e802b033e06844b6890d043a0e8a015c95902f6106c013897709ca00ac3fe403d92ea256420d817b004e25dc272803c805f24cc4ba841b12b205ec0238027889606d40d6802f121a055426f89090046009a023c97512b205ec20d897709ca204401ec5030a0e09a424e803d121a25bc48480b70d4101164ba80010096137c022895909de011c4b9404b929625d400089590b96012c4a589590b9625dc0ca81c902b617d2025c1b5121a064c29085eb0bea0722022c975129624cc0ba8044806b09841b4402f889600a603589e2800b2714302400384da) (ReplayFast.packedGroup 6 0x20403c802506b60e742918525005a264c1b780f908660ed40098779003e103c1568051071602640628449000625f44c0890b12f6010c4bf4039844608940058021049615841ec8015004a0f5c29a804109b100961fa8025001a015441540258e661d043a2873b05161ce2010ca110b39004e009804f076e08da009c15302a2100400981de80172844125802100720584012805904c608cc0e982250446002c1fa803f0076234c3f48869110614e451680e904ba2814310403b803209143dc803b10b100fe4358885007e235202cc72b04c608cc0e9878b0f12088c01d8758804b008401c8059001a002e012824b04c605841198a8d0446002c1c3818d160e09fc20085a909f60c4a02cc24b0072098c0b0823303a600843a487270e8e00ec02bc2230e6900ee074825d0bda286201cc021044a00ec01c87408077008411282230076049402b403b8d1e00ea01cc82d0072200a02bc7a90f5a1e5c02e87aa80771d243a287470e660e5c3154039848a0062015c82b001a1d12010c02101ad002e1ce800b0055008650882250ace00ec497810b0496099c0b0823316520f842cf84d1023616740108219013a06e2010c59d0076292c01083f5002a0154354800d0a761c9c01c8742807700ec2ce40559006201c01f874080770894133824b0446005413f85a50d5200ec02b40219422088c2b382670496089402a8a4b02c200840178a8d002a00ac29a804103190156125826714d601543cc82250b3a015e29d80150e4e1eac3d387970f4a1e741e3851d04350156354859d044a092c00a803b88ca099c01d8829024a1d0a01dc53b0072200c3a0882d12ce09144b482590ff500e609287330e8e1ce419c88cc806b14ec58d82590fe100be1258161125e08cc08589d6801726e401c8afd06de002c45b8a1e80570e744dc853506e6287c0718143132100861ce8a5f02c22a34119802100ee22dc25d836f02160be418a4021951a0e7429a89ff137200ec08e80210319009e1238b18804b008c131816103ca14ac0fd81f903ee27fc1ba818d07360102010c2f900dd007e59482d4801b04a4006822507ea049400286fb0e0600fc010400d824a08941fa838f000a0f1c00681050a6202ac111801f004a0364122863b06b20e9c5934025800a0414111801f004a1f042d28a4b04ce261426d89630f5e2b540cb8940804b001431187bc801b08941fa8005078e088c01280d9004e0fac015851f007e19741f387cd065a0ce429c87c7001a0b742a8402b800a1ea2013c3f5004a03641128223071e00141e380ab06b218a42e7801f0c760e9c592401f803e1fb2012c225000a1e5a010c2230df9007e3df803f0f9500363da803f0f8900160028a11001a04a40768a0f00d90036094811b001a00140768a11141e1b8c01a400d93ca00340028a11115e228c42f803f13c221da006ca11000a003400f881500aa09da00fc0ed141e001450886e300d100364f28129142216bc00288ab0e4601b4167854f113a08d4015832d018a2622002c129000a003404380ed14220f1c010835d06e20db400f802505d200bc345871f072e009c38b8a7b06820b8c113402784b62c0419184b701ee1c4a012c025005e1c52012c02700d61a2a00fc3d716560d741cf801f011a015c02f80df0e1e1c7c4ff89990a72145c38b832311c9008600680870b12284401286df0d16276c07286bf00ba1b6a002c129001a0d6c04381090b1203b450883e9078e023c0c780750ac20f5c218802105d216bc017871d0e3e001425983970a7201fc12b811f024226241868352805f0f5c595835b00ca264c01740218b1201642d780610e2a1b24010406182120fa42b084310b1226944fe806105be0b842218637046a143c3978169127625440b6896080eb023c0c7800d010e162450880250dbe16b4202840b0d161b5c26a855300ea00ac4c486cd06920f0c364408f801a021c1cf858914220f1c00f806907ae2cac1ae805705d2023406f81db13b627fc389871f0e3a145c29e800511c9023600f810901da1a7c054870e80af0d7400f80210e1e1c5405389c6803f153c35d400d8252021c08485891422015c09b8405001a007c09a840b0d161b442a7855313b61aec36684dd01ce082425b8023047616ac36d85d10dbd021e09485891422021c0768a11078e046c04685610122003400f86cd0d8a09cc1938683059e1aec318808f061102462c48056811b162450880250d9a1b1436f8327054628ac167854f0ab2095c04784a10d75021e2a9868b00af015c508855480ff001425989f880af284402b85530e0d015e0348a11023601fc02b870680ff153c09e8a11078e01fc29c8087011a20341828683108618c416782d90c3a22ea046c8411112221c12d886c810f0f1c508813d00fe14e44058087060a1fda043c11b03b2042438b80d1062101fe4398899111a125c4254057804601fc4ed8065070a02841048a2f0b5e015a034c129004900d60108722804b153c0128a1100b20084508870680430424076810713c226bc068802103b2089a012c54f1422016440a80251422025401a88ad0e4201fc4f0885d007e21d201aca11006a19fc4d089f30ab228441c78a51010d009650880690aa61c8450885530e3e0aa450880251456043c12b89ea80d328441e38069115a21344478467113501a65088559006a))) (q (q (ReplayFast.packedGroup 5 0x2403180e30062005c13d826306f605ba018c001009600c200bc39d007209fc00b8698800f003c1ce8001044a006c01d81050e5e00f40bb80710dce001c04589df07be00dc0198373160a034c0278a1e807b003c0008225007601644fd8105022e1cbc11f827901ea2ac406b86dd0a3a00f4001881f102e14ec2468399144100f6092879f0f3a0e5c01e4059820a0894028c0010e5e1d1c3a0873b00ae1ccc3a283c5091a090c014c3970051013e00086ec808705445738263037d0066000872f048e003400c4041801e03f40444025804a01c457d89350d9e0b5a01fc125003b078400e4039880e0fe400084ad0952169c2ae4023831200fc00080230e5e093401c88350aae09e413e898312be070c0e287f30e0a2004401880513e2261c3cb80c5121d00fe2ab80010e5e09340218223008200fc126802300021cbc13c827d126e05c40038229062e254c4888613041e28f40ab891a807f010c000872f02ea05ec13e803f128d010e000872f0b4209f44af816d129e00fe1148317007e254a020c3e70916122443d403f83d21b04489403b8d6a1a4c0028114807321943a980050f7604943a9402f900628443394017820203ac13d858a80271584032839f04460004595836d1326004c2c288b7002e0ed43324017800201ca009c00f0ac620fc254854903be11ec23f83b50779003e08d83e50072003c00b83eb0026088c34d8691073a1732009c02f024a00e400783d7050614d428b802f078e001400b83eb0026174c35886ad0a720aec47286a7063e0b32017c03b0b2d00761208018802f0e0c00b86a5000a1b5200bc3830072003c1eb85930d21004e0078013020a2c7c142811b050e004c524831b0146003c08286a48027003c01c835d0b29003e0078013050a046c1438a490636028c00b802e802700fc00b85d30812100c1fd84a5001e004c22e86c70dc21b2c36c8453090e16c44c540138072004c08d400f801e0074042803f8b8e00e200bc0390b8e005a01cc03b005e00fc01d8038807f00ec34d86908077003c00e803b00021454041403b8daa001434b4039801a165a017cb1f0d49005e0008016805b061c3294025830a293a010c2430e65007e1ea8534802b029404b4013868623c2005c0df01a9000e11188068003002c010810507d600541118225142200e428b824b0006098c13d8443004a0f5c01682a70002121400980d70222007c3fd882f1052207c40b84b312ce0ccc27a401f824a1e9c3d4879d05761eb2009c7410e8a1cec3a188090999000e0058021020a00542328223044a284401c856107d615b4125816b165200bc1fe827f0d1e05942bd857900fa) (ReplayFast.packedGroup 4 0x1c000872f00061d044148803105620b424482430a7614741e98145004e28841fa86790cea0e341cc86190c8e205c1bc8065019e114440f8a41008e208a005c22500021cbc017874107d60072004c0cf0e75001e0078007001616941a5803b00120e7413383450936019c2854009820a00240088746801300ac1fa822504460022008c00707ea00ac1c98225020a14c41a5800b008a169402b87310e6628441338a070e4e09fc0c4861301d200d2005c01700021cbc00583f5002a089401580190042004200ac749001a20ba005c03b001e001c14d839d06960414000872f00f60894111801b004a002c4c980cb062228ec00a80ef009a1a3c00f802d04f6016a016c0010e5e0b5c0b7401f873a0d6c1da838b0a1a007c17c8177045e249a005c00f044a001c1ea810501fa03ec50d83870216002a012c00700f60a6c1a5800104fa00c40128229045600b402080ca8063003c003827901ea09f40008223044a0a6c1a5872f11ee1a3c01681b901960124021402d8186264c00a4017820a20b43a38005155d001e1118225000e04141fa802b00a200260068054800f00044fd839d020a0894111801b000e00245228017034a2a3c1b98535160e0ebc1d8802d0479005e000872f04f609e4262816e8013001c1ce8001044a006c11181050e5e)) (q (ReplayFast.packedGroup 3 0x203c39b879b101e001439b40018b3a001c001800b00021d0c02b874514221c9c29d83eb0e920974004858d13ea164439883a10962014c39e849f0e7100260008225005e015c3a28003000e0e5c3a1853b00761a0434286470c7219841ca8a9507ea002439c40018006001c00281e7000e002c0018225001a00bc00283eb0446000439780d710120f5c1e3803b00a600fc3ce80cf0046004a005c0d7000e0894001800b1422079c0018007044a002c5088aaf000e000c112800b1422088c000872f0dba12241238397078e1474510853b042d002e000872f0e861d1c02b87330e8a090c24483c50051000e00582250076) (ReplayFast.packedGroup 0 0xc50880008007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15378 : (runProg 6 (evenMask 217) (s15378,get4 s15378 0) p15378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5344 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1345 92),(R u113 Z2512 113),Z3572⟩,⟨⟨(R u70 Z289 70),(R (R Z5699 u112 112) u124 124),(R u70 Z289 70),(R u70 Z289 70)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2720 113),Z3883⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z6600 u64 64),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z2006,Z2878,Z4778⟩,⟨⟨(R u70 Z1127 70),Z7805,(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u107 Z2228 107),Z3207,(R (R Z5178 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5393 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u92 (R u76 Z1442 76) 92),(R u49 Z2532 49),Z3707⟩,⟨⟨Z334,(R (R Z5776 u32 32) u124 124),Z334,Z334⟩,Z1782,Z2778,(R (R Z4192 u20 20) u84 84)⟩,⟨⟨Z776,Z7419,Z776,Z776⟩,Z2050,Z2965,(R Z4866 u32 32)⟩,⟨Z1158,(R u45 Z2300 45),Z3292,(R (R Z5201 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5542 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1536,(R u113 Z2602 113),Z3794⟩,⟨⟨(R u16 Z373 16),Z5819,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1875,Z2818,(R Z4432 u32 32)⟩,⟨⟨(R Z932 u84 84),(R Z7566 u64 64),(R Z932 u84 84),(R Z932 u84 84)⟩,Z2081,(R u107 Z3041 107),(R (R (R (R Z5083 u20 20) u78 78) u84 84) u112 112)⟩,⟨(R Z1199 u88 88),(R u45 Z2330 45),Z3382,Z5246⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z5627 u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1599 93),(R Z2677 u84 84),Z3858⟩,⟨⟨(R u76 Z499 76),Z6308,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u109 Z1925 109),Z2841,(R Z4584 u32 32)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7686 u64 64) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 (R u93 Z3141 93) 109),(R (R (R Z5152 u32 32) u78 78) u112 112)⟩,⟨Z1307,(R u45 (R u43 Z2394 43) 45),Z3498,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5362 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u92 Z1349 92),(R u113 Z2516 113),Z3633⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R Z5754 u32 32),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,Z1731,Z2749,Z3984⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6855 u64 64),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2020,(R Z2891 u88 88),(R (R Z4791 u20 20) u84 84)⟩,⟨⟨(R u70 Z1138 70),(R Z7841 u64 64),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u107 Z2239 107),Z3211,(R (R Z5185 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5408 u20 20) u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1497 93),(R u113 Z2552 113),Z3715⟩,⟨⟨Z343,(R (R Z5782 u32 32) u112 112),Z343,Z343⟩,(R u107 Z1819 107),Z2783,Z4228⟩,⟨⟨(R u16 Z792 16),(R Z7430 u88 88),(R u16 Z792 16),(R u16 Z792 16)⟩,Z2055,Z2991,(R (R Z5063 u32 32) u78 78)⟩,⟨Z1185,(R u45 Z2312 45),(R (R Z3311 u112 112) u124 124),(R (R (R Z5205 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5547 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1546 93),(R u113 Z2612 113),Z3810⟩,⟨⟨(R u70 Z392 70),(R Z5843 u112 112),(R u70 Z392 70),(R u70 Z392 70)⟩,Z1882,Z2822,(R Z4558 u32 32)⟩,⟨⟨(R Z957 u20 20),Z7601,(R Z957 u20 20),(R Z957 u20 20)⟩,Z2088,(R Z3047 u124 124),(R (R (R Z5087 u20 20) u78 78) u84 84)⟩,⟨(R (R Z1223 u20 20) u32 32),(R u45 Z2334 45),Z3452,Z5254⟩⟩,⟨⟨⟨Z194,(R Z5645 u112 112),Z194,Z194⟩,Z1606,(R u49 Z2682 49),Z3863⟩,⟨⟨(R u43 Z531 43),(R Z6404 u88 88),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1943,Z2847,(R (R Z4700 u112 112) u124 124)⟩,⟨⟨Z1091,Z7771,Z1091,Z1091⟩,Z2178,(R u109 (R u93 Z3150 93) 109),(R Z5157 u78 78)⟩,⟨Z1315,(R u109 (R u107 Z2421 107) 109),Z3506,(R Z5305 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5378 u20 20) u32 32) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1374,(R u49 Z2523 49),Z3652⟩,⟨⟨Z320,(R Z5760 u32 32),Z320,Z320⟩,Z1756,Z2757,(R Z4124 u78 78)⟩,⟨⟨(R u16 Z687 16),(R Z7201 u64 64),(R u16 Z687 16),(R u16 Z687 16)⟩,Z2038,(R u113 Z2934 113),(R Z4833 u112 112)⟩,⟨Z1149,(R u43 Z2244 43),(R Z3236 u64 64),(R (R Z5191 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5412 u20 20) u84 84) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1507 93),(R u113 Z2556 113),Z3758⟩,⟨⟨Z349,(R Z5788 u32 32),Z349,Z349⟩,Z1849,Z2795,Z4252⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7457,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2060,(R Z2995 u124 124),(R (R (R Z5074 u20 20) u78 78) u84 84)⟩,⟨Z1190,(R u109 Z2317 109),(R (R Z3316 u112 112) u124 124),(R Z5225 u32 32)⟩⟩,⟨⟨⟨Z139,(R Z5561 u112 112),Z139,Z139⟩,(R u93 Z1552 93),Z2628,Z3817⟩,⟨⟨(R u65 Z440 65),(R Z5864 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1886,Z2833,(R Z4566 u32 32)⟩,⟨⟨(R Z983 u84 84),(R Z7631 u64 64),(R Z983 u84 84),(R Z983 u84 84)⟩,(R Z2097 u112 112),(R Z3076 u28 28),(R Z5119 u78 78)⟩,⟨(R (R Z1227 u20 20) u32 32),(R u45 Z2338 45),Z3460,(R Z5269 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5668 u32 32),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R u93 Z1611 93),(R u49 Z2694 49),Z3874⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z6484 u88 88),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,(R u70 Z1979 70),Z2856,(R Z4760 u78 78)⟩,⟨⟨Z1099,(R Z7786 u64 64),Z1099,Z1099⟩,Z2204,(R Z3180 u64 64),(R Z5166 u78 78)⟩,⟨Z1325,(R u49 Z2495 49),Z3524,(R (R (R Z5322 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5386 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 Z1388 92),(R u49 Z2528 49),Z3677⟩,⟨⟨Z330,(R (R Z5771 u32 32) u124 124),Z330,Z330⟩,Z1774,Z2771,(R Z4164 u78 78)⟩,⟨⟨(R Z772 u80 80),(R Z7289 u64 64),(R Z772 u80 80),(R Z772 u80 80)⟩,Z2046,Z2947,(R Z4862 u32 32)⟩,⟨Z1154,(R u43 Z2250 43),Z3260,(R (R Z5196 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5484,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1516 93),(R u49 Z2579 49),Z3762⟩,⟨⟨(R u16 Z361 16),(R Z5797 u112 112),(R u16 Z361 16),(R u16 Z361 16)⟩,Z1862,Z2810,(R (R Z4299 u20 20) u84 84)⟩,⟨⟨Z883,(R Z7485 u64 64),Z883,Z883⟩,Z2066,(R u43 Z3005 43),(R (R (R Z5079 u20 20) u78 78) u84 84)⟩,⟨(R Z1195 u88 88),(R u109 Z2326 109),Z3352,(R Z5242 u112 112)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5593 u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1589,Z2660,Z3828⟩,⟨⟨Z478,(R Z6124 u88 88),Z478,Z478⟩,(R u45 Z1892 45),Z2837,(R Z4576 u32 32)⟩,⟨⟨Z988,(R (R Z7659 u64 64) u88 88),Z988,Z988⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3108 45),(R (R Z5133 u78 78) u112 112)⟩,⟨(R u93 Z1286 93),(R u109 Z2363 109),Z3491,(R Z5273 u32 32)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z5682 u112 112),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u92 Z1652 92),(R u113 Z2713 113),Z3878⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z6596,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u70 Z1988 70),Z2867,(R (R Z4768 u20 20) u84 84)⟩,⟨⟨Z1106,(R Z7796 u64 64),Z1106,Z1106⟩,(R u43 Z2213 43),Z3195,(R (R Z5173 u78 78) u112 112)⟩,⟨(R u92 Z1336 92),(R u113 Z2508 113),Z3547,(R (R Z5332 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5347 u20 20) u84 84) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u92 Z1346 92),(R u113 Z2513 113),Z3575⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z5700 u112 112),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2725 113),Z3884⟩,⟨⟨(R u45 Z622 45),(R Z6700 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,Z2015,(R Z2888 u88 88),(R Z4781 u124 124)⟩,⟨⟨Z1128,(R Z7814 u64 64),Z1128,Z1128⟩,(R u107 Z2230 107),Z3208,(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5398 u20 20) u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 (R u76 Z1445 76) 92),(R u113 Z2549 113),Z3708⟩,⟨⟨Z335,(R Z5778 u32 32),Z335,Z335⟩,(R u43 Z1789 43),Z2780,(R Z4214 u32 32)⟩,⟨⟨(R u16 Z779 16),(R Z7422 u64 64),(R u16 Z779 16),(R u16 Z779 16)⟩,Z2051,Z2978,(R Z4867 u32 32)⟩,⟨Z1161,(R u45 Z2307 45),Z3294,(R (R Z5202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5543 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1537,(R u113 Z2603 113),Z3795⟩,⟨⟨(R u70 Z380 70),(R Z5828 u112 112),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1876,Z2819,(R Z4476 u32 32)⟩,⟨⟨(R Z933 u84 84),(R Z7569 u88 88),(R Z933 u84 84),(R Z933 u84 84)⟩,Z2082,(R u107 Z3042 107),(R (R (R Z5084 u20 20) u78 78) u84 84)⟩,⟨Z1205,(R u45 Z2331 45),Z3388,(R Z5248 u32 32)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5630,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u93 Z1600 93),(R (R Z2678 u84 84) u124 124),Z3859⟩,⟨⟨(R u76 Z500 76),Z6316,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u109 Z1930 109),Z2843,(R Z4586 u32 32)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7687 u64 64) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2155,(R u109 Z3143 109),(R (R (R Z5154 u32 32) u78 78) u124 124)⟩,⟨Z1312,(R u45 (R u43 Z2395 43) 45),Z3500,(R Z5295 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5373 u20 20) u32 32) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1352,(R u113 Z2517 113),Z3635⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z5755 u32 32),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,Z1742,Z2750,(R Z4010 u32 32)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6857,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2021,(R Z2892 u88 88),(R (R (R Z4794 u20 20) u84 84) u112 112)⟩,⟨⟨(R u70 Z1140 70),(R Z7845 u64 64),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u107 Z2241 107),(R Z3232 u64 64),(R (R Z5186 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z5409 u20 20) u84 84) u112 112) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u93 Z1500 93),(R u113 Z2553 113),Z3716⟩,⟨⟨Z346,(R Z5785 u32 32),Z346,Z346⟩,(R u107 Z1828 107),Z2784,(R Z4236 u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7433 u64 64) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2056,Z2992,(R (R Z5068 u78 78) u112 112)⟩,⟨Z1186,(R u109 Z2313 109),(R (R Z3313 u112 112) u124 124),(R (R Z5206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5548 u32 32) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1547 93),(R u113 Z2614 113),Z3811⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5844 u112 112) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1883,Z2823,(R Z4560 u32 32)⟩,⟨⟨(R Z959 u20 20),(R Z7604 u64 64),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2091,(R Z3073 u64 64),(R Z5098 u78 78)⟩,⟨(R Z1224 u20 20),(R u45 Z2335 45),Z3454,Z5256⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5646 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1607,(R u49 Z2686 49),Z3866⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z6416,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,Z1955,Z2850,(R (R (R Z4752 u20 20) u78 78) u84 84)⟩,⟨⟨Z1095,Z7772,Z1095,Z1095⟩,Z2201,(R u109 (R u93 Z3151 93) 109),(R Z5158 u78 78)⟩,⟨Z1316,(R Z2456 u64 64),Z3517,(R Z5307 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5379 u20 20) u32 32) u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1377,(R u49 Z2525 49),Z3671⟩,⟨⟨Z323,(R Z5761 u32 32),Z323,Z323⟩,Z1768,Z2760,(R (R (R Z4126 u20 20) u78 78) u84 84)⟩,⟨⟨(R Z696 u6 6),(R (R Z7237 u64 64) u88 88),(R Z696 u6 6),(R Z696 u6 6)⟩,Z2041,(R u113 Z2937 113),(R Z4839 u32 32)⟩,⟨Z1151,(R u43 Z2245 43),Z3238,(R (R Z5193 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5413 u20 20) u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u93 Z1513 93),(R u113 Z2557 113),Z3759⟩,⟨⟨Z352,Z5789,Z352,Z352⟩,Z1850,Z2796,(R (R (R Z4274 u20 20) u32 32) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7460 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2061,(R Z2996 u124 124),(R (R (R Z5075 u20 20) u78 78) u84 84)⟩,⟨Z1191,(R u109 Z2320 109),Z3322,Z5235⟩⟩,⟨⟨⟨Z141,(R Z5567 u112 112),Z141,Z141⟩,(R u93 Z1554 93),Z2645,Z3818⟩,⟨⟨(R u65 Z446 65),(R (R Z5866 u112 112) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1887,Z2834,(R Z4568 u32 32)⟩,⟨⟨(R Z984 u84 84),(R (R Z7642 u64 64) u88 88),(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z2099 u112 112),(R (R Z3077 u28 28) u64 64),(R Z5123 u78 78)⟩,⟨Z1254,(R u45 Z2339 45),Z3464,(R Z5270 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5669 u32 32) u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R u93 Z1612 93),(R u49 Z2700 49),Z3875⟩,⟨⟨(R u107 Z551 107),(R (R Z6492 u64 64) u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1981,Z2859,(R Z4761 u78 78)⟩,⟨⟨Z1100,(R Z7790 u64 64),Z1100,Z1100⟩,Z2205,(R Z3181 u64 64),(R Z5168 u78 78)⟩,⟨(R Z1333 u28 28),(R u49 Z2505 49),Z3525,(R (R Z5327 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5390 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u92 Z1389 92),(R u49 Z2529 49),Z3679⟩,⟨⟨Z331,(R Z5772 u32 32),Z331,Z331⟩,Z1775,Z2772,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z773 u80 80),(R Z7410 u64 64),(R Z773 u80 80),(R Z773 u80 80)⟩,Z2047,Z2958,(R (R Z4863 u32 32) u112 112)⟩,⟨Z1155,(R u107 Z2270 107),Z3261,(R (R (R Z5198 u20 20) u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5490,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1517 93),(R u49 Z2588 49),Z3763⟩,⟨⟨Z363,Z5798,Z363,Z363⟩,Z1869,Z2815,(R Z4382 u32 32)⟩,⟨⟨(R Z904 u20 20),(R Z7487 u64 64),(R Z904 u20 20),(R Z904 u20 20)⟩,Z2069,(R u43 Z3009 43),(R (R (R Z5080 u20 20) u78 78) u84 84)⟩,⟨(R Z1196 u88 88),(R u109 Z2327 109),Z3353,Z5243⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5614 u32 32) u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1590,Z2666,Z3829⟩,⟨⟨(R Z480 u12 12),Z6160,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u45 Z1899 45),Z2838,(R (R Z4578 u32 32) u124 124)⟩,⟨⟨(R Z1063 u29 29),(R Z7663 u88 88),(R Z1063 u29 29),(R Z1063 u29 29)⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3134 109),(R Z5134 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z2381 u78 78) u112 112),Z3493,(R (R Z5274 u32 32) u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z5685,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u92 Z1658 92),(R u113 Z2714 113),Z3880⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z6597 u64 64),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u70 Z1989 70),Z2868,Z4771⟩,⟨⟨Z1108,Z7797,Z1108,Z1108⟩,(R u43 Z2214 43),Z3196,(R Z5174 u78 78)⟩,⟨(R u92 Z1337 92),(R u113 Z2509 113),Z3550,(R (R (R Z5335 u20 20) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5350 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u92 Z1347 92),(R u113 Z2514 113),Z3613⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z5701 u112 112),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,(R u113 (R u65 Z1720 65) 113),Z2734,Z3885⟩,⟨⟨(R u109 Z657 109),(R Z6708 u64 64),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2017,(R Z2889 u88 88),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨(R u70 Z1129 70),(R Z7817 u64 64),(R u70 Z1129 70),(R u70 Z1129 70)⟩,(R u107 Z2235 107),Z3209,(R (R Z5180 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 (R u76 Z1451 76) 92),(R u113 Z2550 113),Z3710⟩,⟨⟨Z336,(R (R (R Z5780 u32 32) u112 112) u124 124),Z336,Z336⟩,(R u107 Z1815 107),Z2781,(R Z4216 u32 32)⟩,⟨⟨(R u16 Z781 16),(R Z7425 u88 88),(R u16 Z781 16),(R u16 Z781 16)⟩,Z2052,Z2989,(R Z4889 u112 112)⟩,⟨Z1164,(R u45 Z2309 45),Z3299,(R (R (R Z5203 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5544 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1538,(R u113 Z2604 113),Z3799⟩,⟨⟨(R u70 Z383 70),(R (R Z5829 u112 112) u124 124),(R u70 Z383 70),(R u70 Z383 70)⟩,Z1879,Z2820,(R Z4554 u32 32)⟩,⟨⟨Z934,(R Z7574 u88 88),Z934,Z934⟩,Z2085,(R u107 Z3044 107),(R (R (R (R Z5085 u20 20) u78 78) u84 84) u124 124)⟩,⟨Z1217,(R u45 Z2332 45),Z3417,Z5249⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5643 u112 112),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u93 Z1601 93),(R (R Z2679 u84 84) u124 124),Z3860⟩,⟨⟨(R u76 Z501 76),Z6344,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u109 Z1931 109),Z2844,(R Z4588 u32 32)⟩,⟨⟨(R u93 Z1077 93),(R Z7704 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2175,(R u109 Z3145 109),(R (R Z5155 u32 32) u78 78)⟩,⟨Z1313,(R u109 (R u107 Z2419 107) 109),Z3501,(R Z5300 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5375 u20 20) u32 32) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1353,(R u113 Z2518 113),Z3639⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (R Z5758 u32 32) u124 124),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,Z1754,Z2754,(R Z4012 u32 32)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7144 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2026,(R u113 Z2921 113),(R (R Z4795 u20 20) u84 84)⟩,⟨⟨(R Z1143 u88 88),(R Z7852 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2242,(R Z3234 u64 64),(R (R Z5187 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5410 u20 20) u84 84) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1503 93),(R u113 Z2554 113),Z3733⟩,⟨⟨Z347,(R (R Z5786 u32 32) u124 124),Z347,Z347⟩,(R u107 Z1830 107),Z2785,Z4240⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7443 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2057,(R Z2993 u124 124),(R (R Z5070 u78 78) u124 124)⟩,⟨Z1187,(R u109 Z2315 109),(R Z3314 u112 112),(R (R Z5207 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5549 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1549 93),(R u113 Z2616 113),Z3813⟩,⟨⟨(R u1 Z411 1),(R Z5845 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1884,Z2828,(R Z4562 u32 32)⟩,⟨⟨Z980,(R Z7611 u64 64),Z980,Z980⟩,Z2094,(R (R Z3074 u28 28) u64 64),(R Z5106 u78 78)⟩,⟨(R Z1225 u32 32),(R u45 Z2336 45),Z3455,Z5257⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5663 u32 32),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R u93 Z1609 93),(R u49 Z2687 49),Z3868⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z6440,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,(R Z1965 u6 6),Z2852,(R (R Z4758 u32 32) u78 78)⟩,⟨⟨Z1096,(R Z7775 u64 64),Z1096,Z1096⟩,Z2202,Z3158,(R Z5161 u78 78)⟩,⟨Z1317,(R u49 Z2490 49),Z3519,(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5381 u20 20) u32 32) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1383 u28 28),(R u49 Z2526 49),Z3672⟩,⟨⟨Z328,(R Z5768 u32 32),Z328,Z328⟩,Z1771,Z2762,(R (R (R Z4128 u20 20) u78 78) u84 84)⟩,⟨⟨(R u16 Z732 16),(R Z7247 u64 64),(R u16 Z732 16),(R u16 Z732 16)⟩,Z2043,Z2942,(R Z4860 u32 32)⟩,⟨Z1152,(R u43 Z2247 43),Z3242,(R (R Z5194 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5435,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u93 Z1514 93),(R u113 Z2558 113),Z3760⟩,⟨⟨Z353,(R Z5791 u112 112),Z353,Z353⟩,Z1853,Z2797,(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7464,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2063,(R Z2998 u124 124),(R (R (R Z5076 u20 20) u78 78) u84 84)⟩,⟨Z1193,(R u109 Z2321 109),Z3328,Z5238⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5577 u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1560,(R Z2650 u20 20),Z3823⟩,⟨⟨Z455,(R (R Z5867 u112 112) u124 124),Z455,Z455⟩,Z1888,Z2835,(R (R Z4572 u32 32) u112 112)⟩,⟨⟨(R Z985 u84 84),(R Z7652 u88 88),(R Z985 u84 84),(R Z985 u84 84)⟩,(R Z2100 u112 112),(R (R Z3078 u28 28) u64 64),(R (R Z5124 u78 78) u124 124)⟩,⟨(R u93 Z1281 93),(R u109 Z2360 109),Z3488,(R Z5271 u32 32)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5670 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1613 93),(R u113 Z2708 113),Z3876⟩,⟨⟨(R u107 Z556 107),Z6500,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u70 Z1982 70),(R Z2861 u64 64),(R Z4762 u78 78)⟩,⟨⟨Z1102,(R Z7793 u64 64),Z1102,Z1102⟩,Z2206,(R Z3182 u64 64),(R (R Z5169 u78 78) u124 124)⟩,⟨(R u92 Z1334 92),(R u113 Z2506 113),Z3545,(R (R Z5328 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5391 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u92 Z1391 92),(R u49 Z2530 49),Z3680⟩,⟨⟨Z332,(R Z5773 u32 32),Z332,Z332⟩,Z1780,Z2774,(R (R Z4180 u78 78) u124 124)⟩,⟨⟨(R Z774 u80 80),(R Z7411 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,Z2048,Z2959,(R Z4864 u32 32)⟩,⟨Z1156,(R u107 (R u76 Z2272 76) 107),Z3262,(R (R Z5199 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5516 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1518 93),(R u49 Z2590 49),Z3774⟩,⟨⟨(R u16 Z370 16),(R Z5807 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,Z1870,Z2816,(R Z4384 u32 32)⟩,⟨⟨(R Z906 u20 20),(R Z7488 u64 64),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2076,(R u43 Z3018 43),(R (R (R Z5081 u20 20) u78 78) u84 84)⟩,⟨(R Z1197 u88 88),(R u109 Z2328 109),Z3357,(R Z5244 u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z5615 u32 32),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,Z1591,(R Z2675 u124 124),Z3830⟩,⟨⟨(R u76 Z488 76),Z6300,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u109 Z1918 109),Z2839,(R (R Z4580 u32 32) u124 124)⟩,⟨⟨(R Z1064 u29 29),(R (R Z7666 u64 64) u88 88),(R Z1064 u29 29),(R Z1064 u29 29)⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3137 109),(R (R Z5135 u78 78) u124 124)⟩,⟨(R u93 Z1293 93),(R u45 (R u43 Z2383 43) 45),Z3495,(R Z5275 u32 32)⟩⟩,⟨⟨⟨(R u70 Z285 70),(R Z5688 u112 112),(R u70 Z285 70),(R u70 Z285 70)⟩,(R u92 Z1664 92),(R u113 Z2718 113),Z3881⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z6598 u64 64),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1990,Z2869,Z4772⟩,⟨⟨Z1110,Z7803,Z1110,Z1110⟩,(R u43 Z2222 43),Z3202,(R (R Z5175 u78 78) u124 124)⟩,⟨Z1343,(R u113 Z2510 113),Z3551,(R (R Z5336 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1348 92),(R u113 Z2515 113),Z3620⟩,⟨⟨(R u70 Z296 70),(R Z5753 u32 32),(R u70 Z296 70),(R u70 Z296 70)⟩,(R u113 (R u65 Z1723 65) 113),Z2748,(R Z3980 u78 78)⟩,⟨⟨(R u109 Z659 109),(R Z6712 u64 64),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2018,(R Z2890 u88 88),(R (R (R Z4789 u20 20) u32 32) u84 84)⟩,⟨⟨(R u70 Z1131 70),(R Z7839 u64 64),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u107 Z2238 107),Z3210,(R (R (R Z5184 u78 78) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5404 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R u113 Z2551 113),Z3713⟩,⟨⟨Z340,(R (R Z5781 u32 32) u112 112),Z340,Z340⟩,(R u107 Z1818 107),Z2782,Z4220⟩,⟨⟨(R u16 Z786 16),(R Z7426 u88 88),(R u16 Z786 16),(R u16 Z786 16)⟩,Z2054,Z2990,(R (R (R Z5057 u20 20) u78 78) u84 84)⟩,⟨Z1167,(R u45 Z2311 45),Z3305,(R (R Z5204 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5545 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1539,(R u113 Z2605 113),Z3800⟩,⟨⟨Z386,(R Z5830 u112 112),Z386,Z386⟩,Z1881,Z2821,(R Z4556 u32 32)⟩,⟨⟨Z936,(R (R Z7577 u64 64) u88 88),Z936,Z936⟩,Z2087,(R u107 Z3045 107),(R (R (R Z5086 u20 20) u78 78) u84 84)⟩,⟨(R (R Z1222 u20 20) u32 32),(R u45 Z2333 45),Z3451,Z5251⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5644 u112 112) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u93 Z1602 93),(R (R Z2680 u84 84) u124 124),Z3861⟩,⟨⟨(R Z510 u78 78),Z6352,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1939,Z2846,(R Z4656 u112 112)⟩,⟨⟨(R u93 Z1083 93),(R Z7729 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2176,(R u109 (R u93 Z3147 93) 109),(R (R Z5156 u32 32) u78 78)⟩,⟨Z1314,(R u109 (R u107 Z2420 107) 109),Z3505,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5377 u20 20) u32 32) u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1371,(R u113 Z2521 113),Z3641⟩,⟨⟨Z300,(R Z5759 u32 32),Z300,Z300⟩,Z1755,Z2756,(R Z4032 u112 112)⟩,⟨⟨(R u16 Z683 16),(R Z7169 u64 64),(R u16 Z683 16),(R u16 Z683 16)⟩,Z2032,(R u113 Z2928 113),(R Z4816 u32 32)⟩,⟨Z1148,(R u43 Z2243 43),(R Z3235 u64 64),(R (R Z5190 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5411 u20 20) u84 84) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1506 93),(R u113 Z2555 113),Z3756⟩,⟨⟨Z348,(R (R Z5787 u32 32) u124 124),Z348,Z348⟩,Z1837,Z2786,(R Z4244 u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7453,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2058,(R Z2994 u124 124),(R (R (R Z5073 u20 20) u78 78) u84 84)⟩,⟨Z1189,(R u109 Z2316 109),(R (R Z3315 u112 112) u124 124),Z5222⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5550 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1550 93),(R u113 Z2617 113),Z3816⟩,⟨⟨(R u65 Z437 65),(R (R Z5863 u112 112) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1885,Z2831,(R Z4564 u32 32)⟩,⟨⟨Z981,(R Z7629 u64 64),Z981,Z981⟩,(R Z2096 u112 112),(R (R Z3075 u28 28) u64 64),(R Z5111 u78 78)⟩,⟨(R (R Z1226 u20 20) u32 32),(R u45 Z2337 45),Z3458,(R Z5268 u32 32)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5666 u32 32),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,(R u93 Z1610 93),(R u49 Z2688 49),Z3873⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z6460 u88 88),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,(R Z1967 u6 6),Z2853,(R Z4759 u78 78)⟩,⟨⟨Z1097,(R Z7781 u64 64),Z1097,Z1097⟩,Z2203,(R Z3179 u64 64),(R Z5165 u78 78)⟩,⟨Z1324,(R u49 Z2491 49),Z3521,(R (R (R Z5317 u20 20) u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5385 u20 20) u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1385 u28 28),(R u49 Z2527 49),Z3675⟩,⟨⟨Z329,(R Z5770 u32 32),Z329,Z329⟩,Z1772,Z2769,(R (R Z4152 u32 32) u78 78)⟩,⟨⟨Z750,(R Z7264 u64 64),Z750,Z750⟩,Z2044,Z2946,(R Z4861 u32 32)⟩,⟨Z1153,(R u43 Z2248 43),Z3250,(R (R Z5195 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5441,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u93 Z1515 93),(R u49 Z2576 49),Z3761⟩,⟨⟨Z359,Z5792,Z359,Z359⟩,Z1856,Z2807,(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7467 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2064,Z2999,(R (R (R (R Z5078 u20 20) u32 32) u78 78) u84 84)⟩,⟨Z1194,(R u109 Z2324 109),Z3351,Z5241⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5579 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1572,(R Z2651 u20 20),Z3825⟩,⟨⟨Z459,Z6120,Z459,Z459⟩,Z1889,Z2836,(R Z4574 u32 32)⟩,⟨⟨(R Z986 u84 84),(R Z7656 u88 88),(R Z986 u84 84),(R Z986 u84 84)⟩,(R Z2101 u112 112),Z3105,(R Z5130 u78 78)⟩,⟨Z1283,(R u109 Z2361 109),Z3489,(R (R Z5272 u32 32) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5671 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1614 93),(R u113 Z2712 113),Z3877⟩,⟨⟨(R u107 Z557 107),Z6528,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u70 Z1985 70),(R Z2866 u64 64),(R Z4764 u78 78)⟩,⟨⟨Z1104,(R Z7795 u64 64),Z1104,Z1104⟩,(R u43 Z2212 43),(R Z3184 u64 64),(R Z5170 u78 78)⟩,⟨(R u92 Z1335 92),(R u113 Z2507 113),Z3546,(R (R (R Z5330 u20 20) u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5392 u20 20) u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1395 92),(R u49 Z2531 49),Z3684⟩,⟨⟨Z333,(R (R Z5774 u32 32) u112 112),Z333,Z333⟩,Z1781,Z2775,(R (R Z4190 u20 20) u84 84)⟩,⟨⟨(R Z775 u80 80),Z7414,(R Z775 u80 80),(R Z775 u80 80)⟩,Z2049,Z2962,(R (R Z4865 u32 32) u124 124)⟩,⟨Z1157,(R u107 (R u76 Z2277 76) 107),Z3263,(R (R Z5200 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5527 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1519,(R u49 Z2591 49),Z3793⟩,⟨⟨Z372,(R Z5818 u112 112),Z372,Z372⟩,Z1873,Z2817,(R Z4430 u32 32)⟩,⟨⟨(R Z930 u84 84),(R Z7538 u64 64),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2078,(R u107 Z3037 107),(R (R (R Z5082 u20 20) u78 78) u84 84)⟩,⟨(R Z1198 u88 88),Z2329,Z3359,Z5245⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5616 u32 32),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1592,(R (R Z2676 u84 84) u124 124),Z3854⟩,⟨⟨(R u76 Z489 76),(R Z6304 u88 88),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u109 Z1924 109),Z2840,(R Z4582 u32 32)⟩,⟨⟨Z1065,(R (R Z7684 u64 64) u88 88),Z1065,Z1065⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3139 109),(R Z5136 u78 78)⟩,⟨Z1304,(R u45 (R u43 Z2393 43) 45),Z3496,(R Z5276 u32 32)⟩⟩,⟨⟨⟨(R u70 Z286 70),(R Z5698 u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,(R (R Z1675 u80 80) u88 88),(R u113 Z2719 113),Z3882⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z6599 u64 64),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,Z1996,Z2872,(R Z4774 u32 32)⟩,⟨⟨Z1113,Z7804,Z1113,Z1113⟩,(R u43 Z2225 43),Z3206,(R Z5176 u78 78)⟩,⟨(R u92 Z1344 92),(R u113 Z2511 113),Z3570,(R (R Z5339 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15378 ok15378)
