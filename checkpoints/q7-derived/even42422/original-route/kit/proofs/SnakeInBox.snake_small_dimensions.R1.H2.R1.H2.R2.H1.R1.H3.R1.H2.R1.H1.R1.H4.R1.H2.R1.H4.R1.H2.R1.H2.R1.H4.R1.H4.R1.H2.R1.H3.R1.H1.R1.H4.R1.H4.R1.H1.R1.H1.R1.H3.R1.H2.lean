import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30226 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207215) (lf 8317831799152708) (lf 3589)) (node (lf 14105727497) (lf 7893826718952472) (lf 14105727497) (lf 14105727497)) (node (lf 5876288089845695494) (lf 58543142) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62248619) (lf 31181557796) (lf 62248619) (lf 62248619))) (node (node (lf 27022135943) (lf 16518886776856) (lf 27022135943) (lf 27022135943)) (node (lf 62738063) (lf 7261196016713758) (lf 62738063) (lf 62738063)) (node (lf 8389164117101710) (lf 34421712492) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34557254321) (lf 31729965136) (lf 34557254321) (lf 34557254321))) (node (node (lf 14317311563912) (lf 15420057501768) (lf 14317311563912) (lf 14317311563912)) (node (lf 33201943223) (lf 8457055581008950) (lf 33201943223) (lf 33201943223)) (node (lf 31769177) (lf 8600947992350728) (lf 31769177) (lf 31769177)) (node (lf 34560925375) (lf 6908253855309862) (lf 34560925375) (lf 34560925375))) (node (node (lf 40446092) (lf 24465414198) (lf 40446092) (lf 40446092)) (node (lf 17062723103) (lf 16518473619520) (lf 17062723103) (lf 17062723103)) (node (lf 120483) (lf 8386543760207884) (lf 120483) (lf 120483)) (node (lf 214327) (lf 16241447172144) (lf 214327) (lf 214327)))) (node (node (node (lf 68101) (lf 211325) (lf 8601235755161704) (lf 68101)) (node (lf 31319216777) (lf 13214572118040) (lf 31319216777) (lf 31319216777)) (node (lf 5911824443228325896) (lf 131295) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248164) (lf 25545964586) (lf 62248164) (lf 62248164))) (node (node (lf 3938827) (lf 13425306530856) (lf 3938827) (lf 3938827)) (node (lf 50684561) (lf 8459663699918878) (lf 50684561) (lf 50684561)) (node (lf 32405562063) (lf 31174217736) (lf 32405562063) (lf 32405562063)) (node (lf 60019) (lf 8174203796737060) (lf 60019) (lf 60019))) (node (node (lf 78485) (lf 15420862808142) (lf 78485) (lf 78485)) (node (lf 16255315497) (lf 14180660320310) (lf 16255315497) (lf 16255315497)) (node (lf 128733) (lf 24732790796) (lf 128733) (lf 128733)) (node (lf 197891) (lf 8319477040074790) (lf 197891) (lf 197891))) (node (node (lf 15281266961550) (lf 14182019800128) (lf 15281266961550) (lf 15281266961550)) (node (lf 25684700831) (lf 26875041864) (lf 25684700831) (lf 25684700831)) (node (lf 61196965) (lf 17623361310732) (lf 61196965) (lf 61196965)) (node (lf 209221) (lf 8390122004863024) (lf 209221) (lf 209221)))) (node (node (node (lf 43330181) (lf 22591381544) (lf 43330181) (lf 43330181)) (node (lf 11291149) (lf 15413595389976) (lf 11291149) (lf 11291149)) (node (lf 28089931) (lf 29975148586) (lf 28089931) (lf 28089931)) (node (lf 63299279) (lf 31990012976) (lf 63299279) (lf 63299279))) (node (node (lf 73231) (lf 15419383005238) (lf 73231) (lf 73231)) (node (lf 49112723) (lf 12804402738216) (lf 49112723) (lf 49112723)) (node (lf 45657131028) (lf 8314937528044552) (lf 45657131028) (lf 45657131028)) (node (lf 13237654830239800) (lf 8385997225615396) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 48053911) (lf 13214578409496) (lf 48053911) (lf 48053911)) (node (lf 48583321) (lf 7261199774810170) (lf 48583321) (lf 48583321)) (node (lf 115423) (lf 8385169370662924) (lf 115423) (lf 115423)) (node (lf 198933) (lf 17616926699562) (lf 198933) (lf 198933))) (node (node (lf 85543) (lf 15420849438798) (lf 85543) (lf 85543)) (node (lf 11263474171670576) (lf 16522768597068) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 60657319) (lf 17615845613582) (lf 60657319) (lf 60657319)) (node (lf 211285) (lf 34408003640) (lf 211285) (lf 211285)))) (node (node (node (lf 43855495) (lf 32255058032) (lf 43855495) (lf 43855495)) (node (lf 50160299) (lf 7049402587835422) (lf 50160299) (lf 50160299)) (node (lf 106063) (lf 31193878588) (lf 106063) (lf 106063)) (node (lf 15194169905) (lf 51415100) (lf 15194169905) (lf 15194169905))) (node (node (lf 41754247) (lf 13769707917376) (lf 41754247) (lf 41754247)) (node (lf 32797451428) (lf 15415736571944) (lf 32797451428) (lf 32797451428)) (node (lf 108231) (lf 17615844040712) (lf 108231) (lf 108231)) (node (lf 17488499299514) (lf 8316590553594916) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 14868143220872) (lf 16513918623774) (lf 14868143220872) (lf 14868143220872)) (node (lf 13081846043802) (lf 8458430507424826) (lf 13081846043802) (lf 13081846043802)) (node (lf 52837) (lf 17615039779852) (lf 52837) (lf 52837)) (node (lf 204069) (lf 8319477576945706) (lf 204069) (lf 204069))) (node (node (lf 5513169417) (lf 8947708622027800) (lf 5513169417) (lf 5513169417)) (node (lf 101059) (lf 15972884860936) (lf 101059) (lf 101059)) (node (lf 32407669449) (lf 12114507882516) (lf 32407669449) (lf 32407669449)) (node (lf 211297) (lf 16793889441852) (lf 211297) (lf 211297))))) (node (node (node (node (lf 71301) (lf 216433) (lf 8601230923323460) (lf 71301)) (node (lf 31317118629) (lf 6768201681630232) (lf 31317118629) (lf 31317118629)) (node (lf 54365831) (lf 58548272) (lf 54365831) (lf 54365831)) (node (lf 65918635) (lf 67192868) (lf 65918635) (lf 65918635))) (node (node (lf 22722974341) (lf 13424767036446) (lf 22722974341) (lf 22722974341)) (node (lf 16380783056014) (lf 8950045889560606) (lf 16380783056014) (lf 16380783056014)) (node (lf 15187877453) (lf 5990982246471688) (lf 15187877453) (lf 15187877453)) (node (lf 32407659185) (lf 32004693096) (lf 32407659185) (lf 32407659185))) (node (node (lf 47000211) (lf 26875039811) (lf 47000211) (lf 47000211)) (node (lf 33201942195) (lf 13218587115574) (lf 33201942195) (lf 33201942195)) (node (lf 31765017) (lf 17624970881032) (lf 31765017) (lf 31765017)) (node (lf 9024755801373886) (lf 17615851905062) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 29568346252) (lf 24465436726) (lf 29568346252) (lf 29568346252)) (node (lf 17062194719) (lf 8458431312731200) (lf 17062194719) (lf 17062194719)) (node (lf 8530729332999330) (lf 13487825778700) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 210235) (lf 8316592164207664) (lf 210235) (lf 210235)))) (node (node (node (lf 18092549) (lf 219517) (lf 17624997095532) (lf 18092549)) (node (lf 8175442375036040) (lf 7895063669542936) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31327621829) (lf 15348108648484) (lf 31327621829) (lf 31327621829)) (node (lf 17075330639) (lf 31720003626) (lf 17075330639) (lf 17075330639))) (node (node (lf 44898955) (lf 15419379335208) (lf 44898955) (lf 44898955)) (node (lf 32397157033) (lf 6556822717099048) (lf 32397157033) (lf 32397157033)) (node (lf 30253879953) (lf 5851894024521736) (lf 30253879953) (lf 30253879953)) (node (lf 31780467) (lf 6485628801799204) (lf 31780467) (lf 31780467))) (node (node (lf 8139287) (lf 17482447125582) (lf 8139287) (lf 8139287)) (node (lf 16257413657) (lf 17479207786550) (lf 16257413657) (lf 16257413657)) (node (lf 108235) (lf 31175266316) (lf 108235) (lf 108235)) (node (lf 205711) (lf 12117460672554) (lf 205711) (lf 205711))) (node (node (lf 22051) (lf 17480554708032) (lf 22051) (lf 22051)) (node (lf 34275686047) (lf 14183087250504) (lf 34275686047) (lf 34275686047)) (node (lf 64342725) (lf 17624971929612) (lf 64342725) (lf 64342725)) (node (lf 214345) (lf 17624981366832) (lf 214345) (lf 214345)))) (node (node (node (lf 3936775) (lf 25007300666) (lf 3936775) (lf 3936775)) (node (lf 28595725) (lf 17475181277208) (lf 28595725) (lf 28595725)) (node (lf 10891859525) (lf 28366108720) (lf 10891859525) (lf 10891859525)) (node (lf 66969295) (lf 25548061746) (lf 66969295) (lf 66969295))) (node (node (lf 21378702987) (lf 17479207775267) (lf 21378702987) (lf 21378702987)) (node (lf 8527424342803602) (lf 7261197358891048) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45639) (lf 11700580406280) (lf 45639) (lf 45639)) (node (lf 13237654558650424) (lf 7331015810904100) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 7656974857) (lf 15413601681432) (lf 7656974857) (lf 7656974857)) (node (lf 8471737907) (lf 8950049647657018) (lf 8471737907) (lf 8471737907)) (node (lf 115297) (lf 6485350702664716) (lf 115297) (lf 115297)) (node (lf 211225) (lf 15965762910250) (lf 211225) (lf 211225))) (node (node (lf 5299825683971458054) (lf 16522776993888) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 21998972465200) (lf 34124394572) (lf 21998972465200) (lf 21998972465200)) (node (lf 16270021161) (lf 16236883769358) (lf 16270021161) (lf 16270021161)) (node (lf 218453) (lf 8177092699136056) (lf 218453) (lf 218453)))) (node (node (node (lf 9808654857) (lf 51191928) (lf 9808654857) (lf 9808654857)) (node (lf 46485135) (lf 8456777481874462) (lf 46485135) (lf 46485135)) (node (lf 6020685853485732934) (lf 67157564) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34557255405) (lf 62446652) (lf 34557255405) (lf 34557255405))) (node (node (lf 7258857692533894) (lf 14182435036224) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32797444244) (lf 7895478133890088) (lf 32797444244) (lf 32797444244)) (node (lf 126687) (lf 17616917786632) (lf 126687) (lf 126687)) (node (lf 51034773564) (lf 8177090014781476) (lf 51034773564) (lf 51034773564))) (node (node (lf 15482395) (lf 12804409029672) (lf 15482395) (lf 15482395)) (node (lf 17205014647962) (lf 8952248670928954) (lf 17205014647962) (lf 17205014647962)) (node (lf 6381115388755739682) (lf 6908250365648908) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 202023) (lf 17623906048042) (lf 202023) (lf 202023))) (node (node (lf 14105727527) (lf 7048439709847576) (lf 14105727527) (lf 14105727527)) (node (lf 20222533) (lf 58529804) (lf 20222533) (lf 20222533)) (node (lf 16524007557320) (lf 16237689075732) (lf 16524007557320) (lf 16524007557320)) (node (lf 218465) (lf 16383181627452) (lf 218465) (lf 218465))))) (node (node (node (node (lf 71303) (lf 213369) (lf 8389851421921360) (lf 71303)) (node (lf 24876765861) (lf 8457051554477080) (lf 24876765861) (lf 24876765861)) (node (lf 9816541705) (lf 58555454) (lf 9816541705) (lf 9816541705)) (node (lf 29678157) (lf 43546662) (lf 29678157) (lf 29678157))) (node (node (lf 27022140041) (lf 13770109259806) (lf 27022140041) (lf 27022140041)) (node (lf 17064489) (lf 8458014432464926) (lf 17064489) (lf 17064489)) (node (lf 13040392777) (lf 8313150821636104) (lf 13040392777) (lf 13040392777)) (node (lf 8495820645179568) (lf 67229804) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 76309) (lf 30107549772) (lf 76309) (lf 76309)) (node (lf 8668024526163094) (lf 13218598649910) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 30121758872) (lf 8313288797461516) (lf 30121758872) (lf 30121758872)) (node (lf 34560918209) (lf 8316178505166886) (lf 34560918209) (lf 34560918209))) (node (node (lf 10069198377858070) (lf 25002285114) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 34276212411) (lf 15418964099136) (lf 34276212411) (lf 34276212411)) (node (lf 27576901) (lf 16374054811660) (lf 27576901) (lf 27576901)) (node (lf 213313) (lf 17618538891312) (lf 213313) (lf 213313)))) (node (node (node (lf 18106885) (lf 213375) (lf 18106885) (lf 18106885)) (node (lf 49108619) (lf 14176633788440) (lf 49108619) (lf 49108619)) (node (lf 8177645701663940) (lf 16385209064484) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12886153900117070) (lf 23936918576) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 53288587) (lf 13218609922102) (lf 53288587) (lf 53288587)) (node (lf 91699) (lf 7260510164118568) (lf 91699) (lf 91699)) (node (lf 16520780026000) (lf 11288263542792) (lf 16520780026000) (lf 16520780026000)) (node (lf 33353271) (lf 8315216164049956) (lf 33353271) (lf 33353271))) (node (node (lf 14433815) (lf 17484854656096) (lf 14433815) (lf 14433815)) (node (lf 50688695) (lf 8459666921144374) (lf 50688695) (lf 50688695)) (node (lf 104091) (lf 5992632050796556) (lf 104091) (lf 104091)) (node (lf 198921) (lf 8174891796815914) (lf 198921) (lf 198921))) (node (node (lf 87715) (lf 16519555768392) (lf 87715) (lf 87715)) (node (lf 66944671) (lf 8952250549977160) (lf 66944671) (lf 66944671)) (node (lf 29151847) (lf 31712663566) (lf 29151847) (lf 29151847)) (node (lf 215373) (lf 17624981891122) (lf 215373) (lf 215373)))) (node (node (node (lf 18632199) (lf 26222862400) (lf 18632199) (lf 18632199)) (node (lf 16015885) (lf 7048440515153950) (lf 16015885) (lf 16015885)) (node (lf 10891856397) (lf 34418286640) (lf 10891856397) (lf 10891856397)) (node (lf 15195757137) (lf 25549634616) (lf 15195757137) (lf 15195757137))) (node (node (lf 38084231) (lf 13770116599866) (lf 38084231) (lf 38084231)) (node (lf 47008405) (lf 8950047231737896) (lf 47008405) (lf 47008405)) (node (lf 60999) (lf 17615038731272) (lf 60999) (lf 60999)) (node (lf 63083) (lf 13078728570916) (lf 63083) (lf 63083))) (node (node (lf 9857679021583368) (lf 11566116261918) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8202774043) (lf 8458018190561338) (lf 8202774043) (lf 8202774043)) (node (lf 47270116432) (lf 6274519346467852) (lf 47270116432) (lf 47270116432)) (node (lf 220441) (lf 34404333610) (lf 220441) (lf 220441))) (node (node (lf 24606232199) (lf 17486997159024) (lf 24606232199) (lf 24606232199)) (node (lf 34544644785) (lf 17482429034574) (lf 34544644785) (lf 34544644785)) (node (lf 6489413298765219880) (lf 22050523156) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 214359) (lf 17623909718072) (lf 214359) (lf 214359)))) (node (node (node (lf 4758337233296296964) (lf 13425302336536) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 62743183) (lf 7049677465744414) (lf 62743183) (lf 62743183)) (node (lf 32132931275) (lf 16246167885892) (lf 32132931275) (lf 32132931275)) (node (lf 32409244337) (lf 31188373566) (lf 32409244337) (lf 32409244337))) (node (node (lf 23794621065) (lf 16518897262656) (lf 23794621065) (lf 23794621065)) (node (lf 8470687271) (lf 8952246255009832) (lf 8470687271) (lf 8470687271)) (node (lf 126615) (lf 16236078462984) (lf 126615) (lf 126615)) (node (lf 13449173917023294) (lf 17623367602212) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 95899) (lf 14178798574632) (lf 95899) (lf 95899)) (node (lf 31291) (lf 13769685110848) (lf 31291) (lf 31291)) (node (lf 117443) (lf 8597100238495756) (lf 117443) (lf 117443)) (node (lf 208171) (lf 12668021796912) (lf 208171) (lf 208171))) (node (node (lf 7663276581) (lf 8455814603886616) (lf 7663276581) (lf 7663276581)) (node (lf 30654171842) (lf 28356671500) (lf 30654171842) (lf 30654171842)) (node (lf 16524007018664) (lf 22323153956) (lf 16524007018664) (lf 16524007018664)) (node (lf 200035) (lf 16798721298492) (lf 200035) (lf 200035))))) (node (node (node (node (lf 83595) (lf 219513) (lf 17623916009552) (lf 83595)) (node (lf 31321313957) (lf 13214560583704) (lf 31321313957) (lf 31321313957)) (node (lf 10890807817) (lf 61974124) (lf 10890807817) (lf 10890807817)) (node (lf 32274502884) (lf 23666909226) (lf 32274502884) (lf 32274502884))) (node (node (lf 7048438653193348) (lf 16518888349726) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 20905770115624) (lf 21237897246) (lf 20905770115624) (lf 20905770115624)) (node (lf 11829656495364168) (lf 22852686856) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 64875251) (lf 6203878945082404) (lf 64875251) (lf 64875251))) (node (node (lf 40184467) (lf 42790988) (lf 40184467) (lf 40184467)) (node (lf 8739122729) (lf 7895067696074806) (lf 8739122729) (lf 8739122729)) (node (lf 23793338192922) (lf 22048425996) (lf 23793338192922) (lf 23793338192922)) (node (lf 34560655552) (lf 34403285030) (lf 34560655552) (lf 34560655552))) (node (node (lf 25677346447) (lf 25002307642) (lf 25677346447) (lf 25677346447)) (node (lf 50691743) (lf 17480549986368) (lf 50691743) (lf 50691743)) (node (lf 26511909) (lf 8316999649232908) (lf 26511909) (lf 26511909)) (node (lf 222127) (lf 17620149510192) (lf 222127) (lf 222127)))) (node (node (node (lf 51712645) (lf 221567) (lf 51712645) (lf 51712645)) (node (lf 16015915) (lf 17475181254680) (lf 16015915) (lf 16015915)) (node (lf 8177645701663880) (lf 16246160021542) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32409243343) (lf 26352846896) (lf 32409243343) (lf 32409243343))) (node (node (lf 18427023725572) (lf 24447577123) (lf 18427023725572) (lf 18427023725572)) (node (lf 10774259677545490) (lf 6768203829113896) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 124627) (lf 17614233421832) (lf 124627) (lf 124627)) (node (lf 64868023) (lf 6697147352768548) (lf 64868023) (lf 64868023))) (node (node (lf 48050839) (lf 10878116183064) (lf 48050839) (lf 48050839)) (node (lf 25952611993) (lf 8953347645694006) (lf 25952611993) (lf 25952611993)) (node (lf 49759) (lf 6696319497816076) (lf 49759) (lf 49759)) (node (lf 208137) (lf 17615852953642) (lf 208137) (lf 208137))) (node (node (lf 44386949) (lf 30102569036) (lf 44386949) (lf 44386949)) (node (lf 8740698673) (lf 15420836846668) (lf 8740698673) (lf 8740698673)) (node (lf 27037223) (lf 8314800894396430) (lf 27037223) (lf 27037223)) (node (lf 213327) (lf 15967641958456) (lf 213327) (lf 213327)))) (node (node (node (lf 52236935) (lf 27700043854) (lf 52236935) (lf 52236935)) (node (lf 28604965) (lf 11566109970462) (lf 28604965) (lf 28604965)) (node (lf 11686719445829644) (lf 16246164740152) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 15195742769) (lf 31723673656) (lf 15195742769) (lf 15195742769))) (node (node (lf 54338191) (lf 15419384053818) (lf 54338191) (lf 54338191)) (node (lf 64320165) (lf 8458015774642216) (lf 64320165) (lf 64320165)) (node (lf 114393) (lf 7330462296989704) (lf 114393) (lf 114393)) (node (lf 66975467) (lf 16239836559396) (lf 66975467) (lf 66975467))) (node (node (lf 14863981684872) (lf 13765139533854) (lf 14863981684872) (lf 14863981684872)) (node (lf 25684698795) (lf 15418152491066) (lf 25684698795) (lf 25684698795)) (node (lf 15491736383696) (lf 8174475453420556) (lf 15491736383696) (lf 15491736383696)) (node (lf 218399) (lf 17618537318442) (lf 218399) (lf 218399))) (node (node (lf 8104935117636742) (lf 7047752515075096) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 34410429616) (lf 58527752) (lf 34410429616) (lf 34410429616)) (node (lf 6489413298764681256) (lf 31714236436) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 212315) (lf 14319978842172) (lf 212315) (lf 212315)))) (node (node (node (lf 22720877191) (lf 26212341784) (lf 22720877191) (lf 22720877191)) (node (lf 50157199) (lf 12803060560926) (lf 50157199) (lf 50157199)) (node (lf 8389164252632262) (lf 16798746208360) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34557254377) (lf 27968708676) (lf 34557254377) (lf 34557254377))) (node (node (lf 14313150027912) (lf 26886314056) (lf 14313150027912) (lf 14313150027912)) (node (lf 5588619561984085014) (lf 6768205708162102) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45641) (lf 8598474091169800) (lf 45641) (lf 45641)) (node (lf 34560931567) (lf 17624172911652) (lf 34560931567) (lf 34560931567))) (node (node (lf 49100435) (lf 17477333482536) (lf 49100435) (lf 49100435)) (node (lf 8740697631) (lf 13769696645184) (lf 8740697631) (lf 8740697631)) (node (lf 118467) (lf 6908800121466892) (lf 118467) (lf 118467)) (node (lf 205107) (lf 13080339183664) (lf 205107) (lf 205107))) (node (node (lf 14107824677) (lf 6767926803721240) (lf 14107824677) (lf 14107824677)) (node (lf 30653383812) (lf 16246153730062) (lf 30653383812) (lf 30653383812)) (node (lf 29152811) (lf 43022372) (lf 29152811) (lf 29152811)) (node (lf 207209) (lf 34421659708) (lf 207209) (lf 207209)))))) (node (node (node (node (node (lf 5637) (lf 209263) (lf 8599306777960516) (lf 5637)) (node (lf 14107824649) (lf 8456776676568088) (lf 14107824649) (lf 14107824649)) (node (lf 54366919) (lf 55399466) (lf 54366919) (lf 54366919)) (node (lf 65920747) (lf 31718430756) (lf 65920747) (lf 65920747))) (node (node (lf 20573393541) (lf 26212364312) (lf 20573393541) (lf 20573393541)) (node (lf 13080367549582) (lf 7894514719031326) (lf 13080367549582) (lf 13080367549582)) (node (lf 107089) (lf 34422242926) (lf 107089) (lf 107089)) (node (lf 32408707761) (lf 31998401616) (lf 32408707761) (lf 32408707761))) (node (node (lf 13380115) (lf 16519569137736) (lf 13380115) (lf 13380115)) (node (lf 33200369319) (lf 12806281786422) (lf 33200369319) (lf 33200369319)) (node (lf 25473561) (lf 8390116636153864) (lf 25473561) (lf 25473561)) (node (lf 9024756340350174) (lf 7330466323521574) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 29568346252) (lf 14180677622838) (lf 29568346252) (lf 29568346252)) (node (lf 8471211551) (lf 25801300032) (lf 8471211551) (lf 8471211551)) (node (lf 124611) (lf 8597649994313740) (lf 124611) (lf 124611)) (node (lf 219447) (lf 16378886649904) (lf 219447) (lf 219447)))) (node (node (node (lf 3412485) (lf 212349) (lf 17623922301032) (lf 3412485)) (node (lf 31321313929) (lf 8950045084254232) (lf 31321313929) (lf 31321313929)) (node (lf 5912387942937561096) (lf 15346766466084) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 63036132) (lf 26351274026) (lf 63036132) (lf 63036132))) (node (node (lf 11279883) (lf 13426111840296) (lf 11279883) (lf 11279883)) (node (lf 63275697) (lf 8952244912832542) (lf 63275697) (lf 63275697)) (node (lf 30253883025) (lf 31711090696) (lf 30253883025) (lf 30253883025)) (node (lf 62069) (lf 8314941286140964) (lf 62069) (lf 62069))) (node (node (lf 40184453) (lf 16520366055502) (lf 40184453) (lf 40184453)) (node (lf 16255315481) (lf 15417615620150) (lf 16255315481) (lf 16255315481)) (node (lf 113307) (lf 36730892) (lf 113307) (lf 113307)) (node (lf 199939) (lf 17623904999462) (lf 199939) (lf 199939))) (node (node (lf 7824008685366414) (lf 15418970390592) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34275686071) (lf 17481623705672) (lf 34275686071) (lf 34275686071)) (node (lf 64346853) (lf 8390117173024780) (lf 64346853) (lf 64346853)) (node (lf 201031) (lf 8601228238968880) (lf 201031) (lf 201031)))) (node (node (node (lf 51718789) (lf 24470429750) (lf 51718789) (lf 51718789)) (node (lf 28595749) (lf 8952244107526168) (lf 28595749) (lf 28595749)) (node (lf 61710027) (lf 15352405205034) (lf 61710027) (lf 61710027)) (node (lf 66969323) (lf 32795322416) (lf 66969323) (lf 66969323))) (node (node (lf 10611334667) (lf 16517144830006) (lf 10611334667) (lf 10611334667)) (node (lf 63796915) (lf 8949634914874408) (lf 63796915) (lf 63796915)) (node (lf 45664481300) (lf 17614501858312) (lf 45664481300) (lf 45664481300)) (node (lf 13237654830231608) (lf 8597103459721252) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 48049799) (lf 13764334227480) (lf 48049799) (lf 48049799)) (node (lf 25952604825) (lf 7894518477127738) (lf 25952604825) (lf 25952604825)) (node (lf 114383) (lf 8596275604768780) (lf 114383) (lf 114383)) (node (lf 199957) (lf 13079533877290) (lf 199957) (lf 199957))) (node (node (lf 10347921624810502) (lf 16520361074766) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 21998972991544) (lf 17484844941388) (lf 21998972991544) (lf 21998972991544)) (node (lf 119401) (lf 12663458394126) (lf 119401) (lf 119401)) (node (lf 212309) (lf 8316593237949496) (lf 212309) (lf 212309)))) (node (node (node (lf 52252295) (lf 32263446640) (lf 52252295) (lf 52252295)) (node (lf 46487183) (lf 12528171117598) (lf 46487183) (lf 46487183)) (node (lf 10892381711) (lf 31730751548) (lf 10892381711) (lf 10892381711)) (node (lf 12955629021876304) (lf 54566972) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 27824823943) (lf 13770118172736) (lf 27824823943) (lf 27824823943)) (node (lf 32797451412) (lf 16515252394024) (lf 32797451412) (lf 32797451412)) (node (lf 126675) (lf 12662653087752) (lf 126675) (lf 126675)) (node (lf 30726717) (lf 7331840444631076) (lf 30726717) (lf 30726717))) (node (node (lf 79387) (lf 21244211230) (lf 79387) (lf 79387)) (node (lf 17205419664554) (lf 14181208202298) (lf 17205419664554) (lf 17205419664554)) (node (lf 54885) (lf 6274931663331340) (lf 54885) (lf 54885)) (node (lf 208165) (lf 17623369175082) (lf 208165) (lf 208165))) (node (node (lf 14103629349) (lf 6415121007530008) (lf 14103629349) (lf 14103629349)) (node (lf 102083) (lf 16246152157192) (lf 102083) (lf 102083)) (node (lf 32407669417) (lf 8315626333429780) (lf 32407669417) (lf 32407669417)) (node (lf 213345) (lf 34411153468) (lf 213345) (lf 213345))))) (node (node (node (node (lf 75397) (lf 218023) (lf 17623912863812) (lf 75397)) (node (lf 24876765863) (lf 7049676660438040) (lf 24876765863) (lf 24876765863)) (node (lf 102985) (lf 58552376) (lf 102985) (lf 102985)) (node (lf 61707947) (lf 22860551206) (lf 61707947) (lf 61707947))) (node (node (lf 27017941637) (lf 13425303909406) (lf 27017941637) (lf 27017941637)) (node (lf 16380783053966) (lf 13765121708062) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040393801) (lf 6202088480577544) (lf 13040393801) (lf 13040393801)) (node (lf 34557239985) (lf 67227752) (lf 34557239985) (lf 34557239985))) (node (node (lf 47001235) (lf 26894725192) (lf 47001235) (lf 47001235)) (node (lf 6697699689188502) (lf 7261199237939254) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 59093705) (lf 5780013988191244) (lf 59093705) (lf 59093705)) (node (lf 8989227831901374) (lf 12666679619622) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 57747596) (lf 17479212530742) (lf 57747596) (lf 57747596)) (node (lf 25954186935) (lf 14182013508672) (lf 25954186935) (lf 25954186935)) (node (lf 117349) (lf 14312462645260) (lf 117349) (lf 117349)) (node (lf 212283) (lf 7331842055243824) (lf 212283) (lf 212283)))) (node (node (node (lf 18094597) (lf 221565) (lf 18094597) (lf 18094597)) (node (lf 8175442375035016) (lf 8458013627158552) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 31329723081) (lf 28362962980) (lf 31329723081) (lf 31329723081)) (node (lf 12886153900119142) (lf 31988440106) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 53287563) (lf 16518890971176) (lf 53287563) (lf 53287563)) (node (lf 32392958609) (lf 6767928951204904) (lf 32392958609) (lf 32392958609)) (node (lf 32401363601) (lf 5992631513925640) (lf 32401363601) (lf 32401363601)) (node (lf 33354359) (lf 11704338502692) (lf 33354359) (lf 33354359))) (node (node (lf 14430743) (lf 16522781974624) (lf 14430743) (lf 14430743)) (node (lf 16255308313) (lf 7895480012938294) (lf 16255308313) (lf 16255308313)) (node (lf 128723) (lf 31712139276) (lf 128723) (lf 128723)) (node (lf 206083) (lf 6697148158074922) (lf 206083) (lf 206083))) (node (node (lf 26147) (lf 26881333320) (lf 26147) (lf 26147)) (node (lf 50163359) (lf 8951013599386696) (lf 50163359) (lf 50163359)) (node (lf 64342693) (lf 22048950286) (lf 64342693) (lf 64342693)) (node (lf 216393) (lf 8316180115779634) (lf 216393) (lf 216393)))) (node (node (node (lf 10228231) (lf 25002280506) (lf 10228231) (lf 10228231)) (node (lf 16015909) (lf 6415121812836382) (lf 16015909) (lf 16015909)) (node (lf 14651005515) (lf 29976721456) (lf 14651005515) (lf 14651005515)) (node (lf 8953355324476622) (lf 31722100786) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 38084235) (lf 17480967322678) (lf 38084235) (lf 38084235)) (node (lf 48588453) (lf 7894516061208616) (lf 48588453) (lf 48588453)) (node (lf 61017) (lf 6907837511914504) (lf 61017) (lf 61017)) (node (lf 128635) (lf 8175440747327524) (lf 128635) (lf 128635))) (node (node (lf 9857674860046344) (lf 16513113317400) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8471737899) (lf 13768879804474) (lf 8471737899) (lf 8471737899)) (node (lf 24202299617360) (lf 11426239368204) (lf 24202299617360) (lf 24202299617360)) (node (lf 213273) (lf 16240641865770) (lf 213273) (lf 213273))) (node (node (lf 10351222038742022) (lf 30102581344) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25954185905) (lf 8459670142369870) (lf 25954185905) (lf 25954185905)) (node (lf 15194165801) (lf 34396993550) (lf 15194165801) (lf 15194165801)) (node (lf 221525) (lf 8317830188539960) (lf 221525) (lf 221525)))) (node (node (node (lf 9291426234108932) (lf 34134106238) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 62743207) (lf 12528182651934) (lf 62743207) (lf 62743207)) (node (lf 6020121941324106766) (lf 67223100) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409246417) (lf 64022588) (lf 32409246417) (lf 32409246417))) (node (node (lf 19499129481) (lf 15418975371328) (lf 19499129481) (lf 19499129481)) (node (lf 93751) (lf 8951009304419368) (lf 93751) (lf 93751)) (node (lf 114327) (lf 13487288907784) (lf 114327) (lf 114327)) (node (lf 51033200700) (lf 8317827504185380) (lf 51033200700) (lf 51033200700))) (node (node (lf 81563) (lf 13216725893160) (lf 81563) (lf 81563)) (node (lf 8809174868251802) (lf 16517670428730) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 118501) (lf 8174887770284044) (lf 118501) (lf 118501)) (node (lf 207143) (lf 17624979793962) (lf 207143) (lf 207143))) (node (node (lf 7661178377) (lf 11565293129752) (lf 7661178377) (lf 7661178377)) (node (lf 26516037) (lf 14522126453772) (lf 26516037) (lf 26516037)) (node (lf 16524007557288) (lf 16787446986772) (lf 16524007557288) (lf 16524007557288)) (node (lf 220075) (lf 34414305340) (lf 220075) (lf 220075))))) (node (node (node (node (lf 75399) (lf 214393) (lf 17623379136592) (lf 75399)) (node (lf 23800924809) (lf 12802255254552) (lf 23800924809) (lf 23800924809)) (node (lf 14114132551) (lf 55412804) (lf 14114132551) (lf 14114132551)) (node (lf 57965) (lf 31182082086) (lf 57965) (lf 57965))) (node (node (lf 27022144137) (lf 26213914654) (lf 27022144137) (lf 27022144137)) (node (lf 29647401) (lf 13765133242398) (lf 29647401) (lf 29647401)) (node (lf 15187876425) (lf 6202638236395528) (lf 15187876425) (lf 15187876425)) (node (lf 9023792654426288) (lf 32811575406) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 6564371) (lf 30115938380) (lf 6564371) (lf 6564371)) (node (lf 8668436978551958) (lf 8950049110786102) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 63051) (lf 6202638773266444) (lf 63051) (lf 63051)) (node (lf 34557248193) (lf 13491315439654) (lf 34557248193) (lf 34557248193))) (node (node (lf 10069198377858062) (lf 14181214493754) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 50691767) (lf 8952249476235328) (lf 50691767) (lf 50691767)) (node (lf 27576869) (lf 16786373244940) (lf 27576869) (lf 27576869)) (node (lf 215361) (lf 8177091625394224) (lf 215361) (lf 215361)))) (node (node (node (lf 37032581) (lf 215423) (lf 37032581) (lf 37032581)) (node (lf 61699755) (lf 15413589088280) (lf 61699755) (lf 61699755)) (node (lf 7614145052117128) (lf 34418280484) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 34288819947) (lf 24742228016) (lf 34288819947) (lf 34288819947))) (node (node (lf 53302923) (lf 13426115510326) (lf 53302923) (lf 53302923)) (node (lf 10770410849977362) (lf 7893828866436136) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 16522794081424) (lf 6907425195051016) (lf 16522794081424) (lf 16522794081424)) (node (lf 66973427) (lf 17615046071332) (lf 66973427) (lf 66973427))) (node (node (lf 40185491) (lf 17484863044704) (lf 40185491) (lf 40185491)) (node (lf 48590505) (lf 15417621921846) (lf 48590505) (lf 48590505)) (node (lf 128667) (lf 6203738284902412) (lf 128667) (lf 128667)) (node (lf 201993) (lf 8315629286219818) (lf 201993) (lf 201993))) (node (node (lf 91811) (lf 26881355848) (lf 91811) (lf 91811)) (node (lf 8950050334534814) (lf 16519549476936) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 27577927) (lf 67181582) (lf 27577927) (lf 27577927)) (node (lf 216397) (lf 13081412925496) (lf 216397) (lf 216397)))) (node (node (node (lf 37556871) (lf 26886348872) (lf 37556871) (lf 37556871)) (node (lf 28604977) (lf 7259546749259806) (lf 28604977) (lf 28604977)) (node (lf 14651005453) (lf 28366633010) (lf 14651005453) (lf 14651005453)) (node (lf 15195757105) (lf 26354944056) (lf 15195757105) (lf 15195757105))) (node (node (lf 27821153927) (lf 26221254714) (lf 27821153927) (lf 27821153927)) (node (lf 64317093) (lf 13766463885352) (lf 64317093) (lf 64317093)) (node (lf 60951) (lf 6486037360566280) (lf 60951) (lf 60951)) (node (lf 63035) (lf 13491047004196) (lf 63035) (lf 63035))) (node (node (lf 24870465161) (lf 12528188943390) (lf 24870465161) (lf 24870465161)) (node (lf 8471209515) (lf 13768891338810) (lf 8471209515) (lf 8471209515)) (node (lf 34553051857) (lf 6485625580573708) (lf 34553051857) (lf 34553051857)) (node (lf 210207) (lf 8316591358901290) (lf 210207) (lf 210207))) (node (node (lf 48057991) (lf 34129116280) (lf 48057991) (lf 48057991)) (node (lf 25953923248) (lf 16522770702432) (lf 25953923248) (lf 25953923248)) (node (lf 6489131342348980264) (lf 22855832596) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 217431) (lf 13494536666172) (lf 217431) (lf 217431)))) (node (node (node (lf 9293627408781830) (lf 13426107645976) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 50157223) (lf 12803049026590) (lf 50157223) (lf 50157223)) (node (lf 28105873039) (lf 16248990390376) (lf 28105873039) (lf 28105873039)) (node (lf 34557255377) (lf 31725246526) (lf 34557255377) (lf 34557255377))) (node (node (lf 28089588361) (lf 25812594752) (lf 28089588361) (lf 28089588361)) (node (lf 8470160935) (lf 16515254509608) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 16373517940744) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13449173914926142) (lf 8390120394250276) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 41760403) (lf 15415749165096) (lf 41760403) (lf 41760403)) (node (lf 33341) (lf 7261750335934528) (lf 33341) (lf 33341)) (node (lf 117411) (lf 17615845089292) (lf 117411) (lf 117411)) (node (lf 198961) (lf 7331017421516848) (lf 198961) (lf 198961))) (node (node (lf 6587435529) (lf 11565304664088) (lf 6587435529) (lf 6587435529)) (node (lf 26895287428) (lf 16246153205772) (lf 26895287428) (lf 26895287428)) (node (lf 120427) (lf 22860026916) (lf 120427) (lf 120427)) (node (lf 207203) (lf 34420609084) (lf 207203) (lf 207203))))) (node (node (node (node (lf 99979) (lf 221561) (lf 17624184446032) (lf 99979)) (node (lf 31317117577) (lf 7261195211407384) (lf 31317117577) (lf 31317117577)) (node (lf 14112033289) (lf 61980268) (lf 14112033289) (lf 14112033289)) (node (lf 32274502884) (lf 23935345706) (lf 32274502884) (lf 32274502884))) (node (node (lf 7048439726935172) (lf 26213937182) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 50684585) (lf 17475986561054) (lf 50684585) (lf 50684585)) (node (lf 30253883081) (lf 23657996296) (lf 30253883081) (lf 30253883081)) (node (lf 65923827) (lf 6485353923890212) (lf 65923827) (lf 65923827))) (node (node (lf 40184467) (lf 31496259) (lf 40184467) (lf 40184467)) (node (lf 8739122713) (lf 8458017653690422) (lf 8739122713) (lf 8739122713)) (node (lf 114397) (lf 22316862476) (lf 114397) (lf 114397)) (node (lf 17695059853504) (lf 8177090283216934) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 15277104901262) (lf 17479749401658) (lf 15277104901262) (lf 15277104901262)) (node (lf 66945727) (lf 14183076239432) (lf 66945727) (lf 66945727)) (node (lf 62247653) (lf 8317824282959884) (lf 62247653) (lf 62247653)) (node (lf 198981) (lf 8319478382252080) (lf 198981) (lf 198981)))) (node (node (node (lf 39131781) (lf 21917409304) (lf 39131781) (lf 39131781)) (node (lf 12867085) (lf 8458425944022040) (lf 12867085) (lf 12867085)) (node (lf 8177645701662856) (lf 16385209588774) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 63299303) (lf 27963465776) (lf 63299303) (lf 63299303))) (node (node (lf 38083211) (lf 24447583798) (lf 38083211) (lf 38083211)) (node (lf 49114803) (lf 7049678807921704) (lf 49114803) (lf 49114803)) (node (lf 108179) (lf 6203875186985992) (lf 108179) (lf 108179)) (node (lf 17487962426550) (lf 7330466055086116) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 41758355) (lf 11565310955544) (lf 41758355) (lf 41758355)) (node (lf 24878338713) (lf 17479207809078) (lf 24878338713) (lf 24878338713)) (node (lf 48719) (lf 7329638200133644) (lf 48719) (lf 48719)) (node (lf 203021) (lf 12667216490538) (lf 203021) (lf 203021))) (node (node (lf 60117669) (lf 32250060876) (lf 60117669) (lf 60117669)) (node (lf 8740696625) (lf 16520352668748) (lf 8740696625) (lf 8740696625)) (node (lf 62771943) (lf 17614234994702) (lf 62771943) (lf 62771943)) (node (lf 215375) (lf 16242520913976) (lf 215375) (lf 215375)))) (node (node (node (lf 39657095) (lf 30102568995) (lf 39657095) (lf 39657095)) (node (lf 28592653) (lf 8948396622106654) (lf 28592653) (lf 28592653)) (node (lf 11688643994620940) (lf 16385214307384) (lf 11688643994620940) (lf 11688643994620940)) (node (lf 15195230801) (lf 32797419576) (lf 15195230801) (lf 15195230801))) (node (node (lf 41754251) (lf 16518895689786) (lf 41754251) (lf 41754251)) (node (lf 64320149) (lf 13766475419688) (lf 64320149) (lf 64320149)) (node (lf 111303) (lf 8174887233413128) (lf 111303) (lf 111303)) (node (lf 66975419) (lf 16377276037156) (lf 66975419) (lf 66975419))) (node (node (lf 14868143221908) (lf 21244188702) (lf 14868143221908) (lf 14868143221908)) (node (lf 25684694683) (lf 16517668313146) (lf 25684694683) (lf 25684694683)) (node (lf 17622443342040) (lf 8315212942824460) (lf 17622443342040) (lf 17622443342040)) (node (lf 220447) (lf 8177090820087850) (lf 220447) (lf 220447))) (node (node (lf 86569) (lf 10878098357272) (lf 86569) (lf 86569)) (node (lf 34410426544) (lf 15346490689544) (lf 34410426544) (lf 34410426544)) (node (lf 32407670473) (lf 67184660) (lf 32407670473) (lf 32407670473)) (node (lf 215387) (lf 15969252575292) (lf 215387) (lf 215387)))) (node (node (node (lf 27015844487) (lf 14182424550424) (lf 27015844487) (lf 27015844487)) (node (lf 62750379) (lf 8949633572697118) (lf 62750379) (lf 62750379)) (node (lf 7825252091006094) (lf 34420670056) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408720081) (lf 31726819396) (lf 32408720081) (lf 32408720081))) (node (node (lf 7330463521249416) (lf 26894702664) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5588619561848556566) (lf 7049680686969910) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 62041) (lf 17618528405512) (lf 62041) (lf 62041)) (node (lf 34560931519) (lf 17624978221092) (lf 34560931519) (lf 34560931519))) (node (node (lf 49100427) (lf 12806288077878) (lf 49100427) (lf 49100427)) (node (lf 17062723131) (lf 8950600208781376) (lf 17062723131) (lf 17062723131)) (node (lf 118435) (lf 7331012589678604) (lf 118435) (lf 118435)) (node (lf 207155) (lf 13492657616944) (lf 207155) (lf 207155))) (node (node (lf 14103628297) (lf 7049401782529048) (lf 14103628297) (lf 14103628297)) (node (lf 101959) (lf 28358768660) (lf 101959) (lf 101959)) (node (lf 62773995) (lf 25544391716) (lf 62773995) (lf 62773995)) (node (lf 209257) (lf 34422185020) (lf 209257) (lf 209257)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 211313) (lf 17620154753092) (lf 4650039322884967428)) (node (lf 23800925861) (lf 12527377345560) (lf 23800925861) (lf 23800925861)) (node (lf 52792967) (lf 58545194) (lf 52792967) (lf 52792967)) (node (lf 62772939) (lf 31986867236) (lf 62772939) (lf 62772939))) (node (node (lf 22720877189) (lf 17480959458328) (lf 22720877189) (lf 22720877189)) (node (lf 16380783056038) (lf 8457464676646942) (lf 16380783056038) (lf 16380783056038)) (node (lf 10892384841) (lf 34423815796) (lf 10892384841) (lf 10892384841)) (node (lf 34557252305) (lf 67215440) (lf 34557252305) (lf 34557252305))) (node (node (lf 39660179) (lf 26875039779) (lf 39660179) (lf 39660179)) (node (lf 25683650215) (lf 8949636793922614) (lf 25683650215) (lf 25683650215)) (node (lf 31765065) (lf 8601222870259720) (lf 31765065) (lf 31765065)) (node (lf 9024756340341950) (lf 8174891259944998) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 57750676) (lf 15417628213302) (lf 57750676) (lf 57750676)) (node (lf 17062196791) (lf 17480549963840) (lf 17062196791) (lf 17062196791)) (node (lf 124579) (lf 17616918835212) (lf 124579) (lf 124579)) (node (lf 198969) (lf 16791205083184) (lf 198969) (lf 198969)))) (node (node (node (lf 5509637) (lf 213919) (lf 17624996046952) (lf 5509637)) (node (lf 8175442375036068) (lf 13764316401688) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 5912387943877872648) (lf 15347303339044) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 122479) (lf 27961892906) (lf 122479) (lf 122479))) (node (node (lf 37558923) (lf 13770111881256) (lf 37558923) (lf 37558923)) (node (lf 63267473) (lf 16513912332318) (lf 63267473) (lf 63267473)) (node (lf 32401366673) (lf 32784836616) (lf 32401366673) (lf 32401366673)) (node (lf 64349412) (lf 17614509198372) (lf 64349412) (lf 64349412))) (node (node (lf 76421) (lf 16520374444110) (lf 76421) (lf 76421)) (node (lf 8739115545) (lf 16517131442230) (lf 8739115545) (lf 8739115545)) (node (lf 128735) (lf 25538100236) (lf 128735) (lf 128735)) (node (lf 203659) (lf 6274935689863210) (lf 203659) (lf 203659))) (node (node (lf 18979) (lf 16518482026560) (lf 18979) (lf 18979)) (node (lf 50165407) (lf 7895482428857416) (lf 50165407) (lf 50165407)) (node (lf 62245573) (lf 8601223407130636) (lf 62245573) (lf 62245573)) (node (lf 211273) (lf 17623907620912) (lf 211273) (lf 211273)))) (node (node (node (lf 51726981) (lf 26220240950) (lf 51726981) (lf 51726981)) (node (lf 16012813) (lf 16513107025944) (lf 16012813) (lf 16012813)) (node (lf 54367883) (lf 16385210637354) (lf 54367883) (lf 54367883)) (node (lf 62772943) (lf 67199024) (lf 62772943) (lf 62772943))) (node (node (lf 10611334663) (lf 16518894641206) (lf 10611334663) (lf 10611334663)) (node (lf 25146779283) (lf 7050091124785192) (lf 25146779283) (lf 25146779283)) (node (lf 23380214450196) (lf 6204150064894984) (lf 23380214450196) (lf 23380214450196)) (node (lf 6777679273082794040) (lf 17615851380772) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 6414433838244998) (lf 20438882328) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 13219017609368) (lf 8457468434743354) (lf 13219017609368) (lf 13219017609368)) (node (lf 130783) (lf 17614234470412) (lf 130783) (lf 130783)) (node (lf 205077) (lf 13491852310570) (lf 205077) (lf 205077))) (node (node (lf 10351222039006754) (lf 27686662222) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 21998972991536) (lf 32243769420) (lf 21998972991536) (lf 21998972991536)) (node (lf 16267921993) (lf 8316175283941390) (lf 16267921993) (lf 16267921993)) (node (lf 214357) (lf 8317005554812984) (lf 214357) (lf 214357)))) (node (node (node (lf 6977933276680327) (lf 42803320) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 62743211) (lf 7260508821941278) (lf 62743211) (lf 62743211)) (node (lf 14919441935) (lf 32804497468) (lf 14919441935) (lf 14919441935)) (node (lf 12955628752379952) (lf 60870716) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 54337159) (lf 25812572224) (lf 54337159) (lf 54337159)) (node (lf 16792295131284) (lf 22580074536) (lf 16792295131284) (lf 16792295131284)) (node (lf 108183) (lf 8175436989231112) (lf 108183) (lf 108183)) (node (lf 51034777708) (lf 8176265381054500) (lf 51034777708) (lf 51034777708))) (node (node (lf 8140307) (lf 17475991305246) (lf 8140307) (lf 8140307)) (node (lf 17205419664538) (lf 8459667458015290) (lf 17205419664538) (lf 17205419664538)) (node (lf 54887) (lf 6486037897437196) (lf 54887) (lf 54887)) (node (lf 197927) (lf 8390121199556650) (lf 197927) (lf 197927))) (node (node (lf 7663276583) (lf 6555858496933912) (lf 7663276583) (lf 7663276583)) (node (lf 104131) (lf 16385201724424) (lf 104131) (lf 104131)) (node (lf 31332864681) (lf 17615847186452) (lf 31332864681) (lf 31332864681)) (node (lf 215393) (lf 15970863194172) (lf 215393) (lf 215393))))) (node (node (node (node (lf 83589) (lf 203659) (lf 17624986609732) (lf 83589)) (node (lf 23800925833) (lf 12802243720216) (lf 23800925833) (lf 23800925833)) (node (lf 10890808901) (lf 108092) (lf 10890808901) (lf 10890808901)) (node (lf 121453) (lf 23665860646) (lf 121453) (lf 121453))) (node (node (lf 22722978441) (lf 13216058474526) (lf 22722978441) (lf 22722978441)) (node (lf 16380781481102) (lf 7261745772531742) (lf 16380781481102) (lf 16380781481102)) (node (lf 15187877449) (lf 6483563459385352) (lf 15187877449) (lf 15187877449)) (node (lf 9023792654438608) (lf 32005741676) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 47003283) (lf 17481633430600) (lf 47003283) (lf 47003283)) (node (lf 8668436978558118) (lf 7894517940256822) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 59093657) (lf 6483701435210764) (lf 59093657) (lf 59093657)) (node (lf 34560926433) (lf 7331016079339558) (lf 34560926433) (lf 34560926433))) (node (node (lf 81439) (lf 13219141812282) (lf 81439) (lf 81439)) (node (lf 50691771) (lf 8951012525644864) (lf 50691771) (lf 50691771)) (node (lf 28627557) (lf 15961736378380) (lf 28627557) (lf 28627557)) (node (lf 209815) (lf 8176266991667248) (lf 209815) (lf 209815)))) (node (node (node (lf 9710085) (lf 210303) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 13764327936024) (lf 87595) (lf 87595)) (node (lf 29180138121) (lf 29973575716) (lf 29180138121) (lf 29180138121)) (node (lf 12885191691914318) (lf 32793749546) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 40705675) (lf 26216558632) (lf 40705675) (lf 40705675)) (node (lf 32397157009) (lf 7049403930012712) (lf 32397157009) (lf 32397157009)) (node (lf 32405562001) (lf 6203737748031496) (lf 32405562001) (lf 32405562001)) (node (lf 31780455) (lf 7330053738222628) (lf 31780455) (lf 31780455))) (node (node (lf 8138259) (lf 16522790363232) (lf 8138259) (lf 8138259)) (node (lf 10985779033828392) (lf 14180671331382) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 108187) (lf 67180556) (lf 108187) (lf 108187)) (node (lf 207763) (lf 6908254392180778) (lf 207763) (lf 207763))) (node (node (lf 84643) (lf 14183093541960) (lf 84643) (lf 84643)) (node (lf 66944695) (lf 8459669337063496) (lf 66944695) (lf 66944695)) (node (lf 60132005) (lf 23659569166) (lf 60132005) (lf 60132005)) (node (lf 218441) (lf 16791473518642) (lf 218441) (lf 218441)))) (node (node (node (lf 10231303) (lf 26221289530) (lf 10231303) (lf 10231303)) (node (lf 12864013) (lf 6555859302240286) (lf 12864013) (lf 12864013)) (node (lf 14649955909) (lf 16246162642992) (lf 14649955909) (lf 14649955909)) (node (lf 123505) (lf 67200050) (lf 123505) (lf 123505))) (node (node (lf 27821153931) (lf 13219146793018) (lf 27821153931) (lf 27821153931)) (node (lf 48588437) (lf 8457466018824232) (lf 48588437) (lf 48588437)) (node (lf 45591) (lf 7330049980126216) (lf 45591) (lf 45591)) (node (lf 65147) (lf 8316178236731428) (lf 65147) (lf 65147))) (node (node (lf 9857679021583380) (lf 20438904856) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8471737883) (lf 7261749530628154) (lf 8471737883) (lf 8471737883)) (node (lf 24202299617360) (lf 8314938064915468) (lf 24202299617360) (lf 24202299617360)) (node (lf 214297) (lf 16378081343530) (lf 214297) (lf 214297))) (node (node (lf 48059047) (lf 17484849675360) (lf 48059047) (lf 48059047)) (node (lf 34544647865) (lf 8952251355283534) (lf 34544647865) (lf 34544647865)) (node (lf 16267907625) (lf 17620140597262) (lf 16267907625) (lf 16267907625)) (node (lf 210263) (lf 8319479455993912) (lf 210263) (lf 210263)))) (node (node (node (lf 9293625257364484) (lf 34142494846) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 50160271) (lf 8949358694788126) (lf 50160271) (lf 50160271)) (node (lf 6020685853485732878) (lf 16246166313022) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409246385) (lf 131132) (lf 32409246385) (lf 32409246385))) (node (node (lf 23794622093) (lf 15419385626688) (lf 23794622093) (lf 23794622093)) (node (lf 8470687283) (lf 8459665042096168) (lf 8470687283) (lf 8470687283)) (node (lf 126663) (lf 14311925774344) (lf 126663) (lf 126663)) (node (lf 130687) (lf 17620146364452) (lf 130687) (lf 130687))) (node (node (lf 79507) (lf 13766481711144) (lf 79507) (lf 79507)) (node (lf 17070651) (lf 8953348182564922) (lf 17070651) (lf 17070651)) (node (lf 120549) (lf 8315625259687948) (lf 120549) (lf 120549)) (node (lf 208167) (lf 12255704933424) (lf 208167) (lf 208167))) (node (node (lf 14107824679) (lf 7259545943953432) (lf 14107824679) (lf 14107824679)) (node (lf 20220421) (lf 14523737072652) (lf 20220421) (lf 20220421)) (node (lf 16042568028328) (lf 34398566420) (lf 16042568028328) (lf 16042568028328)) (node (lf 221537) (lf 16248963387452) (lf 221537) (lf 221537))))) (node (node (node (node (lf 99975) (lf 215971) (lf 8390126299830352) (lf 99975)) (node (lf 31319216805) (lf 8949632767390744) (lf 31319216805) (lf 31319216805)) (node (lf 14112034313) (lf 58564688) (lf 14112034313) (lf 14112034313)) (node (lf 29678157) (lf 31718955046) (lf 29678157) (lf 29678157))) (node (node (lf 5921439234722948) (lf 14182426123294) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 29655601) (lf 8950595645378590) (lf 29655601) (lf 29655601)) (node (lf 15192072781) (lf 22047377416) (lf 15192072781) (lf 15192072781)) (node (lf 9023792653377712) (lf 67230830) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 6564357) (lf 32263430220) (lf 6564357) (lf 6564357)) (node (lf 8668436843023510) (lf 13768342933558) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 38427) (lf 10189288777740) (lf 38427) (lf 38427)) (node (lf 34560663776) (lf 15965226039334) (lf 34560663776) (lf 34560663776))) (node (node (lf 10069198377856014) (lf 15418165084218) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25954184863) (lf 16518475735104) (lf 25954184863) (lf 25954184863)) (node (lf 30726757) (lf 34396469260) (lf 30726757) (lf 30726757)) (node (lf 219457) (lf 8317829114798128) (lf 219457) (lf 219457)))) (node (node (node (lf 39129733) (lf 217471) (lf 39129733) (lf 39129733)) (node (lf 16105366963338) (lf 16513104910360) (lf 16105366963338) (lf 16105366963338)) (node (lf 8177095005538440) (lf 28363487270) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32409245391) (lf 46168112) (lf 32409245391) (lf 32409245391))) (node (node (lf 7118946179815563) (lf 13768365740086) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 10774259678340642) (lf 12529524829224) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 16522794078352) (lf 8174062599686152) (lf 16522794078352) (lf 16522794078352)) (node (lf 66973415) (lf 6486041118662692) (lf 66973415) (lf 66973415))) (node (node (lf 41759383) (lf 32263434352) (lf 41759383) (lf 41759383)) (node (lf 48590489) (lf 8952248134058038) (lf 48590489) (lf 48590489)) (node (lf 8811378329097370) (lf 6485213263710220) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 204041) (lf 8385998030921770) (lf 204041) (lf 204041))) (node (node (lf 84517) (lf 17481628449864) (lf 84517) (lf 84517)) (node (lf 98881) (lf 8953350061613128) (lf 98881) (lf 98881)) (node (lf 27577895) (lf 5992632319232014) (lf 27577895) (lf 27577895)) (node (lf 218445) (lf 13493731358776) (lf 218445) (lf 218445)))) (node (node (node (lf 39654023) (lf 26894737480) (lf 39654023) (lf 39654023)) (node (lf 28598797) (lf 7892865451577374) (lf 28598797) (lf 28598797)) (node (lf 14649952781) (lf 16246163167282) (lf 14649952781) (lf 14649952781)) (node (lf 15195755089) (lf 27965562936) (lf 15195755089) (lf 15195755089))) (node (node (lf 41755279) (lf 14182433463354) (lf 41755279) (lf 41755279)) (node (lf 64317077) (lf 7261747114709032) (lf 64317077) (lf 64317077)) (node (lf 12041176792206358) (lf 12112897269768) (lf 12041176792206358) (lf 12041176792206358)) (node (lf 33355323) (lf 14315683870756) (lf 33355323) (lf 33355323))) (node (node (lf 24870464137) (lf 12803066852382) (lf 24870464137) (lf 24870464137)) (node (lf 5660817894048293914) (lf 8950599403475002) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 34553049809) (lf 11701117277196) (lf 34553049809) (lf 34553049809)) (node (lf 213279) (lf 7331841249937450) (lf 213279) (lf 213279))) (node (node (lf 60649127) (lf 6555171302161432) (lf 60649127) (lf 60649127)) (node (lf 17618139967664) (lf 8953353282838624) (lf 17618139967664) (lf 17618139967664)) (node (lf 6489412817325690920) (lf 23661142036) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 218455) (lf 16243326221372) (lf 218455) (lf 218455)))) (node (node (node (lf 9293627408781828) (lf 13770107686936) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 44912271) (lf 7894102402167838) (lf 44912271) (lf 44912271)) (node (lf 32132931215) (lf 16248993536104) (lf 32132931215) (lf 32132931215)) (node (lf 34557255345) (lf 32798992446) (lf 34557255345) (lf 34557255345))) (node (node (lf 28097979021) (lf 26222850112) (lf 28097979021) (lf 28097979021)) (node (lf 5588619561984091158) (lf 8953345766645800) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111193) (lf 34395420680) (lf 111193) (lf 111193)) (node (lf 13449173378055230) (lf 8601226628356132) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 41760395) (lf 16515260801064) (lf 41760395) (lf 41760395)) (node (lf 97855) (lf 7895069038252096) (lf 97855) (lf 97855)) (node (lf 120551) (lf 12250873095180) (lf 120551) (lf 120551)) (node (lf 197939) (lf 8175442357940272) (lf 197939) (lf 197939))) (node (node (lf 14105727525) (lf 8948395816800280) (lf 14105727525) (lf 14105727525)) (node (lf 15694935983236) (lf 16795909023756) (lf 15694935983236) (lf 15694935983236)) (node (lf 29153899) (lf 23665336356) (lf 29153899) (lf 29153899)) (node (lf 199017) (lf 16386939738172) (lf 199017) (lf 199017))))) (node (node (node (node (lf 99987) (lf 199555) (lf 17624989755472) (lf 99987)) (node (lf 24876765833) (lf 7894513913724952) (lf 24876765833) (lf 24876765833)) (node (lf 14114132489) (lf 62504558) (lf 14114132489) (lf 14114132489)) (node (lf 32274502884) (lf 24740655146) (lf 32274502884) (lf 32274502884))) (node (node (lf 7048439728771718) (lf 17480961031198) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 46486161) (lf 8458426749328414) (lf 46486161) (lf 46486161)) (node (lf 32401366729) (lf 35682312) (lf 32401366729) (lf 32401366729)) (node (lf 64349875) (lf 11429460593700) (lf 64349875) (lf 64349875))) (node (node (lf 76435) (lf 51179596) (lf 76435) (lf 76435)) (node (lf 16257413687) (lf 13768354467894) (lf 16257413687) (lf 16257413687)) (node (lf 113363) (lf 22853735436) (lf 113363) (lf 113363)) (node (lf 17695059853504) (lf 8317827772620838) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 15281266963606) (lf 13769702936640) (lf 15281266963606) (lf 15281266963606)) (node (lf 34276212383) (lf 15420031539272) (lf 34276212383) (lf 34276212383)) (node (lf 64344805) (lf 17620140072972) (lf 64344805) (lf 64344805)) (node (lf 200005) (lf 8389847126954032) (lf 200005) (lf 200005)))) (node (node (node (lf 43326085) (lf 26212376600) (lf 43326085) (lf 43326085)) (node (lf 28598827) (lf 8951007156935704) (lf 28598827) (lf 28598827)) (node (lf 104011) (lf 34418281510) (lf 104011) (lf 104011)) (node (lf 34288819919) (lf 31184703536) (lf 34288819919) (lf 34288819919))) (node (node (lf 38083205) (lf 26220206134) (lf 38083205) (lf 38083205)) (node (lf 48064147) (lf 7894103744345128) (lf 48064147) (lf 48064147)) (node (lf 30706197) (lf 11425702497288) (lf 30706197) (lf 30706197)) (node (lf 16271069753) (lf 8174890991509540) (lf 16271069753) (lf 16271069753))) (node (node (lf 48049811) (lf 12527383637016) (lf 48049811) (lf 48049811)) (node (lf 50688681) (lf 7050093540704314) (lf 50688681) (lf 50688681)) (node (lf 65119) (lf 8174063136557068) (lf 65119) (lf 65119)) (node (lf 206095) (lf 8316179042037802) (lf 206095) (lf 206095))) (node (node (lf 60115589) (lf 37810252) (lf 60115589) (lf 60115589)) (node (lf 8740172337) (lf 27680349260) (lf 8740172337) (lf 8740172337)) (node (lf 61197991) (lf 11701385712654) (lf 61197991) (lf 61197991)) (node (lf 216399) (lf 16379960391736) (lf 216399) (lf 216399)))) (node (node (node (lf 43851399) (lf 30102569027) (lf 43851399) (lf 43851399)) (node (lf 28604941) (lf 6556821374921758) (lf 28604941) (lf 28604941)) (node (lf 11688643591178252) (lf 34418290744) (lf 11688643591178252) (lf 11688643591178252)) (node (lf 15195230769) (lf 67203128) (lf 15195230769) (lf 15195230769))) (node (node (lf 27824823947) (lf 26221277242) (lf 27824823947) (lf 27824823947)) (node (lf 64309909) (lf 8950596987555880) (lf 64309909) (lf 64309909)) (node (lf 126681) (lf 8315624722817032) (lf 126681) (lf 126681)) (node (lf 65922747) (lf 16789594470436) (lf 65922747) (lf 65922747))) (node (node (lf 7612489329617032) (lf 14177456397342) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 33738815147) (lf 24995993658) (lf 33738815147) (lf 33738815147)) (node (lf 17622443342032) (lf 8385581687526412) (lf 17622443342032) (lf 17622443342032)) (node (lf 198949) (lf 8317828309491754) (lf 198949) (lf 198949))) (node (node (lf 6587436581) (lf 7892177451498520) (lf 6587436581) (lf 6587436581)) (node (lf 35395) (lf 15346759126024) (lf 35395) (lf 35395)) (node (lf 32407670441) (lf 17614236567572) (lf 32407670441) (lf 32407670441)) (node (lf 218459) (lf 16244131530812) (lf 218459) (lf 218459)))) (node (node (node (lf 22722974343) (lf 15419375140888) (lf 22722974343) (lf 22722974343)) (node (lf 62740111) (lf 7050089782607902) (lf 62740111) (lf 62740111)) (node (lf 8389164252632206) (lf 16386966215788) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408720049) (lf 67209284) (lf 32408720049) (lf 32408720049))) (node (node (lf 14317311564940) (lf 14183106911304) (lf 14317311564940) (lf 14317311564940)) (node (lf 24878343847) (lf 12806270252086) (lf 24878343847) (lf 24878343847)) (node (lf 45593) (lf 8177086256685064) (lf 45593) (lf 45593)) (node (lf 34560929519) (lf 17615046595622) (lf 34560929519) (lf 34560929519))) (node (node (lf 40708749) (lf 13218604941366) (lf 40708749) (lf 40708749)) (node (lf 8740695583) (lf 14182002497600) (lf 8740695583) (lf 8740695583)) (node (lf 124651) (lf 8175437526102028) (lf 124651) (lf 124651)) (node (lf 210231) (lf 14317294483504) (lf 210231) (lf 210231))) (node (node (lf 7663276553) (lf 12527365811224) (lf 7663276553) (lf 7663276553)) (node (lf 20746823) (lf 16246155302932) (lf 20746823) (lf 20746823)) (node (lf 65919723) (lf 26349701156) (lf 65919723) (lf 65919723)) (node (lf 203119) (lf 34423760956) (lf 203119) (lf 203119)))))) (node (node (node (node (node (lf 69253) (lf 215409) (lf 8319481066606660) (lf 69253)) (node (lf 22726658697) (lf 8949357889481752) (lf 22726658697) (lf 22726658697)) (node (lf 60661447) (lf 55402544) (lf 60661447) (lf 60661447)) (node (lf 62772907) (lf 32792176676) (lf 62772907) (lf 62772907))) (node (node (lf 27015844485) (lf 12528863702046) (lf 27015844485) (lf 27015844485)) (node (lf 16378902432910) (lf 13215377424414) (lf 16378902432910) (lf 16378902432910)) (node (lf 13040393805) (lf 5779876012365832) (lf 13040393805) (lf 13040393805)) (node (lf 34557252273) (lf 31736256616) (lf 34557252273) (lf 34557252273))) (node (node (lf 40708755) (lf 26886336584) (lf 40708755) (lf 40708755)) (node (lf 25683650199) (lf 7050093003833398) (lf 25683650199) (lf 25683650199)) (node (lf 23368217) (lf 17623897135112) (lf 23368217) (lf 23368217)) (node (lf 9024756338244798) (lf 8315628749348902) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 57750668) (lf 16517139849270) (lf 57750668) (lf 57750668)) (node (lf 17062196767) (lf 7895481355115584) (lf 17062196767) (lf 17062196767)) (node (lf 100003) (lf 13075507345420) (lf 100003) (lf 100003)) (node (lf 205113) (lf 34405906480) (lf 205113) (lf 205113)))) (node (node (node (lf 9703941) (lf 215421) (lf 17624191786092) (lf 9703941)) (node (lf 8174891678910600) (lf 7261744967225368) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 28104298121) (lf 14523474927652) (lf 28104298121) (lf 28104298121)) (node (lf 15195756111) (lf 31183130666) (lf 15195756111) (lf 15195756111))) (node (node (lf 40704651) (lf 14182428744744) (lf 40704651) (lf 40704651)) (node (lf 25950507665) (lf 8953344424468510) (lf 25950507665) (lf 25950507665)) (node (lf 32405562057) (lf 67178504) (lf 32405562057) (lf 32405562057)) (node (lf 126583) (lf 6204153822991396) (lf 126583) (lf 126583))) (node (node (lf 77335) (lf 27700031566) (lf 77335) (lf 77335)) (node (lf 16257413673) (lf 24459122742) (lf 16257413673) (lf 16257413673)) (node (lf 114331) (lf 27954028556) (lf 114331) (lf 114331)) (node (lf 204035) (lf 6486041923969066) (lf 204035) (lf 204035))) (node (node (lf 20003) (lf 25807614016) (lf 20003) (lf 20003)) (node (lf 66944699) (lf 8458432386473032) (lf 66944699) (lf 66944699)) (node (lf 62245541) (lf 17623898183692) (lf 62245541) (lf 62245541)) (node (lf 213321) (lf 17624176057392) (lf 213321) (lf 213321)))) (node (node (node (lf 69127) (lf 25002275875) (lf 69127) (lf 69127)) (node (lf 28604971) (lf 8953343619162136) (lf 28604971) (lf 28604971)) (node (lf 16108059722890) (lf 34418283562) (lf 16108059722890) (lf 16108059722890)) (node (lf 66969319) (lf 46692402) (lf 66969319) (lf 66969319))) (node (node (lf 18564731638790) (lf 26220228662) (lf 18564731638790) (lf 18564731638790)) (node (lf 32664022707) (lf 13216708067368) (lf 32664022707) (lf 32664022707)) (node (lf 48729) (lf 6485625043702792) (lf 48729) (lf 48729)) (node (lf 13237654827085880) (lf 12666411184164) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 78361) (lf 14176651090968) (lf 78361) (lf 78361)) (node (lf 95803) (lf 13219135520826) (lf 95803) (lf 95803)) (node (lf 114335) (lf 6203875723856908) (lf 114335) (lf 114335)) (node (lf 206101) (lf 14316489177130) (lf 206101) (lf 206101))) (node (node (lf 10351220159693830) (lf 17482433756238) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 21998972989488) (lf 17486992433228) (lf 21998972989488) (lf 21998972989488)) (node (lf 16270021193) (lf 13488094214158) (lf 16270021193) (lf 16270021193)) (node (lf 217429) (lf 8598480533620792) (lf 217429) (lf 217429)))) (node (node (node (lf 70153) (lf 37810243) (lf 70153) (lf 70153)) (node (lf 50160295) (lf 7893827524258846) (lf 50160295) (lf 50160295)) (node (lf 14918913551) (lf 67216956) (lf 14918913551) (lf 14918913551)) (node (lf 32409246441) (lf 61921340) (lf 32409246441) (lf 32409246441))) (node (node (lf 54345359) (lf 26222827584) (lf 54345359) (lf 54345359)) (node (lf 32795871380) (lf 17477328738344) (lf 32795871380) (lf 32795871380)) (node (lf 114375) (lf 8316174478635016) (lf 114375) (lf 114375)) (node (lf 51034777660) (lf 17618535745572) (lf 51034777660) (lf 51034777660))) (node (node (lf 8140299) (lf 12529531120680) (lf 8140299) (lf 8140299)) (node (lf 17205419660442) (lf 15418158792762) (lf 17205419660442) (lf 17205419660442)) (node (lf 58983) (lf 12113434140684) (lf 58983) (lf 58983)) (node (lf 200999) (lf 8601227433662506) (lf 200999) (lf 200999))) (node (node (lf 6587436553) (lf 6766964731039768) (lf 6587436553) (lf 6587436553)) (node (lf 100933) (lf 34418266120) (lf 100933) (lf 100933)) (node (lf 32407655081) (lf 8316176089247764) (lf 32407655081) (lf 32407655081)) (node (lf 217441) (lf 16245742149692) (lf 217441) (lf 217441))))) (node (node (node (node (lf 99973) (lf 211321) (lf 8319482677219408) (lf 99973)) (node (lf 24874667657) (lf 7894101596861464) (lf 24874667657) (lf 24874667657)) (node (lf 14112034373) (lf 114236) (lf 14112034373) (lf 14112034373)) (node (lf 28628557) (lf 24739606566) (lf 28628557) (lf 28628557))) (node (node (lf 27017945737) (lf 13426109218846) (lf 27017945737) (lf 27017945737)) (node (lf 90673) (lf 7895064474849310) (lf 90673) (lf 90673)) (node (lf 15192072783) (lf 9638996088840) (lf 15192072783) (lf 15192072783)) (node (lf 9023792654438576) (lf 32811051116) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 7400970914441363) (lf 27700010060) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8668436978558102) (lf 8457467897872438) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 56988313) (lf 9776971914252) (lf 56988313) (lf 56988313)) (node (lf 34560926401) (lf 8175441015762982) (lf 34560926401) (lf 34560926401))) (node (node (lf 10069194215795726) (lf 13768897630266) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25954186911) (lf 8459668263321664) (lf 25954186911) (lf 25954186911)) (node (lf 30724709) (lf 16236615333900) (lf 30724709) (lf 30724709)) (node (lf 211265) (lf 8317004481071152) (lf 211265) (lf 211265)))) (node (node (node (lf 18098693) (lf 211867) (lf 18098693) (lf 18098693)) (node (lf 10492234942923786) (lf 8950594840072216) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 31327621769) (lf 15972892200996) (lf 31327621769) (lf 31327621769)) (node (lf 12886153900119118) (lf 67195946) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 44899979) (lf 13425310200886) (lf 44899979) (lf 44899979)) (node (lf 16518490706064) (lf 12529513294888) (lf 16518490706064) (lf 16518490706064)) (node (lf 16522794081480) (lf 6485212726839304) (lf 16522794081480) (lf 16522794081480)) (node (lf 31780407) (lf 8174478674646052) (lf 31780407) (lf 31780407))) (node (node (lf 8138247) (lf 30115950688) (lf 8138247) (lf 8138247)) (node (lf 10985778093510680) (lf 8951011183467574) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 128715) (lf 5851894561392652) (lf 128715) (lf 128715)) (node (lf 222127) (lf 7330466860392490) (lf 222127) (lf 222127))) (node (node (lf 85667) (lf 15420044132424) (lf 85667) (lf 85667)) (node (lf 34275683999) (lf 15420037840968) (lf 34275683999) (lf 34275683999)) (node (lf 8601235784829092) (lf 37255182) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 212301) (lf 8319478650687538) (lf 212301) (lf 212301)))) (node (node (node (lf 18619911) (lf 25812607040) (lf 18619911) (lf 18619911)) (node (lf 28598821) (lf 6766965536346142) (lf 28598821) (lf 28598821)) (node (lf 14651005509) (lf 34415140912) (lf 14651005509) (lf 14651005509)) (node (lf 15195757161) (lf 48265272) (lf 15195757161) (lf 15195757161))) (node (node (lf 21378702983) (lf 13426116558906) (lf 21378702983) (lf 21378702983)) (node (lf 64320179) (lf 13216719601704) (lf 64320179) (lf 64320179)) (node (lf 48663) (lf 8174474916549640) (lf 48663) (lf 48663)) (node (lf 63091) (lf 17616925126692) (lf 63091) (lf 63091))) (node (node (lf 5047131659050690568) (lf 17475185998872) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8202774059) (lf 7895068232945722) (lf 8202774059) (lf 8202774059)) (node (lf 47270116440) (lf 6204150601765900) (lf 47270116440) (lf 47270116440)) (node (lf 218393) (lf 16790399776810) (lf 218393) (lf 218393))) (node (node (lf 44387975) (lf 32250065008) (lf 44387975) (lf 44387975)) (node (lf 34544647857) (lf 16520354783310) (lf 34544647857) (lf 34544647857)) (node (lf 6489413298765219912) (lf 17623898707982) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 213335) (lf 8390123078604856) (lf 213335) (lf 213335)))) (node (node (node (lf 9293627404848132) (lf 13421544225816) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 62750385) (lf 6768202486936606) (lf 62750385) (lf 62750385)) (node (lf 6020685853485730830) (lf 34418293822) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34557255401) (lf 26356516926) (lf 34557255401) (lf 34557255401))) (node (node (lf 28089589389) (lf 16518487007296) (lf 28089589389) (lf 28089589389)) (node (lf 7664854567) (lf 15415742873640) (lf 7664854567) (lf 7664854567)) (node (lf 102039) (lf 15961199507464) (lf 102039) (lf 102039)) (node (lf 13449173917031518) (lf 8319476771639332) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 79499) (lf 22586365992) (lf 79499) (lf 79499)) (node (lf 17070651) (lf 17479744679994) (lf 17070651) (lf 17070651)) (node (lf 124645) (lf 8385994004389900) (lf 124645) (lf 124645)) (node (lf 207147) (lf 8315767530480688) (lf 207147) (lf 207147))) (node (node (lf 14103629321) (lf 7892864646271000) (lf 14103629321) (lf 14103629321)) (node (lf 5840188786643076100) (lf 14524542382092) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16524007542952) (lf 17618531551252) (lf 16524007542952) (lf 16524007542952)) (node (lf 197987) (lf 16386402865212) (lf 197987) (lf 197987))))) (node (node (node (node (lf 75403) (lf 217465) (lf 8601232533936208) (lf 75403)) (node (lf 24874666633) (lf 7050088977301528) (lf 24874666633) (lf 24874666633)) (node (lf 14114132549) (lf 60931688) (lf 14114132549) (lf 14114132549)) (node (lf 55885) (lf 67193894) (lf 55885) (lf 55885))) (node (node (lf 7047339141565572) (lf 15419376713758) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 15183667753) (lf 16513910216734) (lf 15183667753) (lf 15183667753)) (node (lf 15192072777) (lf 22315813896) (lf 15192072777) (lf 15192072777)) (node (lf 30729779) (lf 67233908) (lf 30729779) (lf 30729779))) (node (node (lf 18969802318852) (lf 31496227) (lf 18969802318852) (lf 18969802318852)) (node (lf 94777) (lf 7261748993757238) (lf 94777) (lf 94777)) (node (lf 63003) (lf 8313701114325004) (lf 63003) (lf 63003)) (node (lf 34560663744) (lf 16240104994854) (lf 34560663744) (lf 34560663744))) (node (node (lf 5155429569463331854) (lf 16517676720186) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34276212407) (lf 8953348987871296) (lf 34276212407) (lf 34276212407)) (node (lf 28625477) (lf 8316587332369420) (lf 28625477) (lf 28625477)) (node (lf 220481) (lf 8388197859500080) (lf 220481) (lf 220481)))) (node (node (node (lf 43324037) (lf 219519) (lf 43324037) (lf 43324037)) (node (lf 12867109) (lf 20432590872) (lf 12867109) (lf 12867109)) (node (lf 8177644761352328) (lf 15972892725286) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63299307) (lf 25547537456) (lf 63299307) (lf 63299307))) (node (node (lf 72205) (lf 13770115551286) (lf 72205) (lf 72205)) (node (lf 10774259140674578) (lf 8949360036965416) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 108227) (lf 8314800089090056) (lf 108227) (lf 108227)) (node (lf 66973367) (lf 12116655366180) (lf 66973367) (lf 66973367))) (node (node (lf 40185479) (lf 34142485624) (lf 40185479) (lf 40185479)) (node (lf 25952612009) (lf 16517133557814) (lf 25952612009) (lf 25952612009)) (node (lf 115421) (lf 11288800413708) (lf 115421) (lf 115421)) (node (lf 206089) (lf 8597104265027626) (lf 206089) (lf 206089))) (node (node (lf 10280713976038404) (lf 27686640716) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8740698681) (lf 17481623728200) (lf 8740698681) (lf 8740698681)) (node (lf 29150759) (lf 11289068849166) (lf 29150759) (lf 29150759)) (node (lf 210255) (lf 14318368225336) (lf 210255) (lf 210255)))) (node (node (node (lf 43848327) (lf 51191884) (lf 43848327) (lf 43848327)) (node (lf 16009741) (lf 8455815409192990) (lf 16009741) (lf 16009741)) (node (lf 11688643994620996) (lf 28368205880) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 15195755057) (lf 31186800696) (lf 15195755057) (lf 15195755057))) (node (node (lf 27824824975) (lf 15418170064954) (lf 27824824975) (lf 27824824975)) (node (lf 48581269) (lf 7895065817026600) (lf 48581269) (lf 48581269)) (node (lf 111315) (lf 6908249828777992) (lf 111315) (lf 111315)) (node (lf 66975475) (lf 15964957603876) (lf 66975475) (lf 66975475))) (node (node (lf 12664958429320) (lf 13215383715870) (lf 12664958429320) (lf 12664958429320)) (node (lf 5660817894048289818) (lf 14181197191226) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 9022690991124688) (lf 6907838048785420) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 215327) (lf 8176266186360874) (lf 215327) (lf 215327))) (node (node (lf 60640903) (lf 6766277536267288) (lf 60640903) (lf 60640903)) (node (lf 34410429624) (lf 17486992437360) (lf 34410429624) (lf 34410429624)) (node (lf 6489413298765205544) (lf 38828052) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 210267) (lf 34409577532) (lf 210267) (lf 210267)))) (node (node (node (lf 20573393543) (lf 21917374488) (lf 20573393543) (lf 20573393543)) (node (lf 62740135) (lf 8457052359783454) (lf 62740135) (lf 62740135)) (node (lf 27836386959) (lf 16386432490600) (lf 27836386959) (lf 27836386959)) (node (lf 32409232049) (lf 67206206) (lf 32409232049) (lf 32409232049))) (node (node (lf 12114126772360) (lf 17480969944128) (lf 12114126772360) (lf 12114126772360)) (node (lf 5588619149531696150) (lf 17477328760872) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 49753) (lf 8176261622958088) (lf 49753) (lf 49753)) (node (lf 34560931575) (lf 17623904475172) (lf 34560931575) (lf 34560931575))) (node (node (lf 49102491) (lf 22586388520) (lf 49102491) (lf 49102491)) (node (lf 8740697655) (lf 8458018995867712) (lf 8740697655) (lf 8740697655)) (node (lf 124647) (lf 12663189958668) (lf 124647) (lf 124647)) (node (lf 199987) (lf 8316179847344176) (lf 199987) (lf 199987))) (node (node (lf 7661177353) (lf 6556820569615384) (lf 7661177353) (lf 7661177353)) (node (lf 15694935983236) (lf 15347297571854) (lf 15694935983236) (lf 15694935983236)) (node (lf 28628523) (lf 24739082276) (lf 28628523) (lf 28628523)) (node (lf 201065) (lf 16799258171452) (lf 201065) (lf 201065))))) (node (node (node (node (lf 6836920372497540) (lf 201607) (lf 8390129521055848) (lf 6836920372497540)) (node (lf 31321318057) (lf 8457463871340568) (lf 31321318057) (lf 31321318057)) (node (lf 5912387943877872708) (lf 131283) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 63036138) (lf 44595242) (lf 63036138) (lf 63036138))) (node (node (lf 7048439728771716) (lf 12529536101416) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 63267497) (lf 14177450105886) (lf 63267497) (lf 63267497)) (node (lf 28105872017) (lf 27952979976) (lf 28105872017) (lf 28105872017)) (node (lf 125557) (lf 7329778860313636) (lf 125557) (lf 125557))) (node (node (lf 40184453) (lf 34142485580) (lf 40184453) (lf 40184453)) (node (lf 7664849433) (lf 8950598866604086) (lf 7664849433) (lf 7664849433)) (node (lf 113355) (lf 23659044876) (lf 113355) (lf 113355)) (node (lf 34556985536) (lf 17620146888742) (lf 34556985536) (lf 34556985536))) (node (node (lf 15281266963598) (lf 25807591488) (lf 15281266963598) (lf 15281266963598)) (node (lf 50165431) (lf 16519547361352) (lf 50165431) (lf 50165431)) (node (lf 61196997) (lf 8319473550413836) (lf 61196997) (lf 61196997)) (node (lf 202053) (lf 17623370747952) (lf 202053) (lf 202053)))) (node (node (node (lf 51714693) (lf 26213949470) (lf 51714693) (lf 51714693)) (node (lf 16012837) (lf 8459662894612504) (lf 16012837) (lf 16012837)) (node (lf 20748875) (lf 15348110221354) (lf 20748875) (lf 20748875)) (node (lf 66970351) (lf 31721576496) (lf 66970351) (lf 66970351))) (node (node (lf 19364385924) (lf 14182432414774) (lf 19364385924) (lf 19364385924)) (node (lf 63794867) (lf 8457053701960744) (lf 63794867) (lf 63794867)) (node (lf 45664481348) (lf 8174200038640648) (lf 45664481348) (lf 45664481348)) (node (lf 13237654830239832) (lf 8315628480913444) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 41758343) (lf 12802261546008) (lf 41758343) (lf 41758343)) (node (lf 50688665) (lf 13219123986490) (lf 50688665) (lf 50688665)) (node (lf 48671) (lf 8314800625960972) (lf 48671) (lf 48671)) (node (lf 208143) (lf 8597654020845610) (lf 208143) (lf 208143))) (node (node (lf 15690632610948) (lf 34129116236) (lf 15690632610948) (lf 15690632610948)) (node (lf 11263474171670576) (lf 17482429013068) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64868007) (lf 8315213211259918) (lf 64868007) (lf 64868007)) (node (lf 203089) (lf 16792278825016) (lf 203089) (lf 203089)))) (node (node (node (lf 52240007) (lf 30115962976) (lf 52240007) (lf 52240007)) (node (lf 46487207) (lf 6767927609027614) (lf 46487207) (lf 46487207)) (node (lf 11688643994617868) (lf 28371355708) (lf 11688643994617868) (lf 11688643994617868)) (node (lf 15195218481) (lf 49839164) (lf 15195218481) (lf 15195218481))) (node (node (lf 54337163) (lf 17480968371258) (lf 54337163) (lf 54337163)) (node (lf 24742807700) (lf 14178781272104) (lf 24742807700) (lf 24742807700)) (node (lf 111255) (lf 8597099701624840) (lf 111255) (lf 111255)) (node (lf 65918651) (lf 34402760740) (lf 65918651) (lf 65918651))) (node (node (lf 14868143221896) (lf 15414406987806) (lf 14868143221896) (lf 14868143221896)) (node (lf 33737762475) (lf 17479744657466) (lf 33737762475) (lf 33737762475)) (node (lf 17622443339984) (lf 8596687921632268) (lf 17622443339984) (lf 17622443339984)) (node (lf 199973) (lf 17620147937322) (lf 199973) (lf 199973))) (node (node (lf 7661178405) (lf 8455127409114136) (lf 7661178405) (lf 7661178405)) (node (lf 36419) (lf 28355622920) (lf 36419) (lf 36419)) (node (lf 31333388969) (lf 17615041877012) (lf 31333388969) (lf 31333388969)) (node (lf 207763) (lf 16381571008572) (lf 207763) (lf 207763)))) (node (node (node (lf 27017941639) (lf 16514591809560) (lf 27017941639) (lf 27017941639)) (node (lf 50155151) (lf 13215365890078) (lf 50155151) (lf 50155151)) (node (lf 8389164252630158) (lf 16799283079276) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34557254353) (lf 31193092176) (lf 34557254353) (lf 34557254353))) (node (node (lf 14317311564936) (lf 15420049113160) (lf 14317311564936) (lf 14317311564936)) (node (lf 25684176551) (lf 7894105623393334) (lf 25684176551) (lf 25684176551)) (node (lf 25473609) (lf 8319473013542920) (lf 25473609) (lf 25473609)) (node (lf 34560929471) (lf 12116923801638) (lf 34560929471) (lf 34560929471))) (node (node (lf 58010253) (lf 13768360759350) (lf 58010253) (lf 58010253)) (node (lf 17062723127) (lf 15418957797440) (lf 17062723127) (lf 17062723127)) (node (lf 120515) (lf 8316175015505932) (lf 120515) (lf 120515)) (node (lf 213303) (lf 15966568216624) (lf 213303) (lf 213303))) (node (node (lf 14107828777) (lf 7260508016634904) (lf 14107828777) (lf 14107828777)) (node (lf 20745735) (lf 58542116) (lf 20745735) (lf 20745735)) (node (lf 62248651) (lf 27960320036) (lf 62248651) (lf 62248651)) (node (lf 205711) (lf 17620153180222) (lf 205711) (lf 205711)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19aa1418b2cd86411e2ca41162ef1bc82521e1a14a86462eb8658f218b6cdb68b662e71c386c729e86c58b8e29236161af29ea1ad8b7ca8e0a082ee0d1612f35b8a8a1d1a12e36da2d238562db0b8a1ed8b5c87a29a62d331f8e3d89bca72366a26d8b3ce2219887ad8b2d04a40862c715d861b1b084be185c61627886193e1cd9a35589f63518f858b0ce1e1eb46c71b183218afca4229186c98aecd4626161b72a3a1b58adc6de1e162b306881fd8abc74684b62ab286a24d8a9c2e20c2624f09c866a89362a30c8a14a1e3629f85187898a6c57619a85c58a5ca82389a2693e1c9863e18f924128fd640890624148d7e3778c9e37262932ec90218a3c10603b803d859ca72280a1658a2c7361e94eff17a86aa3bf8f174128f158a1c7d225f6283019817d3bed05e3be627f4088d8589ee1d240762171fe8f9b4178f9a26a61df3598d6a2c44ea71be8ea688561a728ba1bd3ccca822538a162ab4ea73a986de8694f2f3cc8f2d3f4cfd21b7a1dd89dd06a3ded0163de42c329f87120b0627319f82ad89bcde28758a9d89ac95a2ae60732a3875281c62672828b8e36362632a0a255163e0aa163625f1c587a51cac2d61ca4a9727f892e2a561bb25c8a69163c73e1b286ce163a1b9896c14e00f62570a08756816625325288fd893c2420ad624b366a1bd891c7d273c42c336682c2815624327489e21c7a071880cf1e3ca905e3f58ea63f4a2020c861b386c82523f683223adcf323ad4f0340a8f0188fcfca88ed02a3a66237308a0510b0c2c286f614f8538321877e1de1e162334129046374622f3ca8fd63f48a9d86ac6fe86aa1cd851e146416622b2a3874a81c61372a3874a84d622731e88f1888ca8a1ce833a2998e09887ca8a1cea05987ae1ea3a94daf36c8dae2c44eb33aca1de1e2621b2a28db61d48e15885c262864621329c8f1e3f090421e28aa232f8dd1728dca21de9c6d883c282816620b3f58fd181fe07e0a66207094a19104fca8a1d88c7e384413b04e800e04f62032668a9d87fcc863238b1187ecc7e38161f715d86c187ccda61b78dcd87bc5761b2617329ea17187ad05e3f0472b2a3872a0a0833985cca9e3f0905e3a9905a85c60bb09fa0b90bac2ea0648335879ca6e0c2617727ea175878e05e1e18fd2877cfd63ca617b85e8f85876cd9a817a1be875cfc2874d05e41661cf29e8d621bf8de1872c2220c261c7064817a00f61c3090830986fca7a358871237861bb1198b1186dc7420a0a07186cca062a761af378a1ab416a1a74178f1e1e1423308f823200f61a32a08a6e2ad619f2018871866e09637361974129045864ca7e1bc82d20c8618f3e48fd64148dcd862cf86861d04a3d34f8b40a8f89860ca7a366a13a378a17f411a17b412906185dc9860a68f864128e9585cc3222698de185bc74e382616b09a82b5859cdce2a7a0978259045858c2720ad615f15d861d856cfd63ac6157361a1533f48fd640c614f1e1a14b3a9a1474178f1d850c27235b861d84fc6fa18e9ca184ecd9a373613709aa07184cc65228482a13b2c0de2e0ceca40e8e612dfcb822df89e584bcdb6847cd6e3824f0f0d78b828474f0b40c8e9f3f58e9d2b0cb362f5438b2cd8c390dbc3620e2434b0d2836d0e2c15211a43870d28f0a3c3903a3ff8eca3b0838a0e18ac2000836d84aced23ae61272da8ba983cc15283c6123202803d847c0c60ec611b2fd8c350bdc2f60bc803d390ce4200261170bc86c9844c34e1778569391ce460024ee72d38c3514ccee614c610f2fe8c41842ce823bad03a3ba4ea30a88e5f3978ea1841c0be27947f31f087f13b4d03a3b24e4b3928ed1840cbfa2ff8a693b9ceca40e8ee53bcc2061594e533948ef183fc2e21b260fb3ba903a3c260f72be8c351fbc7c20228b5a1fb60f330084693a3c34e0e24e5b3968e8d83bcc0230e60eb3b38eef40f8eed839c9be18960e3828831139dce763cfd01a3cf60df0d6808a2d6837d311cc16059846930fcc3e2b68c45836d05e3a960d72dd8bd14f1c64e18e86524f160d319086564fc60cf0258b6a0e360cb34e8b3a35260c719e87b5058c16229a60c3409902a3c960b782d94a25498b925484f574058f5582fca8228589522ac60bb067a0ad82de0b652c8b8e52b60b72e58b9a5524be33428bdf2f88ad62f760b30f483ba65a60af0b58335823ca868235eeb7ba8cc232f9f997badeea32d9eed82acdbe36e8b1121dc2ea00f486b21d89b621a60a71f08b521fc4c073028c0629a60a30b682de00f609f3f18bb34128f852ebcbb22b08bad826c2ea05a60974128fc522cc87e22c60932228901267c9a62678de1823c80623f608b2018a8224d88f5821cdb6383608313e86cd81fcea64178e911b1cde20b0ceb23f5906d0abc2c226f82ad1b0c6c629986c181ecb622fc8c5981dcb3a2f460730bb833981bc12621b606b284864636160671bea055818c6820ae498f2638985817ca7227b8a9d816c2d60ce60570988321053c14e0558a69) (ReplayFast.packedGroup 6 0x29e82563588f4641b8ddd931cc8223c6277234a27637764c3052817d92fca6e0c364bb278833992dc94e92cca6e92bca162ac64ab0a087560ce64a70a0a0ad928c8b6927ca26372649b16d83091b1c2d21b164833668d5692064971d8a49336d8e09923d0660958f9d922cd9a37764872698d85920cc52377647f2898ddd8dac7ce8da647b053817d869e0da874a057869a05591dcd6e1d68e0991cc88631a88f191bc1521b064273558d9a3e78f46419904e40ca42591acd9a3558ddd919e1be89ea0693c2e4323c2a325918c2ee0d1645f01a812d916cb3a81da4572bb8d49914e18a25f457b09e8579913ceae3dd9025912e4323c2a0698dbc9fa0948a7e357a06a40790223e68bb21fda36e25f64231c4a42286f64478778e05910c06605f802204b643f3558de18c9c6468c9643b20188f590dc7d2903643309586460a8642f355a26d90acba23ebcfae3fb502b0a19029909cdde35f8dca3128b863068d21908d06e8568329907c1b207f641b3f08a9d905cc8223e64133668dc9903cd46817a09f827897d902e1d62a764072ec8fc62a764031f4898222ba3ff3d98f8d8fce0ba077817605ea3f18fec9822ec8fc62a6419f1f4819e260618720fa18622b63f7079a0e329ba0e18fce0ae8fbc27600f63eb1baa3e7355a3e33668de18f7ca062a663db26fa0ad8f5c7d273d63d34138dcd15ec57a087627f8a4897d85dc9fa351898685d8bb2269a27d8f3ca6e2ac46c736a87061b163cb35789fa351a06a40790223e68bb2208897d7e4cb8e7e463c73518a9a82789858f0c2760874fb33958fb18efcb3e1fa63bb0e685158edc39a18962f78bd8d7d8e5c39a114635f30384698cbcd4681a62f7268883d894c87e234622f15d8615889c0861fa620306aa2dd834c6ea833c39a18560b331488d1417c3760dc87f1412c806218503f0a1903b02c89e540ac27a00f502729da395406ca7288b501729ca201401ca1e8d74fff0b4a2f53fdc2d28cb4fe724ea2253f8ca868944fdf193a0d13f5c3ce82c4ef30d58ef13efc3de833432729f832515bc35615b456b0d5856915cc35615c45670d585650e3c34e0e343970d38395117c35211747df1ee87dd235ca762354aa329c8aa1378ca7a378432f29f832d0c7ca7e0c7432b29f8329379ca7a3794ddf29e8ddd237ca7623748d329d88d1236ca762364fab3f58fa93d1cfd63d14f5b3f58f59399d01a3994faf40f8fad391d03e3914f3b40f8f393a1d03e3a14ebf40f8ebd3d9d0163d94f9f40a8f9d3eed02a4094fa34128fa13d7d04a3d74fa74178fa53c4d05e3c44f1b3c690053edcf1a3fd4f433c68f4139ecfbe39e4e6f3ef8e6d3a2cffe3a24ad340e8ad1390d03a3904ad33f78ad13eccfe62b44faf3f88ad128ccfb628c4fab3ee8a313e9cfae28c4fa33ec8a3126acfa626a4f9f3e889a93d1cfaa26a4e4f3e789a9200cf46200400b39380098eccd568b9cdaa0b4a2e58ebcb6a0e4c34e0e44a9729c8a958eac2620c8ca7e0c84a9b29c8a998e9c2d609a833937aca7a37a606b357a069819ca7e819633b287a33982eca8e82e60af2a3a0ad821ca8a82160932a1a0911f8c7c21f8421f25d821d0dfc35a0df43b30d783b12aeca822ae4ab72a08ab52acca822ac4aaf2a08aad223c7ca22347e71f087e51fac7c21fa48f72a188f52afca822af446b0d8846923eca8623e48f32a188f123fca8623f49032a18901385ca8a3854e072a28e05383ca8a38345930d985910d0ca8e0d043372a383350ceca8e0ce4e0b2a28e09384ca8a38462df1d0a2dd83cc36283c4c470d88c458e8c17a05da39f00f823209982b189aca6e89a639b08883050d1ca8e0d162572a3a255816ca8e81663970c78a2a2354ea3281a05e3a88fd90bac2ea00f639306aa38f0bb874a0cfca8e0cf638b89e8d85883ca8a1d7a20d8e1c06604a63832ce8d4a2bb8bd58dfc17600f637b0f79d398ddcf163aa42eb2a382e98dcc0ce8dbc7ce219636b2e188613dacfd63da63673e49051861e1863d7616f2a28db685b419f862883d064c192067803d8d8c26a81c4a9f29c8a9d8d7c95604782b227788718b2ca028b2635b1908d5e36163574118dcd8bdc2528bd62cb8b28dcd8d4d02235f634f29f82520c8634b83087818d1e1461e3634308882b58cfcf1e1e24f5340a8f513a6ce9a40a8f261e1633b09a811e0ac505b4178a7a4168de187eca8a87e63378548d8d8cccdaa29e870a3588de185ce17226689961b1626b2a0a2698cbca0236a870e85c632b190a3273578d8d847ca8e1d7a11d8c8c87e22d62a329fa2a18c7c7fa212500f332902640a900d8c6c35a1706313170a3121714e570028fbe39562f31d1a2f186cca7e86c63170948299815ca7e1c4a0558abca8a8ab6313020837d889c806889630f27782b13e4cfd63e44f6f4178f6d402e1d2402630b0a6a23a3c963073cb8791404d01640462f315da2f18c0dcee1dc9cd98bfcf1e1e362fb24ea08d8bdcda6355a2e5853ca7e85362f3)) (q (ReplayFast.packedGroup 6 0x5d3480f31c880e23c500704790060ac8bc227787f2219420f27f89162a6415b083815a00f675727f8a999d4ca0a2e3a53d264c91e314899237789962688a9a93c88d1264d06a41b8f7a88288d22648a99937cc5282c8d62937674f6b39d6e12d9f01844cd2e844674b2e48b8e56b5e1f7469c8232e9d11765cafe2b88c39404d0127659d420f59969404d0120ef83ee65f501367283c27874fcf4048fcd9c2c55a1ec597765d83ea0f4840265459779c283f60f199759d0e7429d29f0d9c2e70a656674b76284ae6b9674776184ae6b867439d09dbe1269b299d0c4961289a899cfe73e7a49dae11b9efd9cfe73e11c8496757673f75e847e798673b01a81359c6e71a7599ac212b9ea19c6e71a122847e6a2671b9c69dbd9cdc5d208485919c3e7369c39aaa1219a6d9c3c4929c367376c79db21209e959cce73212284ae75867336ad847e69f672f07681ea23d672b280892a98e657719ea5759c9dfe67b1847e77867234978b8e4805d7375ca72277084a67686723125849e7ea5d7375c9f1212c9ef19c7cb4e0df671b6ca84827a867172e39fe59c4da3a11f9a319c3c4b6755663798d8d8d9c2c3de74c63372808b928cd8a9d9c1d29624a928904fc9ba04f670324a8a999bfca02974e5d22a766fb0b883119bdc34e0d585ed996e65a3f166f328482999bbc2e20c34f6b21f8c5222d8f6a37766eb2908a461b3627b3668d8689e8ddd9b9c88a00f66e32ff888d9b7c1a207b66db0b5830d064e6a206466d72cd844d064c19221de6a20d0833e09f88759b4c196068803d0c5c10a03c803d0c0c30229183159b3cda637361c70b5a0ba9a8833e87183019b2c93a31e8d299b1ca062a74ec70d28ba63ed8ec59b0cdaa41666bf03ca0a19aec2ee0cf63ab26f89de21b61eb87aa3a99adc81206988f596fc12296f66b3355a4d99abcd6289b637f05ea37d9aac95608063c30b9a3c19a9cd864118dd59a8c276816669f0b583099a6e1562a766972e9a6930378ff339b8ff123ac8ea259668f2978e0d8fbc27e8fb60b3249887e1fea0b192ec1aa0cf6223388a4ba2ad89ba26fa2219a2cf4636364bb2918a421cea4ba1ce8e09885ca7688562e3351a2e1347cc7e347668728589522af66833088da6374667f285894e2af667b1f49cf98b8e2e225f66773ea905199cc7361ec607f098a07e8ea666f351a18e261666b357a629999c46a13e8db2385666330b8dd196fcbce2558869262c98a998a5be79484ae6a7666311b849a1259aa996fc47e1209acd262c98a75b9a661229d4d262c98a69884a27554d8b11b849e1259e95263c47e1219f01262c47611c9a6d20adf0a6b8848a79b482304888690a7c8223e08f962ec8f9a39790220a7882a3624823263898a208829e3a48e5e3e6903696f482320888363e6901e362665f325850d996cf5e22d665711f849679c505b4168a99994cd563579315993c2560a6664b355a629991c7d226066438d9a13998fe17a892638b366a38a378663b361a6378548a9998ccd563579669959c7d2959662f2508ab998ac9f6989cd4693666232858ab5987e06a89ea331986cd5e8e2a331985c6fa984d01a1e1660f0b8a58d973e5ce218660b15da2bd416d05a3f066073518d85980c9f290065ff8658dcd8e5c5368e565fb057803d97dc1ce24065f33008ee597bc64685d65eb2508c8234a65e735ba5c1978c722977cc7e38365db28f8aad975cd3e3eea069974e1a63f065cf01c87f1972c7ca29a65c72d58d49970cc7e38465bf2078d8996ece1e1c8a5b731fa08596ce32e854a05d96bc5461c687a987ae1ea817644b351a44996ac7d27ec65a72788345968c72e8b6461b1988619857c9be26e8716857658b351a589815cf063c0a15a419a055967c2d21c38daa85c659b3558d852f2c39a1124bbf2ef8bca2c465972fd8b11186c71615d861a1ea659315da58f36d86c9962cd9a3558dca35f8c9e37765871958b92364658305b831195fc4661b3657b3f2a23a3f08efa095829a0a8822203385c611485620e085ed95dc5361ea64d70b4a4d56f2df2225e9bc995ccc3e733656f1f4a0151b1c2621b1656b4108dc9959c8b28ff897d3dacf6a41b656325fa2938a48d7d957cda63e94f473d19031956c2628928d623e790653adceb640d65578828a9d954c6820ab654f36d8e15952c80623c654703e826e0ac654328988b594fcfba3d4a2f5927cc2292788ad94ee20a2a8653704782ad94cc7d2729652f21f8fa594ac9ba27882b1949c07e1f9652327882b5894c7fa89463fb27b89221f4a3f9947c1a600f64079018985946c1b6070803d945cd7a72c65132e6a329943cc823f8650b0e780c9941c11a0ab6503358a3e193fcbce255855621a8456021a4fb2d687f193dc5be83285d193ccf7a3f364ef243a25193ac7060b4a3a98e7c26e8e764e72018965938c9da240433b1d78339937cf7a41a8de9936e2e226164d71c3a34d934c07e1fa64cf8d98dc98e6cf5e2ec88be260816e8e664cb) (ReplayFast.packedGroup 6 0x22a9f6992ec2d692e64cf0b5a765257c1fa07b812225763c77ae9f2a11c9fcd8c4c5428c463370078b062b88242941837e35285d18c4c71a1e961ef2e4a04184acaf22b88bda6058bd5812c9ee99b60233728a2622d997f05b830165dcc2e3099229642c2e21c8a58d641c67e1e958f741898ef8658dc9637c9123da58bb1c3a3e562dc6ea1e958971c98515623c7ca1f1894606c88f5622c7c21f18af22b88a16254886221981222f55887351a049620cdc229a587f35197b561ec2420c058778079f26329a02161bcd569b05867109837d618ca660c2585f9c89259605c95660a4fd765d98163f59d420f9997d616c7c21f18a1e21b58531c38de2612c9a60c8584715487b5610c36a9c384b29cc46b71ad8a6960ecc6e1ec57ef35b97ed60dd836243892247e5837487891647d582f243887e9968aa160ac7c21f1811e2878865608c90a96a50072879005605d97666d9d7a0f09e09600c42a8c457ff10aa7e95fbc27227957d31f491cd5f3c6529bc488b066888a23d57cb2518ab95ede4ce261504b24e904939dca6e39d57b3280a3c552dca2e86c549b31b87a53a8cea252698821259849526c4726164ea3625985211f987d31bc71a83c400f003802205f4a4f01f8a4b2d287f128dcc7631b8b11274cc0231045db2329615105c41652684c2602981e1228ea1105d49a130853614fa7fe14f853652684de2a28a8238e99062a08a8a14d853e105842a38e97b252684c228d89d2147a7be2a18a4e29294b663d8d7a64285a61b485d95ecc41614d853e9e698b952dd72a3149715526c9d26084a3727498229ee8a353a8d80a123847e5f44a372748a36130982128dca365f3980928de7be61b8a8a2a1971a2a0972615281ea5cb891e60a49d39ef97b22748a8a2a1971a2a097262938a3661b854a5cb891e60a81ea0c349d35ec98361baa7be2a18a4e2928a8e27484d613484be1b397ee622985e619870e623950234588ca62149d35ec86ea9ef8a4e2928a8e3a889d252d94be1b2a7fa61e49d31ba89d227586269fe86293a8d7b21baa7be2748a82275870e5f2a1ee189862a5a1862e526866a165968e5048d560948ea28cd80ce5ed96895f2c7121ba8a4e29294b61b384ca5f2961e15292f95f2c7122a1a7aa58557b360d86ea15097b25ff98029de97ca1c387124bd57cb1ba98029de854614d8a862a3980a13298de52594ca534981631487a261d97ca62d58172a18a8e532a7a653457ff5ec98365ff980312f98095ffc5421ba8a8a9de97fe4cd87064c557ff2a28a8e4b257b35ec8a4e29286ea1b384be87b85422a298424c587a261e57b32938a4a1ba86ce12f84ca87b854614d85422a1a12a1c4984660e9862558981660083d60ef83da5ec97fe9f6982d618cc524c357cb0f583be0f697ca618a7da63b612b2a18a8e84a98de532612b2a398de9ea94d1637d84661ed8161789801611c7a261058372938a4a1ba845a1b3981e611847e123848a5f4d7fe5f4a71e60d586f2a29351619ca862a3870e5408c52542585f2a18a8a5a496824c6854a9ea9689611c6ea27489d60ed853663794b55f3d7d2122981d5f0c23a00f4fbf01ea7f1273c3660d886d10d3c34e3ef443b27389d694244170ed843e10e841610898025ff97b260b834e0138b263efa12a0d257bb9f486c95edd7b6343987a61983c25f357b75ee984661783de5ed57bb61b97ba0f197c161bc3c20fd986da03c0ae04a67fb166a7f9635c83a4b658a3628986612598d5a02c5ae0c26807406878da00c36211a8afe00f585b11b98599ffe79a635988e11f98659feca4e28d83099fdc036007817d9fccb560df671f01ea71d9fbc15211a807a2b6837d637e3b6526d4b61999499176d8de17698a19efc76a9ef67eb2d0a7e701e837d9f8c4f21b467df0b4a34d9f6cb4210da7d701b837d9f4c4c21b445db2748a8a2758a8e17667cf23293412b0ccf22b067bf2a08a8a9ef43af2bc83ae00f67cb2de83b152dca8a2a394b69f2870a9e7e79e54467cb52d8a8a2a394be589a7c71c395f19f0c0ae0ec67bf38c98419eec79e61067b716586c99dec9d2275a77981ec8ca81e61ef2938a4a87b67b302480dd1b1cd621b167af84aa78d9eacc5260e67a7314990552dca8e52da7a31c086fe1bd94b952dca8a2a394b658286f253654b72a28a8e1bb86fa53d549b2a28a8e5268a8a2a394b6527870e56854b72a28a8e1bc86f652d470b1c4870a5376787025a7859e7c7065a445db1d984ce188456b1a985da15a439302583919e6ca8a2a08e359e5ccae9e4cb622e9678f026a785526d5725268702561678b026838d9e1cb6e0e3678305281d12f2c6662f2677f0268b6a0e3677b19886259ddd596564890e56367730e3a76f2e999a73ed8ed939dca1a2ad41730fa83f666940c701587de39d817102ec0c602e88f59dacb4e31067671cca4b99d8c7fa24588d59d7c5421e94c7331c973e24597755cdc92a5cd675b244891a5ce5737247892e5cd4c732438922))) (q (q (ReplayFast.packedGroup 6 0x9c86720c082ae0ad96032879601802d4ee58d4eaf090867e0c082ae9488eae09ca24e287a15e94996021cb8e2a1ed81e225aa93a5d6a91e1f4a009580c0661e98626078841a576c0ae04c4eaf090830219f82ae3ab8e2a1ed81e2a4b96625eaa24a418906627d8d462ec8fba25fa35a1f495daa1697593abc24219f82ae29fa94e3ab96625b282d236989f63519406408a35a576811a4e454078658bb227d8d4625f94063e854ef24887d28278a993abca02a5382420c0867e0ab8a9e3f0a0da3aba4ea4cba536079a526a4f4eafa549601186c61a4ef8eae53b94d189bcd569a654ef550866253b8e2a5538d56284a26e1ba87ad53bca122a78fc68b694ee369a196351a9593abd54296c93bd186c61a3ab86628e59391a5ec8fa240880625a4eaf51f96623ab97aaa5ccd9a351a46590cc22298a4eaf59886463578252284a976a5c96ca93a87063ab8fba88e8f02361a32690c85ea17c8d3e15883de171867a5766977088a175a5cc2e21c88db61b296621918c3e30b8d4672ca96f1679d1da5ae1d28f9696730ba051a58cc2e375482330ba021186c61a20869532808a9e9038d46a54461b186a95f198a395a56cc2e372461b2808a9e9038d46a54a95a38a861a4cb695b8b6932da54cfc68658fc229f82d23698fa6501c89a37248232808a9e3f18bb2a548822088a2b9208ca022a78fc2836a95693a8c3e3f28fba3f1a1963d7a5b25019422903a7ba35187229838c2e1f39456808a35a74789064f8a0ca208695730f830205e8176461918a30b9cce74886e238a96021c8a60e160803e903a7ba351a84a1f39636747890603da0ca21a69534a5a5b24c3694f1c882e236d86ce090867e94887a6132a54da52c0fe8e868ab287811e03fa8aa0ac69470b782da09080ee8a3a88a0d685bda50c9224d8693ba4fa59ea4e9769a4fd6a2a4ec92289163971c9a75d19bc66e8e569372418b8621a693328482a236380ce2e18451a4bd3a29bf930d501d47e523a6fe501692b8c5a23e9b169270e88451a48c54205f691f2489391899d046360419f2498b8e89989a20676877351a875a46c52a1e362e7094a2e5a45e526a3487e5a44cb8e2e492d99fcc6fa1bc96099e8e7a29fc94f5a43c782a42e2ea375619f285893686769071c0a14e28ba1ad81fc2560a6a07e3a48a2e874a1bda40c6da8bb62a30b486f28a868ff90f8a2e8d368fb1cfa22da3dcd7ea3cd046372627721f87fa89d68ef0d8a0e2054803da3acbba2f18dada39cc7e1d68515a38c9423208ab226d88fda37dd7e2639e65a36cd5e3559625a35c242a1668d309283016dfdb926dc847e6df665f2bd83622c0a65da33de7a35e9ecda32c7c625b89e5a31d05e115627f27da27d7cfe8c67cf8cf67d268c73428cfe7cd639f26fa39da30c582a2e5ae326b89ca0ac5a276b8897a68968bf2b68aea2f668bb099821da2dc9ae27282b5948c9ba94843af0eb83b1a2cc26e03268af2908a660c168ab84a8a1e047817a8e88ae62bd87f22f5a3a9a29c54a252a41da28c3660d786216f0def67c2897a6f0630f26da30d6f6dbda7f1897a7fe689f20280c984ac11e84a98599fcc6f29fc689b21c88662cf87f1a25c0a60198131a24c2de09086828a082ad85bc74e85ba2d2953688f1489565a22c2da0d985922c1a0a1a21c92a2449381a20cab62ac894e38b645328287d235180eb914883d039c0e600080e9360cd822658d91a1fcc82952687727da875a1ecd5e18ea831a1dcb8e1f4a27f89f8d91957c2d2957687309c811a19d82bd61fc9f661f63b71d68d6e09c86768ed686f1a0a505a1ac5d216f8d3a164511305f830506fc1be824510f443911200f686729f92f64c1930e99de5aa36982d221fa675a18c6f21be92f503fc26e03f82b1a17c2e287063f72868a6e2ac810603ba3f5a16c126954685709086820ad68531bda84f1b7a835860cd561c0a181a12ca022a68fc68658f5e35197b2088a02190ec93e90e6847320a08d89dcd5636a8c5289d68431b6852a1e0683f244a83b21f8c222e3a825a0dcd56351a181a0ce1ca98a682f28589362ac682b1f4a2e1899e2661f4a39a40868272828d461f4a53e3d888ada08cd461f4a1f2a07e36625f681b251a812a05c9b62ac681306c8c9223f67ff2518ab226d89be23d8a620cd67fb09f820a00f53d32e48b8e4f467f31bb86f653667d32f38122199845189ecd5689e66b3280a6b1999c15e99967bb27fa435961ca129614f0b2848f09908c262908419f27c819d0ebc35e0eb470b1bf870931cd73631c675b247a75905cc3f205c67ab300a769263c46e263640f27ba40d964c7469646327284a32590cca1290c48031ef88015f2ca6e5f267a7366a1cd857c66285762db1d1a2d90cec2820ce4fe72a28fe59e6ca7a3e1677b29ba0bd9d9cdaa1bda43d85ccd9a1c0a1719b9c8fe23e88129b96723154a6c338787a999bc5d216f8d3a352665b0bb8335264cdaa26465ab1b7a681728dca21db8772719650b7dd9aee) (ReplayFast.packedGroup 6 0x2f2cd861f5e92e40843731ef861a91187d618b865636888ea0dc866f3ff93990dcd1b246b957a1548bce1c98bca19b839a0dd8372040861600f857e28d850a9b2c15e14547d7195862e29f95fe1f582d2369a4d75018ea9911c7be51ed4ca4c247d755995fe9c8a4d659a47bf1ef8a02186947a91187d64ec89222a68fc63d7a19635188211f5e6caa63855a3578a028718a9a24887d654a69972b785919b2ce1e9b2a98f280a98e2a689224ac698f3f28fba81a8d3e8c98b861918d5e280a9964ac8b9a4a8644796ca446a6369ab85fa411a63e98ea69e24aa67d65e418698f9ee945d911ce1e911a6cb156a671911e5b2280a4929118a99924c9224a1644796ca5ba3f0a0da93aa98d51ec7be186947a96c9272156a4924f08d5e1f54bc33f9a6ca29788862f0a445a62c72282168a7160803d51ee99e351a5b2a62a9aea6a8a02a6c8a9a243826250a947a1c1a9a6190a8a604893e9a6ccfc23f1a1d2865a24a9049429a6bc55a92469a72058d5e2808a72361901e40890323be8bb288285ea17c8a9a2438e87261897e3e682061f680a22dc822e3a18801a62e5b28a98a3e2d98d46280a98a2a6890ea69a9ab8928d9aa4b9061a69e33a51e698b3f08fc63f2a1d22ec8fba892a35aa6293e9a68e0da974a9a5a67cd46a67a5b2280a9a2906a0da874a24aa69e4ea50a69a32808a9e3578a023f08fca8368fba361a35a18ba4ea9c893c9a67e5b2a66ca0296e8a9e3f0a1d2892929da65c55219ea579a64c39a142698f9ee9415a62c97e1f3a5bda61e96a41068cf50190628f9684724ea8459f4cf9225f66c3387a2ad979c72e9b0646f0e8a7d11efc7be18660e726ea0e590de46e05f6413369a41123ac2da15e47bf1ef88eaa4ea436198a5e6156a2c2978a8cd979cda24b26437280a43653065e3198a25d23ae93a23a565f865919123ac7be23a965e198a5e1597c7be23a965e15687b6387a5e5597c7be23aa5e2368965d979e7baa5496a9978e7baa5495f523aca0223a86628a9a5e62d9ca42387a5e123aca022d9855a23aa25e979e43658f4b675328b6543fce1e1c887ad2d9d3162808a9e3f28fba3f18e1e2d98d4635390fd1efe5e61ef69838f98d9aa5fe17e90468cf53da87f3518da61b8a165a16e8ce7b065e7198872690ec5461e962c31cba2c1904c6e2998565fa549335532c6621c582e215da2be1b085be0c493ff054986d368c72e387a5e51efcda21efa06d1f5ca023519192410904e8748fba8f98d861ba862e1e947bf243855a2808a9e3f18fca8658fba1f587be4ffa652387a6ca1ed8b86351862e36047d753287d65369193351a8591f5ce1e3f987b63518a3e298a49a74b47bf2808a9e3f1a1963f0a0da243855a094a4921ef8d565978d46a548c2e5828dca8a98a2e28f831e060a4391efc2522808a9e3f2881629c8f9e1ef8a022a78fc68658d4690387d6227a4124646653a4e940d924ce1e99c606f30ba84952dc67a1e94faf1cd87ad368e06e353a65238794b62d9c72292447d72808a9e3f28fba3f1a196351a40e3618d7e1f5889e1958b663728ba63678da23eb67231cda7218cec93aa1f606f2808a9e3f28fba3f18d4643fd0fe36154b74a9a9524bd50ff18ba19630b92a649e8dca1958d9a52d92ce4c586ea9c848eb38787221ea461b18688eaa56971e090a3a68ce90fe5878a022a68fca3ee8d468d6959aa35a06d8cec9225bba33a4d2695b090826a82ba2720c0a9570758066930693f2a6a1c73f296633eea32d43fe1b6598968923ac61a23a971e50f90fe96c961d61bc07a05f566328086ea1d7986e5cb50ff186828223a971e28082d60cea05a5cb86ea90b48eb1ca88ea43f947e598975a28486461ca9662802cd5ea0a5257355967143fca0290d872a43fa5b251550ff2808d4680248eb43f947e1ca9662357864690c872a5988d5e1918a12495925a0b5830a0c08a42351a2e281a87ce408a196a4f873a87188e9a4fd7aaa16cd9aa5648eb0b5873a887a6a20cf89be27789e209f814a385803e23aa8599fec2d69fea05943fcd4643f67fb0cf814a9fe685b019886543fca021ca8a9e3f18bb28ae8222a16827e09d8a022a78fca3ee8302a4fa95605d817a81a90fe440803da4fd30e81a9295a16cfca3ee8fc2874872a816a21e1baa3e659ca06a52364e721ba4e621a4ff70608901186c61a5c7950a38f8ff6587a85a5cba93b3518d9a2808a9e3f1a92f865a959a16e2aea164ff71868d465c78ff6280a06f53b96ed3fdcd463fd861a5c7950a0988a1e3578a0229c8a9e9038fc23f287ce3e68fba1fda35a35f959a2e1a06d3fdc61a50f861a542971e351a6c63f28fc296c961e3eea1d23fda92e5cb4ff72808d563fda3e6361968a1ba862e19585768339599a4be2daa16e9525a24eaf26ea491186c61a3ab9542280a92ea1694d235194ee5488a1e893692f28090328828a9a24895224b0a91f047a273090a271a16ca0235194ee8d69522a3594ad3e9c8923e9609f35b872e)) (q (ReplayFast.packedGroup 6 0x1e8879a9838a32357a93a369957a2e485267cd48c71da831a1548c222089076208876a0c6855230888c62f0cc3e25acd4674748c72088e2a231876a0c6855230883022f2a0a62f0a2a61c8a60e9ba87a6832a9b6132806695389ba93989692f0cbca34f8e2a4ee92928298bca34f8c2225a9cb26ec9cf60a49946019a296740885a2f098322a28d6e40f853604a6297308889251e932983dc066a6d496b25a9d02249935d4eecc221e993ba72c60a72d4a04b01f87f12f2cbcaa6748c71da831a1548c222088c3e748882238a8c3e1da831a1548c2281285d20c0a28a15381ea078a7ea837886a231604b38a8c3e0c0817a8a2854e07a81e28e088c682988697d8cda636696d94f8d3e255f8ffe57a460f184860e27958f71259ded2f0c5362f053bb1ba93ba1cb95463698dca410a0da9f7a4ea5005547507864657f547b36987aa95a53bb4ee8a2e0b48dcaa6196d14eed3ba4108dca3698d9a5b453bb836a1d28d3a3e6521507730f9d213d6d8f68f949b326c8a69368ca8a311815229a8db211a4bcb2b7a0f52f0c646195956528cd5fe55986e21499f01231cbde9d29d0d208c76a0c68c9a0dc8e2622588c627d8a6e389862e2ae89063518d5e36190223d7a19620848c71da831a32683723898a6e8a988961da831a326837229ba296389866273686e24bd489715187b51eaca7e957469b156869a357867ea1ba97e1ed86ea387947a0b48da61ea864227d8d462f247ab29f95e2a60a2491a6c55a19f87b6387a9a5166e8a28a3437318683721548bc228082221668d5e1a6a07e8aea62a3e0862e49ca1d2a5fa9c28fa8a311a6c22281f87aa4ea459b166869a1a8cd9a08897b261f889e903469b1a692ca9b092a51a6c55aa70a5e2536459b16688961a892aa3668a0229c82221a648973668a0229c82221a694b91a8ca020888662231a97d1a6e2ba81288963e0869aa5a459b16692ca36892a5166ca72088855a41d8e1e3d687b652e85b61668da6351a04a22586a27d850771ea94f52f0d3ba81f94ce0888bc29b0a9be5514bc308894ea1eacda6a6e45530dc861a1ea855293547bf2438a99154c2229948552a6682229948a02a7087be28ccd5e088a3fa98a945e18b86424fa812293f4553088a6522808d5e28c97b28aea62a243a4923e0864241d907a4a38552a688e1e2f04a33088a652280a9ae28c87bf1efa249994c2629b1864688fa6f1935c7aa0dc861a088a07e935a5ba521a24a947d0622eca44727da2b981fcd5e088864698a5cab1c4a07d1eac37218687aa9119caa49ea51e994a9c338787229c2651f29f82224fb82d236988972808895911c61a0dc87aa72aa51e911693ba3c8d85947c61aa4ea51da6dc15205f651f198a6c21c5a97e4a7644772a8222368a93a28c419b066a51d28cca0229f942a0b48da6225d7b28ae987e2258f8a28c4553156855249d5cab28082229b18fc62eca2b91eac37218687aa5009caa088a44650782e21c585761b29663365a9b91eac37218687aa96e837218687aa2848222a6d96624e6a9bf366a9bb30b987d598c55a97887a659a88c71ba88c51eac2225988e1e85d8736151862e1ea5663088a9ba4ca96621c39399598ca125988da60b48a7e5018eaa9f769bb0888a12a69a9b718b866298ca625a69ca7e9d7a3961ba95fe59a82d2369a8cda60d40641856635b488c78f987bf85ea2b90dcc61a1ef837223193ba59887d696e95451f5cd9a35187d681a566353a96625518e1e53a86e273656638cc966241948c70dc87be186a982231a5baa699485a6cc94a23e48c796ea972231a2a5a67cb4635248c728f8646284826229f8d5e30b8d46a0aa06a5d8901e408a0da3e68f5e8658dca8088a2e0c7a33a23197992f0cc7a2f0698f7a89e721259d65a60e982935d41e0b48da629fa4d693a6983a60a98ea5c96d1a63c736387a70a4ca6983191a5e72848d5e30b86e2532cd469a943731ef861a0dc94ce532871615da46f8afa2a5532c6624af94ea156a5e61e995461baa9810dcc7be0dc9402186866291b94ca1c5a97f15687a591bc662507a446521a5e61569291911cda61c3a97e8f95cab368948562ec2a220e9ca9595d69e2e695793d6c72e38787b10dcc7be18683723d64fa72e687d289f4f5b3d686628e58fa551ec66e5b44fa73e98ffe36893993e9d4ca4ca4f5b2848a7e58c930a156965618b867a51e956657f8b9a03482d2369a41241090524138f5a3ee8d8e268884a3e98845595c7b61e98e1e1ba966a19be99e8f9437328487be186837219ba95e29f947a57f82d2369a4124109052874965662e9669595d6563ea547b8a98b6659aa632498cd46911466f0c0817605e855a18b86561e987b61ba8e1e19b88ea897a46ea6aa3e657892664989479a4bc3a200f646f46c91ae55e947b91b803d19bd5662f3a5be048a8c50dcc7be186837251e930a198a92e19b9329a4bc72e3878d6e9798e127e084ca336a7237a0848e7e8565721e887e3f99655911cd9a) (ReplayFast.packedGroup 6 0x2c485ea2ef8f060888e9e9bc656b0dc9262586a5e65a182e247691d61ba87125c98db6983a16e1b3858626e89da35a84662c4a9762efd61a35791da4758a12912a2e2a0a80ce1f396ea21b8bbe2d0868a93d54cb30b94c9498c372284a56a8b69726355926195ac3725c3d6863ff972635b875a5c362d3382a2d2385570f0dc96863ff9726369a412414a56a5c3934595ac3725a182d229f8fa95c3c87a21f970e32481b2384a56a38f66bf3c88a2e30ba231395ce563b566ab1948a123558702997901e981665f836a1d2a3f66530e693dd5b4e6525a187025b466531bc870e5c966331be95fd95acc7aa6c58632909861957d43a1bc941d1a6c652a4043730dc869a29b8a1a8aa824219fa272a1782b68798302019826ea2285c616f835a2d5a0a22c18d49808cc228084b7f2df83b193fcae22bc8bd5939caf22c18d76a3264d70d7a65d620cb062bf87ca6204bd32b88af22f464af090830289c806619fa336a51609f090a86ea244af72b98af62f5444b2b98af60d7835a2f484491a6c37219f82421a687b60c0a272935876a939861a30f8c2293fa05292b896aa53a09ea1a64ff7e88d3e35e85d281184269fa64af30882420c0a27219f87b607887ae1baa4ad939c3721a6867e22564db27da4d990ec67e90e469b0dc867e1a6628b357a6251a6c372090a2720c0869a38aa94e827a28a019a4d6a1a842625a837ea6585c5935c1e2019802e05f496b1098fbd1a6c372090869a1c6896992bcf5a4e6579b8cd81768a3496ba5f89691a6ce1e3518372090830289c80661a6979a90e649329f82d236994055e6c17e30b86ea29f8f5a5b489f60b48da651e94061c9887e98c966a5e6826232081be1fd8e4d25ac2ae0c0a0f625a63fb047a6a98efc08a93e63132b68aea2f562c701da9b5217c85e2f762bb0b68591652c292652625f9cd85c17d8c7a61ed96731cd8e29598cada2b78dc157add9e7a0847e7e04c3b2b98b0230e53eb2b58d754f4c2fa29a4eb730084693abe06a3ada4e92f2ce221c88eae2ad4373351837128cc7b61e9872238a45ab1ed87a61cb8e29115c8528ef43731158a3216a8372308967116ad5ea29b83723088c9a0888bca8e0824a16a85b64f493ea0b8830e05b9f621ba87163d696617d8c7a61b08152a4853d3388a6221eb9fa281193d21cb8b8e2e4864655653eb30882227438b924fa987d57ac37230895ea59cd672747566327da2ba61f8f8e2ec8a263d9902222e88b61f4890692b966157ac3723268bca16e8c2220295ea3089cce701849671f480b19e880928cc4560dc8c2228c9d1e11596730dc95473268c3d4eec2e236d86cd28cca3211583723088c9a2f2a38216d93ba1cd84560dc8c2228c8c9a2f2a38216d93ba16a82229839f62507957a2e486567e653bb3268e2a1eba0461ba8b923d695e128cc4560dc8c223268a3219e84560dc8c2232682222f29672202872e1c895467e8879e4ee55475519f63369987d59cce2a74855ab9de894656a48e72398a69598d63e81a945d202c5361e94373351880a1da831a0dc966259c862e08886628c48e227d856731da831a0dc8e265988d4674b480b598876a0c6837220296723888d467d8cc3ea595673088880a8979f6261b96728c4625fa6f948d61bc7168b1a25d598c76a0c6837216d8bc216d85aa092822261b966159cc646a6f96718c4d25698a56631da831a0dc8a6e7d882e20c3a312a6d96621b463138c49f6330b9f6261f607726f89ba188a8a2a4b586f16d880b1da831a0dc8e262254103202810221b53cb02981293ebc60a9f69d0d3d6cd9a3d648231f4945d115c45630b88212f0ce223eb48c71829cb1208c8222f044572318a6e8a9882234f8bca0c282c6299845618b867a198a3824f28c2274887a21e68a6e8a987b2388986e2e49d0d61bd86e4fa99ff27da93961bcd5e355956d4f8cada2be8d494f2c62e29b93ca3888ab626ea6721e58e094f2c9f629f9f624958d865019021495cd5e49544572318a6e0c282da0c088222f2a2a611585368e08fbe99b85be4f88ada2b78592308a3964f295eb1e79d214f2c30229ba2a60db8c220c282de1eb8e224f295e94facda636695854f2c17e019860a4f28b9277783ee67f53cb4fa93ca1b8870e7ea55eb7dd9e7a11f9d994f8ca6e0c282da8a9a66e16f8ade16487260c08a6e8a988228e0830a0b782c62f287ae388986e4f88a7e05f8c2e019a3fa57aa076195870e50863fb7e69d9a0fd99cd61be66e2b78a6e0c282da8a985be8e58591182dbb20a49945115ca6e0c282da0c088228a987a61158fbe8fe44570b782da182986e01ea77a11563fb99b85be2b78726164586f61b860b99ba4f616f844a2b7860a16462972b6846981ddf62a3395eb523865657a4457115835a2d58d4a2bb8b0681da0a203c839e114445799ba4f61158ae22b9a6bd40fcada99b4a3330f9d1d25ae6ea8a948c72088c3e1da831a1548c22231896a19e89f634f8bca8e086621679d2218b8e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4a387d23518f6562ed3de30b8821609d72e0618a6e9ad89f662e929e4a187d2351870260958bb29ba6c1609e3e685e897d208c8221c08d9a8f9906286586e6374482327d88221b98d46a078dd55f3cd463d6572f06192825b6c18629ba77a50b96da50f8c222e3972ea06a83e50d572f9de942e28294463558d9a351a8f55b6c1869de942e28293de99494454c1cc9a5b6505f4c1a00a4d64f878f2a4493dace1a3d1c74e96d4e97285880624d8865397e90a1e4419f1f1a121061c19e0618d4609482e229b830a08897ce3a588bb865831f1b9a961067c18606788ba29ba18e285a77a0b8825229fa2da0c79349363cf5e865a4a10c7ca124be8d5e1918d46363831d22ec19e06188ba3d18c9a285a77a0b88a6e29f8e2e2ab890624d8d563e193423088d9a088a5823da4d8f241960922ec19e0618d8e195864618b8a160b882522848a6e29f88ba58795565898d46a6f894e2f382220c4853e90987f6218905e82985d122eca6e18ba77a3d185760b8a9be088831222e85bd363c19e061825229f8d8ea368e5e285825229f8d46366831e919894e5874e5f285972e2538d460c74d8f2858a6e9de8f46363894e4d24d8f35582522848a7e0c78d3e60982229bc8e923a58e5e3e68bb240d87f6260a36a363582715d82e20c485ce22ec07a22e431f284831d3d1e77a4d4431f0c78d861fd8f4522ec73e90d419f609818606788b9582cc22351a626361a93a08890220c48f5e05ba541067cdb68b682e229b8a82a45830a0888c2a0678646582960d067ca12067a28a583419f30a8a1229b819d609c18622ea2da60998ba19192f962ec18622ea2da609933a284a00a4be582728493de5bb961e3578646a0a4f873e19351582ca1224987d290098268b548bb22e81854c9c6660e6a8f922ec2e229b830a088830e05b932635188b94c9e9be5bd48bb4c98a2630b87d2911a3fe22e53272848c2e5ed508f355a9053e5c9362018a16973a19d307cb4a2cd88610c7ca12361902240c8bb23a7897e8dc82a1061c31e3e58186307960a3518652a4098ba308932685d8652a4082524b4908ea188bbd85dc52e2e4900e9615327244932562ec652a40932d582cc1e0618652a408d469de960a5b6cc2230f96c31b99ccd582ca125a896c21f48f67242887e25f88af3e38f6630b88ad307cc1e9de8a1624d8652a408a123518c929528a5e42592f691280ce8db509735b875a3854c1f0618652a408c1e3ec508f1998c3e72c4fb34c7a8764cb4c1f29ba819061ca6e4f7a18e9ad81852e2cd6e1d6a5c1061c652a4082522849096423931e4c98d4685d87d2242a82a1fe887e089822a25fa27e3568d523e38f8a2e28f6691388ae061818a3078fb13e5e6aa194a9023e596daa1d98b93e5d60a194a9025aa8f96256a6bd62ed6aa582e77a9af4f973518652a40825228487d2a0a897e89f8d5e3e58b9a5828e5e561866662e66c306ca8e19afc652a40a6aa4cd6633386a5c159acc82348431f59aa5e698c931a29ba18e09482d24d28d469248c223aa947a0c7887a21f8182822934198ce6324c6568b369968a3518f823e287aa413887e3729342308934a9adce1a98b6633284a4124148f925a2d33a351a28559ae77a98c93de59a967a5a2a49f35187d2249a7523d8cf62413a49d59acc2e1b8966998ce77a284a6325a4967a994cd4646487d2a0766330948a128eca4125bd905235187d29f465e7094931a8ec935195ac87e51e655f251a6b5863ce1a3cc60eb060a0895c4cdd64138fba364971221f947a5a28b8e59e57135c48b8e5b960d311b9dbd59ad3de95c547f2568e2d4f7ce1a89a409f02782ca0b3800a3a2822d19bd3de0dc866e50e86e630b947e500863a1be82622ef547f15da2da5218d561c08d9a3d6a1ae51f8d3e18b85c5578cd5e18e8d85507d40218e8ea6507547f088a446351a18d4f7c66e0dc943a507a55e57886da0b48da69049042415a0da3be8f123cb86ae1aa845a15893de5008d5e18e826217ca8421e0832e0e0947e147818231f850d4f7c75a4f7862e193a65218553df1d686daa10878251f851e1488c7ea6493dd578c66e507837250e9486a6aa76546bc6523eea23a3c0a32681a97ce84c85ea17c8d2e08191ad3b2c34e0258ec9532c6f298c51af15ca0ea0d3466f284866e19491ae57883721bc87021be95fe59aa16e35386e653251af46b866e19495e30948bbd46bc66e1c086ea194837246b82e215da2da1b28e321b98d967e08c2e374866641595e23cb96d3148879146bc6f21ba865209496d246c91ae1b98d6e30ba2d23658dd241490563a78f2e84c8792033851e148852a55e96ca199839aa3a84515c3c5d22d1a66d498cd463734bbf1b98bbd3c1cf2228ba2312efc7869afa14d19bc3722ef86465868656565862e3c185768b69726834866d3c1c3722ef86465c396192efc2520dc9262586a5e65a1a56a2efa9725c94bbf0b8961a35791da4758db61d3a16e98386ce26e89da3598d6a1588466) (ReplayFast.packedGroup 6 0xc9818a2868a6e2ac8e760dc8be2233a2aaa178e2ea36895a3d88d924c68daa378a4924184f632569351364c7129f148cf2f883260628a1a29b8ab239d837251f8d922f8818a0c9a2aa0dc831a29ba85e1d98a1a2ac8e762338e2e3428d1618b87027389ca235ea181233cd923d88be206283268aa837229b8a1a2ac8e7638b89f629f89423e3905e351a55a366a27a233a4213e3cd5627da82a4bf4d933d88be206283268aa83720c68a6ea178766090a7f23e38d9218b864e18e82ae58f956e04487d21f99cdd3e3ca6e2868ab251f8e75364cbe206283268aa8f6227d93163578d913d8c3260628a6e2f88a1a0dca8813a1c7d23a14d93a0a93692f8c3260628a1a29b8ab239d83723868d92090a2aa3d8862e0ab8f8e254a86e0418c3e2f887e63e98c2a3ec87d22e3a00d3ecd60e19095893e9d61e19095993e3cf620c9818a29ba85e8aa8d9239d8e1a27d83724d292fa4c68d46308864240396893d8c3260628a6ea17a2aa0908d9239d8e1a2868ab224183723e38952251a86e3d88d4630a89f63d9967a1b897113d8cd463d84f8f27d934a4be931a3518c223578da6a4e4f635bb8fa65664d933518f62062832639d8e1a2868a6e2ac89063e38f66090a85e364862e18e82ae3ec916a45ba3f64bf4fb382fa82ea194d930c9818a29ba85e0908a1a2ac89063e38f663d889f63ec8c2236490261a0a546a1b82ae4bf90aa4298112828a8793ecc3260628a6ea1782422868ab22418f8e3d88e7638689f682fa82ea198d5e36190223d7a1968084f8f3d8818a0c98e7638682423e3862e18e82ae4c3918a461a3f53e3c3260628a6ea1782423d88e7638689f64128fb2a1b8f8e3e9a82255f4f8f58d95b25a886fa3e34fb327d9362a088fb1412ca6ea17a0bea35930ea18932e4ba8f8f0988f8d409c3260628a1a29b8ab24b6957662e95a9364c52e2e48d91403ca6ea17a8d6a0b957295a95913d9c7d22e38f653fdca6ea174f63062a2aa0c94e8727d897d364d00e36448471cf839a14f851517ac2428a6432f83682620b487061ea832e21e8ff5097cd6e1d1a54d062c372097934627d8d4617a92e6193818a3d89309062c372097934617a92e61938d460c9818a8bc89124ca45eb0978d4627d83262118a1e20583724d1818a0a38a7e049a3b64c28d5e18e86fa0988d868b8901e40887ce3be8f9a2ec85f217a87f6219886e2f389662308e853e3cd5e19386de87c904241390563be8fba3cb85f236083d21e047e32d287e13d9ca0a5cb4847097935e0dc934621192e61938d463e94847097935e28283724d1818a0c9a3b65159309097c326062825e2118f6618b824294d4f670c982420c9a86e84a8f6628780fe04782e236d8302273a3a13d9cd4627d8326287811e0ac82728c394ca3d98d5e8b88d861f390222198f5e865a492241895680896c93d9d5fea2386de30ba90d211c18a0978326211862e18e864e39082429414e4327d95ae559a8228bc9579211c3260908d4627d8326211a86e8b68e4258c8f631b98c2e357a6a5390e82a1f48d5e89f8b9a55948470c9a86e211969e56b86f21b78c2e148a90d211c7d2a08965689f47ff1f49fc1097c3260dc91d64768242a1b959609782425ba89f62e68d461f4897e83aa27e3e389a218b8f5621180ce0ab466f851a841062c18a19b8e424e6939235187fd390c3265c9866e8b58242062a8d6a2a83011ffcc223d8466f0dc832647591da4d1866e09096ea097ca1e04780fe8e88301062c3720c9828e29f97268a2a2d6287a17642d90ba4e68d563668f6627d8d46418906641a906e3d88bb25018fba3dea15a25f89860b282ce35f87ce017889e08b8b863a0904a390938209787fe062902585dc242287811e255a30e401886601fa1758b5e00a5d8628b47591da4d196ea0478a1e09080fe8e8a177152a3f95c9c37238c83265c9866d848c6e6998572720587d2a4586e67f1466f4d197263558242a1b959635187d22e6a0e90c9c3720c9866d83ac9f69584aaf28589362ab60a735b875a98c572f25f8f8e2ec8f56408a2f5582cb9236049131b786f287ca2ea1e14823305888d0c9c8229de972e0618a6e27d8d460c9928e8299296308891262e8f6249f929e0b8a2da5829279829e77a29ba18e4a7a00b1c086e6a0d432706188229de8d4627d8a165cb8a6e24d8aae802a6b64a58c220c9927e8b6927a357863aa4e8d8628b901e836a0650c9cd460b486f2924947a3aa887a83a8325802cd4627d8e2e4a78d563d990624198bb23ee897e35f87ce2e1904962ecc2295a560b357863a5825457357863aa0a4f671c0a3e53d8c7023d648235cb818629b94563088f623d998ba5138d4621f947a50582e2a1e88228b693f562ec9f63088b8e24987d2351a82694f8a261b9a3d13d8c9f64a187d23518b8e249a53e3d84f673d98a6e5f2a81a38b58274138fba410a0da35f89a686454573d9972e061945628287d2351897e3e2904e0c74f675cb818660989f662e9286)) (q (ReplayFast.packedGroup 6 0x88901e241a2a68748a3e290a24a51c8b661c8946a95386ce24784fa23d94613cdc09e5a288822348a2227a831a0629712356cd464fc8d5e98aa2e2412a72a088889e243861a8a9a93a50d8a3e3668fe651148d32349466354cd4650693fa3698d5e313c6e28b248d328889ea5c948835a28a2227a89be26e809e72682e257f88825bf9646488922662e8d46088a06a8a983024078a4205e8176874a24a5e18722983a54e1b3858213e84ee00f80f6a27488309488169b1a92a3f08fca3db8fba88e82a2033804a351a5b29038d86360917245d87ce2c887de2688d5a3548b8621a8f36241895624f8ad2592964231388822345cdf96c961156cc25256c5c9b5a295fe5cb983d62ee66a591583f59196b23698d461b8a35681a572f9b18fc6865972e36986e2498572f96c95f95a2c9ea027968a5cba2da857944650e94323558d9a35198278b8904a227a9395cbd68a027958a5a28a2227a809e5c9c31a062947a5c4c5525bbc92a308a84951ec18a5048d4692490223f18d862a88d5624a890e511861a50d8c2e3f9887a51e568b27a809e5a2a2da85796a25c296fe3558d46855a6c55a8c576062a92a0888be32f8a2a55a2c09e57f9657a5796fea1f967d58dcd4685955ff0948a2227a818a56ce6c63f28fba88e82a20339593351a40e81b8d821f3a935562e95e50c55878dd86ad515c66655d541f9049679065c1fa0808196029803d503c9f698153ef282a829417c9f635195e2415d04687c4f27282a5113bdc9f6351a3593bccd465784e5b1de9cd90bcc2f2a304e4304482460ab491328fa0890cac39aa39409f1da832a0278dda50a4567351a1f1027c91239685660a3832a02783265914913396832a24483265e1491315982421598e5a0ca89121938f8628785d68ed8e425704913159a2f2396832a35189125214e5b159832a1da8e5a50a82423bc832a1da8ef63bc8a022a793ee3f24ef718ba52285b4ef351582423bc864e18e9552a1b92f53bcc6e62808a9e3f68f2e0ca876a23387861ba8d4661890568b44e5b159832a1da85d65158f268bc857638c9c9a0a38e5a0909bb5396cef20818ef6396822e017a40d3c9d4561598a023c9a24e3518a1e5aa94ee5af4f27090832a1da9862378cd6e1d6a2d1159c5660ca8de23c9809e5004f270c99646284865235186e64174de3159941e378809e5034de35078a022a78fca3ee8de2159958a5328f2690393c61f395929ee93f696f9279532c6e6233541f378832a1da941e50ace32429541f2808a9e3f286524fbcfba3c9c32a1daa16e353a605378c5660ca93ee507832a5328652a4095fe1b987863788f254fbd42a02794564fb542b1b99429378c252378542b2808a9e194a9023f1a19623395fa30b8d463754567562832a1da85661948a12a40942a56c8a9e3f68f2e58d8e3272e866656186e65b456371948a122a78fca88e96368c555b350a8652a40832a521c3265ac542b0ca95b24294567562832a15994862808a9e5158fc650a8bb29119637088986240954572808a9e3f68f2e3f1a1963f08f120b486f21b79455521c3265194567175958a0ca868e15d96368ab9c9a5218a022a78fc62eca40e911805e15956370ca95b31da8e3256bcdb640955ab14a8789564c09e4fe558b1da832a38f90a71b99cd92f8c73e8af432b0ca8be2286828e2a4809e8aa958a351a1f22449042414862e8368f9286490a6911558b0c995f9515cda61ab878a42ec47a374432b3fd8be1027cd4627d8a7e357863a1be8262578a2e298a901e1ee805e8368efa3e6a0660caa6f602745670818566842822d42dc52214a92e940dc7ce2e1a27d3e1c66a8584be38028be13acc3264a24be32f88f8e51c8652a4094065af4e070888c6729ba2a52f8e7be3e38eb2386a67e60f8a6e4f7a6b62ad89ba2f88c6651589f629f90b6094a90257e8f865a54c6736d82e2381830e29a8c66053888d2f8e2da2f8865250686f242e4be32f8a9024c84eb33e38eb240d945718e86524fe503729f90b60948a12a40940657ea44a8f29035501ca6e0b8a9760c250b729b93fa2f88d5e0b8a8313accf8e8b68eb2194946a50686de36994065128a0a2e38d4642d4eb38b68f8e2f8a9025ad8d463ac903751596953accb8e36090363cb86e614a87912f8d41a0b486f21b78be28538f263ee8d463ec43233ac832155fe6b631e894228f8a4223c89da381557b242a25155dc39a35b875a189484b2808a9d0afcd461fe8a0a55d8d8218b82b60af8222033a446862884955dca0a408902e2ec8f56911a31e08880ce0ac547f8d28d81515e77a4c853834e0973e2e695c5501e77a4a253832e48b8e56951d71d3a60d46bc6528bb50bb1d69ced42dd82637350a7093a341397c6e6309852a397505f1be95e28308785415cd4e35b95fe280a699412ca0298e502731f9095403e30640d4fb3266a4853e9cc924254f8f2a483253d8cc922584de335786fa46b4be31bca2b5233ca0218ea6150dccc7a0974327) (ReplayFast.packedGroup 6 0xb889cd51ec48670f54672439d09511dc120ee9c2d500c63a19494010e8c3a2032541f38e9cd9506c6da56a478b4058789501c9b623d4e5b3969c893b6cf1a3b653fb1fea7563f08f6e93b53f30c995c10bcc2360bc4ebf3af83494f5c1ee080818224188d5488c7029fc51f30f3a78545dc52e2e4947d40dc76e1dd9c69401c17aa344f5b7289cbd3bfc47e7174c4f1368e151fdc242a1b42bf06ca50d041ca4238240bb02e809e29f8106313943235189f69de96e236397022e382be58482623578d7e407a1d23e6a24a1fd87fa5c296fa251a8110afd7022e38a1a09ca3ce286890625182be5be4d8f286895a8f348431fe890a2104c4f3e3810521cc74e82148271188519156ce3272e418b3668d56a3d40bb041818a02e828e027855a35196da9de96e230f8b8e3099d0e9169d1d166c6e215ecc26733455b0c99701067ca121918d5e9a2418b06280ba027819e1918326584419f041809e15e819d062c106027818a067d3de156418b02e81060a3809e3ff819e15e86560c9818915ec09e0a381063ff9406067455b0619709067d6da59f418b4c9958d02eca9202e410716680ba062819e20992264888242a1ba272156987a570810603b979a07896b21b8a0a215ea8ba1e982d2369964615886ea35782621908efd209c59a19f819d166c09e02e818a5bf41a7209903102ec19e09080ba069819e0b8a2a629089ce156c30219fa2720bc9799069c0ba067a91e02e819e35181a619fa2720c081e27d841a728088722a68fc23f2a1d23ee855a280867ea1ba3360c0a97e1ed81761ba8e1e069a3e616695ce8d6965121cc906156867ea1ba2728cda97e1ed830207586ea3878176166887224581a692b830a28fa41659095be5df96ae35786423668c4d069c8ea069487389c80ee041830219fa33647c95a65d19696828979a3558d9a1b8857a8b2864258a459b89c80ee041830219fa33628094ee30b8f5a48696aa56ea0a25e6a49215e90228d6963d069c66a09c82ae948859902ec19e21c82e2280809e29f8242a1ba2a60bc8a3e2908302273817a05d8d462f880ba58491ce5638d5e09886428d6a28e8e7904a8b8901e0ac8f9a287881a5b840bb05d817a28094ee81b890624380ba401a8a902ed6e6471803e8a381a620480baa2c4be30908be121cc19e0278a02090a86e351887247291ce59f958e36986e23739052413a20a3ee8a9a8d68906584866a89388ea94d82ae26d96e28a3891622296f921ccd460908a0230b94eea54a84a59e8906287811e94da30e219887218b9035154ca020c68552308892a2a68d8e3f14d53947a3e5220d052209e20a2124717298830d1a8c6e2374419f0278a7e067862e2208d5227d86a251994321c58d464fe8d5e19093d61538a321e9a9c245c86ea51c944a366a55a416881a209a0e91a8c09e0c6818a5c4818a35489f6220819e18b809e35194ee50b86a23f793ce45c96ee18651730488bce96f8556a3146a3027a2da2f886a25114d53027819e2208d5250c862e45ca75e1cd941a4fe94723698d461b8a24a97f906145cc09e0678882354917650c4d53220809e0c6818a5c4818aa549411220c19e18b86461958d5222091721c59646557a6c61538fc228c87a6a7086ea997965145cc09e5bf96129b18fc62ec9171220cd52067809e0c6818a5c4818a9b18fc62ec8656191809e45c95569eea446903960e0a487ce22051732f88d5b088a4452f8c5762f84d5306786463548d5a45c964645dc62e8e55173191862e9b18fc2836a39645ca7de57e51731baa75d356c09e35696fd43bc2220c04d5b9b18fc6865809e3519171354c19e027831a0629712062a6c63f18bb2195809e924a40e9eea44655c87ce59e8292220e5be0488e3e653419f0278a7e220819e35489f6356946643b943243c871635193fa357826298aa2e2361904a08887ce40789060c0a1d23e6817a05da24a1fd881a51c944a1c8886698380f6a294d5b354819e027831a062971227d8d4653b942e356a2da5118f373558d9a6094d530678f36519819e3cd8d52027819e5628f37067809e0c6818a5c48f3516ac66216a4f370628a0251e8d4653b942d067c8820278f3645d93f20678d461c5964662ea06a088901e8a9a1d289297862d987225e08c3e9838c26a5ba75d1c5e2da1c58662a5f8e2a1eb419f0b88a12094a6c6a4a8fca0888fba88ea2a60c082a2290817a05d80ce273941e351a5b29038d8636087ce20d8d562e1962a594886e1c8819e160a60d507c5761c5a2bd4fcca125bfa6c63519cde3f2a2da3eea59a5c251773cd809e0c691761548c9a3088c3e7489cb2733879a38a87a29839c7e16584967015177284818a02791769eea5b256c960d45dca125a84f373cd917660f8f365cb9177027965545cd67e36986e23734f372848252027831a062a6c63f18fca8658fba88e82a20339712564a7ba50748d32439681220c09e26d89ba27a968a22088d20b88f364fe946650c8d5e351a62a361904a))) (q (q (ReplayFast.packedGroup 6 0x7d19bc67cd9ede7bb820635e85de15b4e0308b80b12bdd2ae0c9933d08bc24295440b3090830202c824228682b239d8a8a08b8df62bd835a01e8ec28934af72a280b20909ae229b8e7608b8df6053a2aaa178a1a0ac8e0209ba30e08d8e1a9448af613c830a298890252c97ee258817aa0057ef28682b209ba3aa616807ea3b54b38e085ce11a8afa1644af72a280b20909ae229b8e7608b8df6053a2aa28682b209a8e0209b8236386a51252c8af62f7a7ca24d81d21434af7944a2aa02c8a1a08d82420ac826e39d822e3808e2229ba85e09a8a8a6b88df605394b20ab862e0938e1a2bd8962074a3aa616807e30154b3077817a0ebc3ae1434af72a4893630f94b22bd8dfb37ea0b552cd7ee8a894b15fbcfd60ec8aee16497ed8a8d59e8a895815fbcfd60ec8ad62bb8d4a1734af775ea4fe7cd48e32a28df205388e229a422f02c8a1a090a30e94a82368aa8a6ea178e76386a5120c28a66385822e01f807a05e8af621b8f612bde3822dd85cea658bd508bc0b20908a6e0c28a660b78a1a0ac826e8aa8e763868a8a8a38af608b8d3e173835a8e78ec32b8837d08be2aa28682420ac826e29b830a8a382ae0a39c626ea9c7a721993608185b2012822e6fa8e8a0fd8ec28fe4f433d08e7203641172a297ed02ce5560888a6e0c282de95582220c080b2045a77a05f511b0b5911e446a0a1956cb964d9538309b903937ec3264e040b395582220c0a51239d8a1a01981e6894813209b80b202b8a8a6038dfa27965570909ba993fc4867984dfb37f8dfa1454c0739d8a8a955a24e3808c052bde4fe2bda24d955c26609ba24ea3b835e141624f29b826e239a0e1301c35e0d8850d239c26656448e330188e222343330cc88e575bca1aa1c5d570768335263dd56362898e7945d5775b9db211e9d55580c27219fa24e89c987a26e960183edffa35e9fe531ac3ee0f59d39197cc6a952456f197a0fa15b6543090979994fe556414653b389a67d94dc8821a8621f092a7f91cec73a387a5c2278a21d90bc9fe248a412825e0962a663f7280a42d86acd9a86a501b281901a8fd652f93a8da61b7a0da884651f1d8a3a5944ca1a8f3650f280a40a9d964ef1d0a3a58edc7568ed466f19ba33186ac63686a62d77fc9dbe1219ea1818e5a63854deb1c08dea8cf5ca327289ae81850372438a9a8b58fc13d6cf5a728903672764e31c6846992bc89e20c87dd928ca1a2af493332888ca24c4eff7048efe73664877109cbe1a486a670f647f733847e714644f1249c3d710c6921a79c41030cf0e0ec80c2279644b12c9c7d90de7ae0d24023008801204c6427232936d906c0220048129698e70e9cc84ba1239a61900c97a77d5bdf01680626f748572158bdd15bcd2e15b4edf0638e7a3b763fb2c983490e4c5de0e463f718da2b18f4c63699363cb389a62d0b9c2e60cd63b70a081ce0d062d3251a2d18e8c7568e96397081822d8ddc3c20f99e118dcd9ea20d9fc5006c032006817d8bbc8862405c0f280a6352b3dc0e8bb43933b48eea0e48ace15b4a972808b8e2a5a15235f636f2c8834e1f78f3a3b3636b2cc8ebd855dbf211b9c3d699e156699635b9b28469820c2ee36da082886634b30484698d0ca8e0b599f98caca022a648db3dba1d22366307284865236162f70b5a6da93083358bcc0ae10381358bbdbea6fb83fe70062eb0b5833d855e1568ba84961269b1d8bae1566b684ae9d3615712c84b61279acd699e2ea8559a6612ea74d855c4a685562eb75f9a7e1289db1703dc0e0fa83e272b5c0f71e83f27195ba37039ba225e9bf917ccd6217c62d729da52d268c76a02e48df35b8e15236c8de23689a291f62d306ba7fe28f8a4623da2b727783358acc6ee8ad629b3149d195e6d79a171629338887ad8a3c2e2a225223488a7a182fc73682f628b27b898589fc9ee25f625b27ca645894c1d6a2540ff28780fd0a7ca0e0a7623f095a3c986ec9f6912618b29ea559860e4e238461775c98a99614c2d2874a0da36a9851859c7023148de9858e7e21b2615b090a6f9853e1a6853584b1d3a54d37ae0da8748de637a8a2e612615712a9a6d853cfc22a8614788f8295374cd9a37455ab1b995a983aca0618da61582fce1e977606f281a5d1808e53a41b5cdf0499cdd803c4967765fc3280a65e906478f148878d7d8c6820498bce737ca1e8ea82b918ac9be18a5cbb365a121726c6e67fc5c2f30b88b567ec96e97258bb1229e7160fc6e6373582719396095e6e5c616f572f7fb9e9e11e9f095c9cfc686586a15c4d01aa4656ef36996db2a7a09637446a33698c261a856b31b9a1655abcbce21856a39c89f815a5df827e884b2767568b2e987de59ecf3a3fb48eb08e88e9595cd4635f564735b839a1459643999850957fca8620395c32c4a0aa86e4bb72ed8869162c58a08755bf67e9dd20f09e3556ec53a8ac55b38a48985390c6823905593272826e896558b19a82420ab55732e4a32908dc26608d82b14f5c16e4f549cf) (ReplayFast.packedGroup 6 0x70c84a670f402351e9be601b8c1a109832e078802205f42a702a82a604a561f0f18b6a026a7710cbc32e6919a3a1239a5556fdbe6701848e6fc559325e9cf9545e47e51ec4b251e43af2da83ad534c06e61954b352c9be612b9c3d52cc48a1209bf12ead9a62ea547f743883673d53d7747a516743432f0cb9c521229ccd0cbc4ba913414f053832e46184a2477c47670f5187691847268e432f053832e70c50332be8c410cbda3e1229c69053c14e40c832e11ca15540cc14e70c9be61259c3d053cea601e8b4e05390321fc9c4540ccea62d390324f88c4140cc14e01e817e3a99c5a601980a05582de2d38c422fe8a6a0bf897a6e9414f01e817e3a98b4e40c82fe4618472604980e05351872d3981a607814f843814d40ccea62d38c424f8807a93e903271c8472730503340c9baa25e9c8540cc4723ecdbae25e9cd53a9cea63ec9c5211c9ccd3ecc4a611e9c3d3a9dc3271f848e71a4e9f3a7947227d8d463a997868178fc63f2a1963eea1f257896be594a4ee02795353a9ce9e51c809e54d8a1a0908ff63a9a1693a7c76a1948a12351809e54d90325af8ea687c91de414904e5e18e9e3e48fba461897e3ec8d825d1883684c50335c293d651c8a12194a1b65948d46357a06a9899032088a20a319884a5e153d793b8ff65949786069cd5e18e81a6503530f82ea37d477ca925e4970a19485593a9d6be18b91de5e1930e54da9023a9947219a9651477c6de369a05e4778fc54c3c62e4c3a262594530f36986de8ac8f22477e1963738d465e4518b27d8d468aca0c25785187285a4b6458ce2e868499f2858936976a5490c1d0623aa8daa267a19104be45e04b80660c1511b06aa4a508dc70208d51131c098521b7a33d22cc7fa21f93d622c4a272808916289a7623db8fc22a64a272808d56289905942dc26a3024f6718ea2b13b0ca8e895a4e5390c9f63518d568e24dff351a40537ce68e8604c4f2828d46959477f1dfa14a8814c0b06aa0ad301e05a136a0ad2e8c26a82b84da8e946d71b5961e1b9964a30f8c2e733488f302888d2a2c7d230b9cf5238ce760048e2d1b5c6d61da966e18696491b5d66e2a4844a534832659245cb0b4a1b1112d30e1cc9186462900606444430d9835e185443f0bb8db61d486cd0dac36a74f83de56f436b0da83f656f43af0e399a62e843337aa8836666432f70c9c6a11f9be90cac7620738e162978a6624089de0d1423736686e68a7a43d06ee51a13ca6a103fc39a0ca8c7e590401303f8e763868e22004823628683ad03fc236049a51e4b18e763868e2200480fe08d8126944a2aa29b89dea1793324e7937a4c481ba96a89624108c920cb42670d983621b54127049823603f801239d8e22386a51e027a2aa29ba85e14781ba35194e654b94c654586ee1b7863a2e3947d049e5120cc893639d8a920c9823603f80122418e1a2868a6e8aa8242049a51e099863a10f83b6a158e4208b841a109868227789e230f8c2e3249d9a7889bce7e69f9e06f8b26016a4364449b8a2998c4d10fc2360048e763888e1a15743afa15855d0ccce763868e22004823694481ba258426753094d23518f6508de51208d801103fc01294480fe08dc1ea61e40ff03f82428aa801239d8e22386855e1a0a8d608b841a04982360d98ae62c091c2477916230d8b8e3099f5e7e685de79042370048e763888e1a1578a1aa15826627782429518e42a35a51e03fa5122a4896232481be00f911e0c991cd03fe2aa29b801239d8e223868a1a94491e606e9622a17968e5c1896203f950e157a412324a85641089de0cb41bba35855d049cbde10f84420ab40ff2a282d68e9826a0cd81ba37f8df60cc81c6a32897608c803e0c180660ac40fb02792a502cd1320279269004c0b239d8e223868a1a29b8a8a09080120c1a8ae0b580fa03f81261a0a8d6390a546112a0a214a90c503fc242a1b852a14895e602794ad03ec2422a480faa1b80fe149970254283265ca40ff238949d03ec24228680fa1a0a8d6a158e4211290a2893401309080b239d8e223868a1a944801203fa54609b82b2079a25282b80fa049cec242d92a1004ca1a39da51229b8e1a38880b200482428aaa85e04981dea1b81e605e82b208da802172852a3018df20eb4c0702c8e7638685224558c05172ce763868242049a86e05e8e2202c8a92879911a23880ba1499729049ca1a39da51229b8e1a38880b200482428aaa85e1728682a35a856390844a099812600f50b714a809e5794ec314b8e034e7809e4b048e35678326563401305d8012a3585cb42d80fb4b580331499349004c14a05d82de00d803200b80120908a8a25885ca8248df2238959203e9ae1172c242277a30e03ee85600840b339d8e1a2868a6e94480b203e82421a0a86ea35a856390a8b6277896282788e2444814a82441272c18113164979903ec0b239d8e1a380812604480fa0ed8a6e0a3a2aa09086820c1844a8a3a0e22b88b062bf8bd23528c36172840e65d9e0e)) (q (ReplayFast.packedGroup 6 0x2c18ae224297d23528d46801525347891ce1f0a5be90b91c5264d1ea49491661918256357899228490a21b18a7651591c61fea689515cc9a47a86c662291da2479c0d494d0a247aa256492499332690a247a86c61f08b862e391c66228122476a3aa24791ce21f899247b924e5159165493e1c62a8524b02e911d490cdce865a351487c7c21f18a1625396ad04fc13e868444b1ca844947ec9ee53b51d372f9c4272451ab247a17545fd842698512b0ec851943de0228cc478318c852e1e050bb3708a6e8d04de71bd8de5415d0ba1ab4dff1bd8fa20c14de736a8c523794a33431a5aa42b46c7493905649486c643d8a32474865247e912a37f91aa883918a45f4dff41592524538dfd47ec6c643d8a324748652415925237fa90246a914f36d90ff2a08a6e0b899f9415c6c643d8a3247490fe4138fba41550ff28c91d21b9a13a351924d42cc7d267d50574938652355940d37fcdfe49486c643d8a324749242415912a1c09fc2493505728c91d237f92521b190f64908a062a78fc2874a7a645f924e94391aa8b781aa42c4dff1b190f628c91d249392422818a9e3f1a19637f856646a4dff1b190f696ca2da45f4bd70b887651b1cbd64908a6e43f917e415912a37f92521b1a85e46a50ff2f5a2aa490505737f8bd64908ec3286826a3b04f375038d464154f1b865a1f137fcbd600492412f5d24e28c91d2351809e44aa3a61ba8bd68fd92512f5ca32474809e44a875288391aa45f86de3698d5e18ea2c92d9ca020888dfd28cd24e60292423c68a3218b867a351914e2d982228a2a6b298a8bb24948d4e408872236d8e0a3608e1e2e492492d9ca3218b867a453924e3518b062b88d4a60292423c682e22bf8af20c2921e3cd92522d9924a30c8bd6308a1ed3cdcd462808f3528cd80a490924e3c687c22c18ae247e8d4a28c8d4643f9f8e4948d9a355921e5fb940d47ed80a490924e2808d4660a82220c0921e53b91fa28ca7f649387c28cda5be43d86564534a333c6980a490924e60a822248783023518b062b88d4a2bf924a28c8c3224a8c2280b81ea259582b493980a490981f2808dfd602cf1a4938a6e2f2a2a64948222355a62a354a79a18b86ea49295bf38987ad3c6d24e3c6917e357803a2c185923ff90f6191a4322c18ae23528f1a00e8592007979a173951719e837d3ffcb0619fa5413c6cffe43d8f1a490866246a924e1ca912a094a3b2494a2c294d92493ffcf1a49091aa3ff8fb64944fff1caa59e44a4f1b8aa91aa49390f61ca912a3ffa2ce3c64fff493872e3c6cffe4944c6354595bd317c90660a9835043c10e0804acb3178aca3184ee33c68ee11eecbea1ee5657020837d4fac9f22e396553d2cd324fa8d49393ca9e265a3e126ace2689a48b324287fa1f48e4e3e689aa3d78f4a3de88b1600cc5274a57ef408904a22798ed5e1c46a14454b715394b55afc76292e557f386957d59bca1a389a1a1592ca6e2f25643266a19117cc26281585f1580c1ae82b547b1bfa1a618da2fd3edc72e5804f4392d88e13bac1ce8e34edf13884de8ba4e7f198986d22cc84203388b103ac9f21f4890a1fe80e939cc7d27304e6370983f26f843e30f89ee678683ba76443e30f89d760f29d3d0f8c3be0f89e05333c22265f4bef60085c10a2c02a00e828aa324baf31a99792eadbe20fa9c252e7c93a9524aef2bb8bd92dfc2d69b6a2f601d83092d6cb363338c352cac09220d80de3fc8bad008d47a0088c1a56f4ad32cfa4d1038c1462328ede117402303880221238c1a0cb9cc201ea4f9181c9e61818b7d1eecca22db88ca0638c5a3c68e7d15ac07e91e442302480522cb88323d0a4ad0e4c3d60e4434f0f7834d0d4c066078a4c1038c02211e848e51e8c1a56f9c6a03883b6109842a102993a7329c220d3cb6a20d80522cba36e0d38c2a9db40e3306947a56f832e008848e3ef9cd6038897a6eb40e3123847a71a8fbe735a7ea73285ae1689c9e72380e2205883664e81e20908139038cd7a123847a71a8b2e0388c262eb8b9e0f68b6270884d673440e334b8b2e1ee8bee0d48fea3ba8ad215a8b6272f84de734402351e8c1a6f9802270e832e70f84a670c84225924023306947a6f9966e0389c46008881651e9be60ed9c3e1299c32109840a64c9c1601480965e140e351e9be62d680e264c94d259040e32ca9c3a51e9be683783b600888160389c5a16e85a66e99c3e70d804a0a484a60819c321029c160258e612cad47a6f9a0de1089641038d47a6f9a0de0389c161029641038cb2a51e9be683783b600888160258baa6e9804a0a480e239c8fb670f84a670c842a7138d7a8494bab2ca947a6f9a0de0ed802220585a270f9c3612985de70c842a7138d7a2da8baa8eb402351e9be600887ee7114023590947a6f996be10a9c4e1029c160089932025842270e83b601488365e1dc3e3719c5a16e85a66e99c360a48206398c0e20e48e615afd47a6f98c1a59bc32e592cfbe7168dc670f40230089643) (ReplayFast.packedGroup 6 0x84d913604f92163ca918e2a88fc2869926e1d38f2a463981684aa13644d878e1a1a3351e3d1ea1be8e3e73b413f2a2925e27f86c61fe829a4348c5e48e80b246e8a761e38db604f95ae82f918e85b82622a88d4e3e68fc104fc0b246e86c6434923a0a68a8a1e3874e36d925e27f87fa29d926a9c0813e3f28c4a0978e164638d4e0988f9d1e3d25e27f926e1e3926a314813d1e3c54a49b89fe1fe881621f8a761ef8fc23f28fda3db8f2e9d8957a0608c4a1e3918e0988d623e7478f49b801e2bc8ae2211915a2f6837e2b3862e19c91ea1c0878d2a2c29a48e90d202c91ba1b187c22bc8ae22a2a1364859136242903649b8f264639d6e4568bda41a895a891506b49b86c62bf8af249a8c963148b9674450372a2921648e87c22bf8ae23da926a30c8c228f54f272a292161c4a4de36392692a2d816622429b48e90d22a2925e1b1890e4418a0643480b246e87be3f18fca3d7a23a40d91ea8e491061b1887e02c91ba44d82523c99106088a3d20a6918e192932645650371b18a061ef8fca88e8fc63d7890e21f90d202c91ba8e49136150871a1e9862e8c582223c9c30205b9c2d2a2d23a1f08afe2b8a77a3108a8a48540b33c980b240d913693390d140dcf2641a925e1b182d236989ee40d923941ad06a3c9926a02c8a6e1b18afe2bc8ae248e8c3230890ba388926e325a29942ed26a30887c2988a56e485506b02c8f26389a26a434502f1f090f243a890a35187d28014fff1cda6313edcc3265d9d213dec67a3de8b8e2e691553ded2062e491493c9cb062b88d4a35186e27354f232c1803a3ed85923ff4dff19fa33528cc90e449499308897b120fde8e797849675640b32648f2620f8dfe02c86c62bf8af240b8a323c8912e8838c964998e3a6004f23622a26241f4a330c9922662290ad264cf2620f80b226491826229089264c99202c883e3c9902e3de8f228658a32622a5aa489502f431988a4964f7b1bb94193c9cdfe3c989913caca1ea1ca12920fc99237f8f2620f8dfe02c8f2a04a90fa4898f7a499a20e0c9912d3decd568b9a25644b4f2b3de80b120fcdfe02c899220f8f2a3dee4b660590bd3d9ca8e09aa3a61d8a4e53cac12a4609402462412b9de812920fcdfe26486c62808f2a3d9883e2a64f6724391793cacf663ca8f77882a05d3c6cd46490412b1f0801e1f1802a285921e2538129045ca1e0454dff2648dfe49786c602c8f1a441a05e3f0a0da88191368748f7649b8daa873918e1d5a4ba4344f772648dfe49786c602c8f1a441a05e3f0a0da8819136406a20e4634f1b3c6926a60590d13c6d25e2478aa23f1a19696a923937fc0b29de90d137dd12e093c326489413f9c0a4f255e40b302c813e26486c637d824e2c18ae202c813e38f8d4a2f48dfe617988537fc6c6264813e02c8df624789f685d4df7481926a49689162a8883f3518f1a3f1424f497921624797269d5419f095819d02cca821a3896e29b80b209382d6620424f2a4813e093913249a832648a424f02c89921b1824e485926e379906a3dea0b248e424f02c86c6093912244e891a89d9125093cafe04f8af202c8c962f4824e02e86c62e39d1231490d9093ca920c991f502cc99202c801243a9216284869a351a1f2448904e8838fba578916d02cc13e26486c61fe824e20f80b22468df602e8b8e914912537dca7644da67648e483f29ba34206a883d093c6c61fe801229d902e8958762816824e41e90d2431908a2e3819d20fe0ae8ba89be37da1a104fc9921b1883e37f8f7604f902f004907a434869a41f413f386813d3ddd0d229b8b061a38afe370a342027902d37fd3de2a0868e29d896e3dd887e29b988236982c60b590ba49b8dfe44d50bb02e902fa1491393ddc68e2a0896e29b988248e80ba0b591253d5c82e7314f5385f8dd120fc99220f92024858f271b788d7369963520fc83e90b88d5377c2820d048d71b1883e235899103fc75a35b853e03f4dcf11d9a59282dea27c3847a7fc48d72458da61b7a7563f1a19637388b3351923920fd2261b190be2bc8ae23778bda454925e2e6890a28287fa22c8f763d487d220f48b34978b9a242887e1fe88d6060832644ba0ae7459cfe34588b1377c556497832644b8c0a22cd25e2828a7609382824608d5e22c412b04a8865264d0a22648dde47690ba515914647a86c64928e1a478988a4468b92471916628287fa2468f2640b8f565f4883d492d14647a87c20078af22b8802a494a68643991c62f681365f48b9a03499ed42ed1ea37791da492868e416cafe2c190b9377d1ea1b1924e4168dde492505b24391cd377d1ea47b8d5636a8a021a38afe00d905a2a686ea3f0a1d206a8dde3128c52478854a5e1524f26486c6493945744780ba47a524f51591c684a90e647aa20e4739166243924d515d14647a89169d58fca3ee8f268839165264d0a226487f64395253473a4a29a1890625691c6a0e91e1264d0a21b187c226491e296f91c649491da473895a47a87c2))))) (q (q (ReplayFast.packedGroup 5 0x4f812602c812a4388a1208391b222d82d629b826a46786521c7833a4578d5e872a6251c7c0b204a88b6083905a46c426b22d80b2083812a46c8a6e0b58a8e25ba222620412b083812a04f88b609a872a460812643e92260c787d6499431f1c782ee0cfa242820426b04a820e04f812643e91da194826a4608d5e351940e408a1960c7922509ac13e083812604a90fa4768652a5d801e2c18ae235285764c9837e173412b22da1b6049813e04a8a6e43f8db68a9822209a87be97ba79a44247bf9e6919509ad2561b58d464408646936412f351a27904ac7be1b1813e22d812609a89be0bb8a761f08b062b8802a29ba1a204a8ab238991c6352895a43991665f4812e351a23e67c47bf22d826a26f82ee1ef8a6e2ac895a9fd830d1efd14e1da826a26f916109ae22a22d412722da13622d820e04f80b246c81263b0420f22d820ea56826a351813d09ac13e1ca8a021b1a05e9018fc60888f5e0c08a3205b887e2439c2d083c8b608387be02c919e438813e351813e28080b22a78fca3ee95e28c1915e355a20e46f420f02c88b61ef919e04f8a021b1826a0b5a3a682b86ea0608992468820e2898fca46f8fba0ce8ef2457499322d8a1e8958f651efc9922f286c604f8a0235387be5978fc5353c13e4738c5f3668d465ac4bcb47b923e1b1813e28087be3f1a196351831d2a2c66aa3e49932c1813e2b88d4a2808a9e2648fca3ee87522a486c61f087c68e98a32243a07226f89e2925a21a38f8c4a3398cde4fe886240ba32e45b4a3345ea5b243c499336d8a9237848b71b18bca44b88b62648c5e02c91162a2913a36d803a007802a00d8a32443813e2808a9a3f28fba353a0be4474d4f357863a5034c5f245907e60591212a2c0b2445813e2f288b6264803a007802a00d8a324438a8a1c6a4392a2d11e1bf912e280a6ad28cc99202c911617a8b062b88d49264c13e2f280b244586c600e801e00a803644b90de2a2910e28c8c5e264a2a5317ca022a68fc287485768b6a2be8fa91392a2ca0228ca93d22dc6c62f2912e44c891e04f8aa23f18f5e4498a8a21f88b633397b12f2cbca447813e02c91163518b062b88d4a43f8d9636d913a3558c5e5039022865983d317c01e00e803600a863a194910e17a90dd2f2c0b2445813e29ba2a62f289f6088913a3548d569e686ea989913218b95bd2e5c75292e4a8b308912527fc3b2142484702c90991e3cb968c7429b3409d0904fd0d202c91ba0a68a8a4978c5e) (ReplayFast.packedGroup 3 0x45791be1b18e2646ca3f61ba854619887a51b1c33a2bf80b246f813e1b18af246d8c963148b062b88d4a3519d2516ad1be1f28afe2c1896e9bf91b22a08dc20b082c629b8a690cec26a04a813e02c86c63888e1e46c91b6280891e2a68fca3ee8f22438833a8cb915d0cec0b21b1813e04a826a3888e1e3c890e246c91b62478a022a68fca3ee8b062b88d4a5ec8d46088a586198a66e45085aa72d8426652412b04a826b049813e02e884504ac84604a80b209a91b21b1833a468895651991a50cec0b21f09cfa1f491a509ac12a26a8845083ca16868412b2bf8ae23ed4127)) (q (ReplayFast.packedGroup 2 0x5b855228c424f09a8126093813d0a2cdfe007803605f987909ac0b23fd8b0604f8ae235280b243f8db62a081260c68af239f8d760a28a1609a89aa7658bd265d9d0e3de93d509ac12604f8a920c990ad04ac12a049809e04f412b04f812602e90a102cc0b204f812604a826a0ce85aa) (ReplayFast.packedGroup 0 0x2cc12a04f8126093828a09a80b2351876a39f981e0888302))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,7172055114212445188),(3,37821063),(4,66962073),(6,42803341),(8,87149),(12,8457462785008169),(39,31752735),(44,105667),(46,25807876639),(48,2273100658525699920039),(49,3523669570886154),(56,2003333352067440134),(57,18151616032777),(58,7985438693961),(62,6414432756597302),(63,17555861892777),(64,8177644760814215),(65,17626476165822),(67,7332185669703813),(68,8527424612018322),(69,8986473002528409),(75,8743642771512),(78,13766483845257),(83,46224528),(86,3500503850672786564),(88,4511425704485265035),(92,6486037373407781),(97,7929694120066585),(98,4476745909588056),(100,6838846670840452),(101,1921962380578309609604),(102,3735817411837107844),(103,4264468483173913),(105,16265806391),(110,6837541000781444),(111,31998184587),(131,67224265),(135,12252775786643),(139,44380808),(140,6836921314907270),(141,8743630954527),(151,34288006839),(153,17205419656858),(166,16593258111568),(167,572496795310158055222292),(169,6520674013221508),(171,24736245896),(175,32400837777),(176,17060085274),(185,21380015758),(186,1792258112351080090756),(188,49099411),(189,6838640511356036),(192,75916),(193,14645434902935071),(197,3500750621911618697),(199,34276210335),(200,1173121463805031446),(201,16265550367),(202,17556546625183),(203,61953164),(204,1921998196476869644842),(205,21381065870),(207,25543128206),(208,25543126158),(209,13078081645710),(210,20079519484420),(211,7504533933577),(212,23794096777),(218,2143575159334315774473),(219,31455794829),(220,17555867399863),(223,30645766788),(225,21516454481445),(226,32274502889),(227,20217226874374),(228,13690644608066569),(229,20217230544390),(232,3573301278731210887),(235,2165675699789123078),(236,15829951401606),(248,3753480931387678761),(261,114353),(264,3840672102620681),(270,15347163402375),(271,34274628767),(272,25549696675),(274,16518620176438),(277,31327619716),(279,20492646372874),(282,31455794826),(332,20287294825000),(342,17484862287928),(345,51034489403),(346,4511425704496537741),(347,1108914338275098898450),(348,21043475932690),(350,61923900),(354,6592073953781907),(355,4151347050742367386),(356,16655125669522),(358,61923899),(370,6674126224921),(374,1903479815300374883343),(378,32798240409),(380,4472683393469471),(385,1050361397559950229449862),(386,8313700577473049),(387,4006810751191576243),(389,13081444705446),(390,8459658733853248),(394,8670293209736358),(407,8495610722096329),(411,2291808919853232183),(422,8323796319769),(424,99672635),(429,2309849960702910756523),(432,25550480554),(437,32260022326),(450,6768202503454263),(453,57775756),(458,50687647),(462,34288796319),(479,600638190227451559449),(480,5768587832183516713),(482,1749687908278746650),(483,3027304756852862243336),(490,55451350559),(494,2003438902626227206),(503,11406618723912196),(504,62230725),(505,52529796),(506,30654171780),(507,52529829),(508,59869828),(509,44380817),(511,8598471396594236),(512,13799293733342726),(514,50691241),(515,16592452820682),(520,27702154890),(521,8386962400025739),(522,8597104271353904),(527,7330466882428970),(528,5911824375046506504),(530,92336737),(533,16524004139688),(535,16524002021513),(538,15970888681608),(540,34426707131),(541,6838846670838916),(544,99938913),(546,14321486209675),(547,32132142730),(549,34423014072),(555,23444099208260),(556,51178060),(558,55999240769),(561,8316176096614425),(563,4263983551901215),(564,1903479955075793977402),(565,16265803835),(566,14539887831195150),(567,17557083487415),(568,32271335577),(569,1182643179314186465122948),(570,93843),(572,16383207118022),(573,14321487285390),(574,16383207117966),(575,16383207115918),(576,16383071587470),(580,15491598750350),(588,6056750865802366991),(599,2217651774209269243020),(602,16860071664265),(610,23666968716),(611,16241463478332),(615,17624188952265),(616,19493323295),(618,32405553809),(620,8811240487490714),(627,65631907),(628,62245035),(639,2199312553989926113414),(642,17623907652668),(653,8531211577296034),(658,62229124),(659,62229133),(674,25146772633),(677,4265433519931977),(678,47270113360),(679,92324440),(680,92324432),(683,17622442811081),(684,30256771280),(685,34418833624),(686,34418833616),(687,34418831568),(688,17692776320168),(690,25168269336142),(691,15967660886057),(692,31325260429),(699,16730165448872),(701,6766276477501504),(714,1108825956161720947204),(726,32140285161),(729,39121505),(735,29569658000),(736,151305),(738,34426708663),(741,34274623121),(743,16593392080073),(744,46481049),(746,8174203782320678),(747,2996169743513440806),(748,213845),(749,8495335842613384),(751,2713671753022998),(752,34284602040),(756,32273436867),(757,8950050333473947),(759,32273436840),(760,49114777),(763,4403726887793812130),(769,46481046),(770,41757841),(775,8354461990884038),(782,63036067),(783,123117),(785,53310635),(787,4262817204310540),(791,17077420609),(792,61953188),(793,59078292),(794,5851883828957705),(795,16312470165133),(796,16520375747153),(819,10765),(839,9024755129766064),(852,17077402644),(854,89205369),(864,25854794059832),(866,31719973413),(867,32405533329),(868,3465321331036290591),(872,4601426637876966541),(875,8989294401258658),(883,34396463659),(884,51036084284),(887,25549422222),(888,17557079818423),(889,13449172698825275),(890,4475983137628191),(892,9024754719489166),(893,15419376726624),(894,4330504082803708512),(896,16513918623809),(897,59078165),(898,17626477227198),(899,17626477223102),(900,17626476174526),(901,17557085609150),(912,17077402680),(913,7081983121665035268),(914,203559),(915,26298118095422),(916,204595),(917,5316572067735800836),(918,34405909049),(919,15598912056),(920,8174203784417830),(921,203529),(923,207625),(924,26326897212),(925,67224217),(926,207631),(927,50689719),(929,23380892883529),(930,204565),(931,20217230544935),(933,15489718126728),(934,19318913398840),(935,17471690283073),(936,29976777892),(937,61956266),(939,4265288415329817),(940,5357936427679256),(941,31858448010),(943,27020186634756),(945,1034912775658805414404),(946,3699312250589700),(948,199463),(950,188199),(951,62743199),(952,188203),(953,32274502821),(954,54359711),(955,201523),(957,50497613353),(958,211767),(959,67196068),(960,215863),(961,43112232987),(962,8329029759496),(963,26757124263),(964,211771),(965,213819),(966,4300824316522556),(971,222017),(972,17624591612105),(973,8330911446584),(974,201541),(975,203589),(976,30251778201),(977,34426708667),(978,34156178102),(980,51438737468),(981,14307763194428),(982,25549692993),(983,213837),(984,8988539689996432),(986,34288812731),(989,219745),(993,29039080084),(994,215893),(995,30230747679),(996,219989),(997,15973579333321),(1000,28672421041178),(1001,34291162807),(1002,29497054762010),(1003,4257213654637769241),(1004,32787958332),(1006,215929),(1007,32927468173),(1011,189281),(1012,24266715723320),(1013,8174891275718697),(1015,6767926818665001),(1016,8495816743920270),(1017,17555867407561),(1020,185097),(1021,59078297),(1023,17556547420865),(1025,74373),(1026,196465),(1027,25915982639152),(1028,4185825808144715817),(1029,22071987420698),(1030,6674528890393),(1033,34291180215),(1034,6838365632402564),(1036,63822564),(1038,4439367835568378503),(1039,31589484692),(1041,195449),(1042,4265433515728952),(1045,3510542191898863100442),(1047,16257414711),(1053,67231852),(1059,2292090394560708118),(1061,34291178679),(1065,131137),(1068,9020686546014728),(1069,41759377),(1083,71701),(1085,8740413666871),(1092,8736113188895),(1098,2199312553989120269446),(1107,34284603067),(1116,16588419977873),(1117,1118121666995677065257),(1119,31720032396),(1121,22853739020),(1122,8323796332599),(1124,51036090957),(1130,7778343099963),(1131,4261783857282585),(1140,13080635931707),(1141,66942642),(1143,22832767501),(1148,20218437193225),(1150,15594723913),(1160,8949636802314815),(1176,51034780220),(1217,29661761),(1219,6836922119430797),(1225,49114793),(1248,4439367835569164935),(1262,34275423914),(1265,6415121025106489),(1266,5921439236297348),(1268,4511425704497851021),(1269,8601235772994156),(1271,34288812689),(1272,125675),(1274,25854794588745),(1275,8330914599480),(1276,7892860485521439),(1279,22994559117),(1281,14940098106510),(1283,50497645624),(1286,22005416229947),(1287,17487018164284),(1290,34150121537),(1297,17614509204009),(1310,4472889415843353),(1311,8319481066590729),(1313,7894097436111903),(1318,8351983786350221),(1324,44648461),(1325,25953915537),(1330,8328092872223),(1332,30648126089),(1349,15693993298564),(1361,121457),(1372,13237654151786025),(1373,17548210688662),(1375,34288812751),(1377,5174429134292276250),(1378,48050824),(1380,34411178517),(1386,42979328574),(1387,34288793271),(1388,4265433517568020),(1390,14316372037767),(1392,566865534806481813436712090),(1398,7048441742037636),(1400,13237654554444343),(1402,17616926754872),(1407,298910405483810527054027113626),(1408,27824827537),(1410,13237654560993321),(1415,2021313873752902159),(1421,16406331964),(1424,19665732793887),(1425,4602058582188187817),(1426,34284602043),(1429,30645766805),(1432,34157218490),(1434,8495682663063216),(1435,32405553817),(1436,17693176595135),(1438,185157),(1442,529875341137587553456132),(1445,17623909746744),(1448,17623909749816),(1455,66928273),(1456,61921345),(1460,21998972465193),(1462,8398297149500),(1467,7434745706555),(1475,31857920148),(1476,3982511663512632),(1483,8601228253128764),(1485,14183085425233),(1510,32529015956),(1516,16265814036),(1517,8399373774868),(1518,17205014651546),(1520,6836920775150724),(1522,34418826897),(1523,17077426238),(1535,31319214733),(1544,7331829035340348),(1545,13237654560997929),(1547,7434743355916),(1550,9023511720973965),(1553,17624583205033),(1554,34290130107),(1556,55465244191),(1560,128660),(1565,2199422119911302156368),(1566,78476),(1567,16406337556),(1570,16522926196369),(1571,30253352593),(1573,8387168024218766),(1576,34418286756),(1581,25952346175),(1582,9019316715675661),(1589,3608800586126086153),(1591,1173570164834436946444),(1597,9023439091300913),(1601,25953919129),(1602,34276210354),(1629,63014509),(1663,4300824319678520),(1673,4401715875092389900),(1689,31721605260),(1759,8315216172996622),(1768,16793902065700),(1776,8598479468263472),(1778,9020691933358640),(1782,17624986626108),(1783,17618531535365),(1830,34421659713),(1832,14522532571272),(1834,2290928691128840724),(1838,51068574273),(1847,4186426006747558548),(1877,6238580965450381),(1884,16243344099390),(1893,63036099),(1927,8390129538359918),(1978,4259573490598060600),(1999,8493819694731312),(2008,8493272639287956),(2020,2143575789694988882488),(2032,4476743347355161),(2050,17077404191),(2051,9021514938612273),(2066,59869837),(2070,49888918),(2071,180321),(2072,4602484093718705294),(2073,19662508932634),(2074,25854794034713),(2075,8740407098905),(2076,34274623126),(2077,1026546182058183462818948),(2078,6597218146120390159),(2079,20030189081),(2081,17626474052795),(2082,15489718391438),(2083,16383207117454),(2085,51162427472),(2086,7118946850904203),(2087,22723506829),(2088,13353362459780),(2089,34288812727),(2090,8847113526539938),(2091,41757838),(2092,11760322838567497),(2093,8458015786717726),(2094,41755271),(2096,193345),(2097,34410422441),(2098,64344755),(2099,13081444705449),(2100,17614213505579),(2101,16524813650120),(2102,211743),(2103,51728549),(2105,14937676148390),(2106,3417358926102041),(2107,32274499755),(2108,31858448013),(2109,22989052553),(2110,9023997977327673),(2111,33604335282),(2112,8354875116201114),(2113,4439367835568381575),(2114,157461),(2116,10774465837557287),(2117,17205419664531),(2118,32275028708),(2119,17626477194911),(2120,51034757697),(2123,17553581766327),(2125,49102489),(2126,51036088380),(2127,6697691338010143),(2128,8985096327357593),(2129,12426134022531080),(2131,8740413664799),(2132,193377),(2134,29576999564),(2135,29175936695),(2136,17205014639759),(2137,14539888233579039),(2139,17556542947515),(2140,8740409720346),(2142,196437),(2145,510976398928874532277316),(2146,8739203083807),(2147,17555872135369),(2148,19662509981206),(2149,213885),(2150,47410899004),(2151,15973171958408),(2152,67224280),(2153,55465242143),(2154,8736113454617),(2155,2292129221737740344),(2157,49114783),(2158,16254775816),(2159,26267917774367),(2160,57750681),(2162,57750549),(2163,26267917779511),(2164,211839),(2165,196449),(2166,17071107615),(2167,8989020060222626),(2168,6674529679416),(2169,59061396),(2170,6674125176346),(2172,51033178683),(2173,25550483114),(2174,17626477227249),(2175,8988677133927586),(2176,25146769041),(2177,19662509981209),(2178,220001),(2179,66940575),(2180,7426232457638476860),(2181,14539266402849302),(2182,17556546614943),(2183,6838846670842509),(2184,34284602015),(2185,30654171797),(2187,13081847623334),(2188,56000829500),(2189,9023998512915021),(2190,215833),(2191,4263778465886729),(2194,51304492575),(2196,13766481484425),(2197,93855),(2198,45654250004),(2199,8601641915870372),(2200,59076255),(2201,26198391443512),(2202,34423030417),(2203,4476745906696248),(2204,50672264),(2207,45664485956),(2208,19364385929),(2209,23380214454857),(2212,17553716247736),(2213,30784706186),(2217,57767572),(2218,59076249),(2219,34426681015),(2221,26751087758),(2222,16655125669531),(2223,29712021170),(2225,22990364813),(2228,30253334161),(2229,17623906076732),(2230,66942647),(2231,25146769038),(2232,8330917480504),(2233,8743226719769),(2234,49888910),(2235,16386830994574),(2236,7048372756222596),(2238,16593392079502),(2240,34409579057),(2242,11300238277225492),(2244,32273978024),(2246,32797451427),(2248,11688643995146764),(2249,25854790888985),(2250,47276409424),(2252,51304494647),(2254,32400839881),(2257,26328300023856),(2258,33737496202),(2259,19662099985433),(2261,50632124476),(2262,4295673070036801190),(2263,32126883466),(2264,34274623129),(2265,195413),(2266,27016025885188),(2267,1894190812847936004),(2268,9020686553354812),(2269,9019316173556233),(2270,2996167613205465097),(2271,6836920374336134),(2273,5921439235773062),(2276,49102481),(2277,18973426985476),(2278,3850114732867364887108),(2279,3500503713500958852),(2280,48053913),(2281,49888921),(2285,54357663),(2286,8386961865790094),(2287,101029),(2288,23932512403),(2289,8317829131065424),(2290,16591650660033),(2291,59093200),(2292,9857680237408788),(2294,56966798),(2295,47270109209),(2296,51304524862),(2297,51304526398),(2299,6836922120737924),(2300,7366887130079885),(2301,17077420606),(2303,174925),(2304,9023988836878357),(2306,100450904),(2307,31769156),(2309,16589365548174),(2310,11565311006345),(2311,14321480442504),(2312,8743762542094),(2313,7257891174389775),(2314,290681581417453893118873634),(2316,20030221368),(2317,2003119425784651268),(2320,13764334262921),(2321,89190932),(2322,16241434845221),(2325,64343780),(2326,32946377416),(2327,7047339814490758),(2328,13081841052814),(2329,2292129434739424793),(2330,51304526446),(2331,25550480532),(2332,16592989691590),(2333,34426713271),(2334,4511425704482642564),(2336,26267917541967),(2337,25545963059),(2338,51304524910),(2339,6903672856498433561),(2340,28672282359327),(2341,17626476148383),(2342,32941109914),(2343,16270006857),(2344,34418827417),(2345,48053902),(2346,48053914),(2347,5840507096467247620),(2348,59089097),(2349,63292105),(2350,49888913),(2351,59061388),(2352,19364911748),(2353,16589365548230),(2354,2292128675071028761),(2355,50675345),(2356,30654171789),(2357,8953350880052878),(2358,8330924814356),(2360,16106311734922),(2362,38401764895),(2363,25146769049),(2365,31321049236),(2368,51304496183),(2369,12667106699409),(2370,4258306848361576504),(2371,8743639351867),(2372,59089049),(2374,6836922119429764),(2375,66928281),(2376,33200091796),(2377,52529805),(2378,33191962760),(2379,2039044390767062559),(2380,13493733724728),(2382,32405557953),(2383,99926616),(2386,16383207118025),(2387,17556546616507),(2390,7046786158219817),(2391,15489718362759),(2396,62969916),(2397,34410429609),(2398,437583886957012145032891756057),(2399,17211460253338),(2402,6894896147616555608),(2403,17549017048218),(2404,34274635418),(2405,4367909821669803170),(2407,17071109663),(2408,34276210359),(2411,17624583206584),(2412,16265801241),(2414,34288796347),(2415,16588423123601),(2420,8740415761951),(2421,28963814796825),(2424,25953136304),(2425,2346201816080003907097),(2426,9023791846235824),(2428,32274470565),(2429,16383071587487),(2430,3500820990655270020),(2432,3805420097933844),(2434,29712021175),(2436,3418940147005496),(2437,1750497354997329439),(2438,2292093903012917303),(2439,4476745896717849),(2440,34418833609),(2447,45801565727),(2448,45801596988),(2450,17077399572),(2453,17615852960293),(2454,25140472974),(2457,8988945424144015),(2458,16255053332),(2460,34426684080),(2462,34411158089),(2464,26128587978811),(2465,34418823825),(2468,12706511497464836),(2469,529875341137308364835844),(2471,57753236),(2472,49888915),(2474,8743630945817),(2475,8740415765559),(2478,25550470798),(2480,16591650659985),(2481,92324377),(2483,51033176123),(2484,6836920374337156),(2485,4277481785309874312),(2487,12114126246023),(2488,31863707274),(2489,2198916836179791387780),(2490,29712021162),(2491,57767564),(2495,8743639346719),(2496,24204447887437),(2497,8454714014605848),(2498,17624583208081),(2500,11704359483916),(2501,9023158443348540),(2502,34404386956),(2503,31853726349),(2505,17623369205864),(2506,2183901962205174328),(2507,7297072978272909),(2510,7048439730082438),(2511,15966585571432),(2512,34405959820),(2513,4401716974616345136),(2518,15420035998287),(2519,25953923217),(2521,26267917517371),(2522,62248101),(2525,4042486463483641896),(2526,59085457),(2527,20217629527567),(2528,7258857692535430),(2529,20218434833929),(2530,20217226874383),(2531,20218434833935),(2532,6489131755068493864),(2533,6489096157701104168),(2534,17077428756),(2535,2346201817042747686455),(2537,51304497719),(2538,62215845),(2540,9293627406422532),(2541,8809174870084250),(2542,16265812553),(2544,15829951401609),(2547,3717731402918428687),(2549,30645766793),(2550,61164169),(2551,19662107328025),(2553,30645766797),(2554,31316855437),(2555,12804818029197),(2557,51191949),(2560,6556063871077508),(2561,3418940147003440),(2562,29576481434),(2563,5922471102452356),(2564,17551438220433),(2565,30256767175),(2577,32400839310),(2579,8743630961723),(2580,17077404219),(2582,2254762350482360162346),(2586,6556962062936210),(2593,7895474917122637),(2598,7614145052086404),(2603,65874060),(2604,6977933679333511),(2605,28368253588),(2607,31602348200),(2615,8315629300930608),(2620,50632124524),(2624,4474699529753),(2625,2291984841444441622),(2628,7048438648988265),(2629,102597),(2633,4185826977995100295),(2636,466143323772083784485844300310),(2640,4330502427355947597),(2642,1021888558582964276238984),(2645,37558921),(2647,50687633),(2654,4331844943831703694),(2655,16587347816593),(2658,17626474054331),(2659,17615853013034),(2663,64349421),(2669,22989052548),(2671,17077410324)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30226,get4 s30226 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30226 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4912d56dd4320c994413acceb24a655b3351a265561c6f64aa5253494928155ecc2e54b55632268fa153bc32656d54830c997a5519cc2630b978d515cada0db4dc33048dc13c6cd563668f19511c022746540b351968d500c02273353fb1269bf1120daee763848279d516f733916e6fc53c76bb9d8e12d9f754e1cc2630b978140cc3ce7524d732b790310eacd720ea526f3098c2e51a5267464a36628952573098c2e5c052534b580d24ce524f1e89cd9492c5227c352437b8849a7634c572db838e3b68c5548fcd7a7bf48db31488d9487dc1e0f09bed1e0d5728308781403c52e193900e6095203357863a476d00e36146271bc862517cc71217c51d32db8c5946fcd8a9b94f3f1da8f3d22dc05222d4e8732aa07928dc4f2999472f1f18a3519cc72e19c493b1d58e85115c07e115465f24e865d239c9d623951b32c9961d0c1c70e0c14c4f2428c4d06ec36206e519f02792712e0c8ca2e051431d6a0cd428c5828f0436b0da993d28dcae22c18a35099c2664508bc642851971f187ca451512f1bc8321265c6fe44b478786b878626989968c2518f19296d1460c8f602c45531549e2145ec0b29b451771bd870253c4a3728d87ca97d80b145bc4b6691513753887d2539410b07ba09a04283168fb82e53a6c63644d49132448aad261e6422614d6f27e8e991d1cd6e36d874638248778c09c890d0c76204aa6a202c887504ac76204a81ce27883413eccfb273051678868752278a461458dc1a71e83de64d515f8668a9d246cc9202ca1fd1e3c91a1e34e9b18d8e9a8f4515b094a905331cc4a331467319ca141259e97a25951572978a621b2515319e9845452e152578514724080b1236c91e2365143114a7b6113513b3578646a4c51371bf8a06984513381c89e2925512f87386368d15123448912e76b84ba69e512f12c84b66c651236cf9dde12b9fd91adc1661ad511f0c994ad1e3ca0e034878d446e37a65851170f19e153f8d9ea76f83f67f9494b32081ae25288fa3f88a628ad50f329186d143ad0ea43c84961269b2543ce7467c250eb76e9d861289a8520fc83e43c847e43a50f343c9da92bbcade2bb46871a1a50513fc4fe114510f19ea71d440c3d2440510b0258b6a9a5510766a847e662510314ca77d373cdce7c398ba6b94b2b0148b2905aca3e291816943fdef66b4848a79650fb20d8045373cdce7a884a26b050f320f847275d50eb7a3846e7be50e743990ea11f849670c50eb6fa84726f950e76fc9c3e11b9c69438e98e438a0d27c350e399584727624d8b1f187ca23c80b1263c98e36290e211c84a675850e375f848e7534d8b2638d8a12ca8dd437c4329fa50db43690de6b284a66bf50df12e84a27bb50db7b89aee12a9f75431c58284550bb1f187ca02c894a93150a32ee8b11426c152938507f0188b3290d506b41a9d8e79d846e7b8506b41a9e4e1259d5141ac47e11c9d69038cbf20384c9714c8c9528dcc8202c8a3520ac82a41a9b2611d9e9d41ac4a211c9abd416d44672250370089cb121de51a21d48bf24987d222f502f0089c51405c2d2561a4e9187c9ca271861d402c87e9804fb77439cf620b9d013e7cad69154d6b1779c911b3c2e21b34c8f3238d6a6124e633e78e627074f9f3e79cae0ef9c013e7c3c60f69bed3e6c9be8684f7f4ba892a4b74f23474a4863c8869670d4f7b29b8ab9331e48a4028cc53dbcd9a1948d56351a3565034e4f874a20a3934f6714892ed3cfceca4f1864a18c94093cac2d21bc90161e14a771d48a753b2ceca4f393c64f94ecb3b29556191959d3b2c6364f19569382ce1633a8e09011c3de0118ec93c9c9f627b89fa5204f239219c8d3bcc92a825a6813a3d97a3a39e293b0cb4e9b54e8f0fd9d393a1c28206a834537fc9469074df355895d61c494a537bc5d61a24d933008389353cdc663c4c972db8e8d292c0722924b772c983c62da8ba525bcb7625b4bf70f0a435264c83626449732968a3a0c4496f25c896e2cda5952f2d7f60a497bd26cc9ae26c48b722788b52e0cb6e9e38b5b3b68c59035cb820354b2f2cb8b5a2f284a611e9aa92f2dab611c9b1d2d6cb2e12a84761289e952cbcb2e2d69a9e1239acd2d6c4ba1249e512cbdada799848a7c04a871ae970924cc9f28a148ef2a189c223b8a691aece9e5e446b71ae86b51eec09a1ee48b722d88323cf8f7e24c47bb05087b92bcda266b44a770bba58d28ce1d291a4a273518e85264c0528db405b016a36900cc52200c48b72cba4ad221cbf62d6465f221865d211c06e8bc482362380b1059c16620847d727d95b11efc64e45d478b27da2e11c7c0f256e46c71c08d91189c2d21b787890eac3aa18945e76f29f5116ac5aa1799d760f49dd1179c3c60ee9f2516ade3678183ea74f45537d585e67e1433b24393850cade1e0ca8ca632b9d0d0cadc7e3279c790a2dd2a6d988ca742426b74a9d0a3289d21093cd46543413f81c89e2886412b3248329049c76232481ce37c832a37ba061) (ReplayFast.packedGroup 6 0x6dc5a2312c84ae6885a3368c84b212b9a5568cda3212e9c050e6c5360e64f3b1e88f3a6dedb7a125a4496dedbea1299c05661c4ba7d2513b68f9a461259a31144d17a1444f3b3ce91395f4d17a07e56cf80c84ba7f54fdf2468fdd321c98e699815211aa34a321909552ccb42835503b52ca71240e519713284c6465565f366915d522db7a522517b06c9179591d7d24d7965e4e44ccf22f8cce89650b304e90b1084c5d208485c1589cd5e3f2a5d6591560b195863e4c455bb894851553ad5ba4af54875b3948653a54ab7318cc273240eb4a1928e03a9289411d04658243e758983e664a8402700503366194aa8dd903104bc9f604b53c34f09491661d4aa65c83ba66154ab670a37676253f34fc94a96e4c61a5715b7b186946967fcd563668d4667f592f0f4992d0f9d6260fa83e66505b6f2818252851a6c56d9c0b206c8ba56d4cd5e4fa4ba72b88ba5091c2460ab806e01a85d16d0cb867375a871ba9a856c2c3668c641130ab9b0a009a86a9f58ade0445b0fa44a5596c2c2b62878132005806ea1a5a8f3279f2d43dd0f61b55463518892a6c3546351a891e518580312b9a8d5abdb426c28d7a6d4524f83e9f8144ed24e71a4f07095913904fc13e3c1843d591cfca3ee86468c98b8695e4fdf09796450a9c41e0a94c731928fdd31ad6ae31c4b1b077a4c1213c40221343a32c698010a1c2860e840ff56b80fd106c41a31a514710391451cbcb0e1cb518307981d6460817a05d9825442c3de4425b3f07380b29465b2736fa57d6c5c98a3ad9a650e6e3ba0e6a35e1415b0f24394756b8dc9e72f85e27085adb0089ce56b4c9224ce4197902a331043c956152810e065505702796dd393cd466ad4a334108e4e414410f255810d266c09e5e946ab0b48702366905515bca32410425b1aa899a096856e6ad5acf6f19f1e25e9f456afc97a71c50171c190156ade53e9b3475f1d7a3a56aac09e4af56471d696456a7c022748581705498151dfc6f21df4f0b88f8f09216c7d22429cf1012c04a21655936ed959274b5223351940e411a6cd1b1d2221b15a878f9a502588557b30995791abcdaa1ab467709c86760ad505744b98520c190423c590553d4cf529e95a7b2a487094f0d3c20c99471698c2229e64fdf0a38fde18f96215ccc29264d55b356c926156dd5b65cc562764d9c7a0fd9be92bdc1ea935470b2bd934d1b1c6c69e796251b1c6c61c24f0713ea6b91c2c70a52f4323309852a56a8f060c855871c09585467d19e4a65a5b51f994568ed48a4ef832651a512f094912d68ad04284e5a273348d89687d93671c883671e59fb29e8d62923a7a5261c9f6351898567dcfde3b255b754483265c253af56d93ad67cca6e81689be2ac59ef29ba3da2ac59db67688fd677c02265159db23e89b628f8ab1675d36603492993acceb249c59a727d8f19038c092038599b24a933d60ed2da8be92e15e5d83a438573763b97355d6cad65d6433b0ce93915d6caea3104c7331c975a5e0890a5e557377f299da20d9fb15abd7365ab597f11d9b150b9c2760b94bd70b58bd5460c7c61f29181652da2a6c4897a6c942bb27282b940ed4b269149172fa89162d6453314c91f102ac0aa40e47bb1ee9b85621e2be9bb581713284c26054bcb2f298ad605e98a6054ba72c187ca2468ba531ac1e201995d9121de767dd84867634baf31a8bae7854c6b62183c231a9d8d621d9620ef99c51f7c8361f7584761198867dc83be76b58f376d84867a658ef63b9fb620e99d563bc82e20c99dd619d8667f658bb65899e21219991621d886611583760d9fcd623d88e76b99621019d8d623d88e0fb83f2677588f7dc83f667158870f683c6763585b16b83013a3d85a3a358836e49a1e12d9b6d61bc4b66c3586776b84867a4585b61683c60f79961617db6e1219b79616ddae67783c278a584778a9d3a0fc9e15610dfce76a84b66c5583f0f08b8160dde8e1219da960ac83646c58278fba0ad0d1e3ee0d1514701ba80d074c1d2451a105607e086605e34a383580b08585915fdd2e24a380d24d6567b39d820e04e51d32fa8b81451c0b60744ff363298be25e97f50e9c3a64744feb1279fd90a9c0ae01981e60a94f3b6fc8b771279ccd1f7cb3201887de59e8b752e9c7c645147eb20587e9213c8362134b5b2db8b5a9e14b6b0d8a0aa8d2485b0a4a3950e3c4b66ca418f024818d000cb6a2e98fea3fb8ed23ce838e00087dd214c8521fb484f0148b22181e7b23fca7950a9c2a604c884e21686050cec33a4dd51d323a803d3b6d1f23b691d1600cc9e9e441432d394d1031c14203157ef2d0842a0df80820c057d35f4892aa50471728f8715031c82e2288b2203157d34dd892e4d557c32d2a4d15e1dfc667a9e320d39fe55dccb3e2b4a2260c45727906a2815b4e3727f956b340197c15abe75a5d289265dc565f2499371423c252194908d587c636a4055df4c780d24b455d714892e556fd5be4af53f34fc95dd56fd39656ec3264dc512f)) (q (ReplayFast.packedGroup 6 0x21e87da3ea82ce0b28e4600288023948b7215c85f51c3cc2a1c386e21a89faa4108726874a50258e444b933a77a26a8a9211295225d983265cf444b112a77aa458a6e26a88ae5e2890a30f907a30b8822872900922bc44a93389aa2a4867e27d8d4622b8906242a3ce5e3946a54b8d560948af68859a2922bc9aa933844a19f8d4622b978e51a952e366a466a5786d522bc87e24c87d222b49eb077a0ad112c01e26a844a49189ea54e9c1682e80b205d96b127ac9aa11297763e3979d112c9aa27a844a29b8a9219f89468b4a3ce68e8af65eb88225e2954a1b8830a5b58222857a25a98f86d52bdc6e22bd978e54b96b63518d9a857a4661b54af70c9926655349eb9de8a925d397665cfa2d20c99521112e77aa4589aa112894639c9775112ce2a9dea91626a867e8f389be30f907a27a960202c844a81f947527ac9aa9dea91630f907a8f389ea2a490aa153867a1e986ea42b978e2bd8d463c68f5625f50af0c98c2e5f3954d42ad11e5714e2b9de89aa0ed8bdea458c3e41e8b9a38a94667f6507b5e287d230b9fb938acb9a669468719599fd19fc67e09082ae1a181e261e46871a1987a641907a38a908b9c78ea541ec5d25c393e2426898d3fac472a164f077cd907a7bb4e2b38a8ada426a75d38ac7f69f94df712e9d9a75183d665b4d8b12c8d8a67383be6604d8b0fb83c27884c3730d84b264883ee6bf4c376439a5e0f59a6930ccc32777847e7b04c3312c848e7574bd32f483f24454bd374e83da76349cf27398412e9e01e78e83da7e549cf27384b212e9a752c3cb0e76b8fea7bf4b0f2c3849612c9f352c3ddde1299d792c1c472655467319c8e292bfc4f207f4ae312c84ba69a49d7152898d058c01e27589ca02d82f6058803d2a8ded66ef897a7ac4a27102a7e50e3c38e76f9a8a12e9ded0e3ca260e39ff1289c4b212b9b4d273ddd612b9b3524dc08201d891b68c916d22edcc612e9a4d22ccc2e30996b50cec33aa2188b2247937122ce8864db48231b882e25b547ff7989ab21289e911f2c02274047c736d89cd1f0dc1607681ea67b472f29ba3ce07aa6ed138c9b22ac43430d8835a262425f705834202cca6e9a7403b007836297e402b1b79ab5007c4e200a8ae20078b0635280371b99ff900ac02a02c803600e8942689403b7658037097803a00d8bd100ec01e1da825e38b802a2c18ae235280b23e5872e00e92064858c22351914e7fb86de468403b00a825e007876a38b872e453801e1f087c61b7803a30887d27ee403b2c18ae235287c200e87fd1f1d1b692791b91cbcae200a80b23e5801e2c18d4a22c923a48a91f62e39fe21b7914e469401f00784e300a882235190d1097d9fa00a401f007802a20890ad007c02a2c18ae2352801e2bf825e30c80361cb99767fb88229fd9b4a46584a20df85367d140372b88afe30c802a02c801e1f2803662289368228d8a13884fa05f8b2d1cbd1ea471a49e478425f00a80b255f89423628c4a097872e38991ea47b91c691aa17a289472f02c802a2508b062b88d4a1f08afe806a03a2278c42814425f92d802b02c87ca00a825e1cb91ea4738d4647e91c68ce802a1cb91ea35191ce2c18ae23528afe30c8e3e88d91e11cbc91a1cb8d4602c87c60af90d11cbc91a1cb88ba48e809e44948bb246825e02c8c8236289062a888ba3f1491b00a8e3e2b88afe30c9976726425f37d872e489925e351802a2c18ae23528afe4968c3238fa23500ac02a097a4ce37d425f42f802b42a997600a8afe2b890aa30d8b0e0979b6638a425f02c87ca2bf87c600d90ba9cb8a0a93887b100acafe2b890aa30d801e00d802a38a817e65d90b900ecd4649a402b2b88b062c3891a42a8036007817e2bf8ae230d80b200e8b0e00a89066f28b2ea008c922e9990a09784ea465987a0df85963c98a9a3f28fba88e8f0541ecd7a7d14f07434908a3c190796f2d0aa2bf8ae230d8036007817e6f250bb2b8801e6d39ff246584a20df85367d250ab42e80b21f2a33a42a90d29ee90ad67ec0b225099f9707c6621645bcb6f29195705c2d692f4df737d925d703c4fa2cb5be77d29f0e6f3c4b27625bcb14d837d246c91a362519745f91966995b6b30986d5282db6a2829e721239f496f1c59217159fb3208d8962dca1e047a949452ca0245288493f4c73e87d458f3f48a9d0d0c0760d043ab1cf83aa1634e573f28fba3f1a1963f0a1d29624af73558f822eca1d24088af618b940d2bdd8b68f942eb9a89b3e8ba42c329b82d60c3a2d206a817602c99ee609895a2bd422b4138565089d00682e828223a82e9028cd9a27e863617c99fa72a82c290880a22dc822608a82ce395a7893cac6de3ca5bb787d84ee88b5ba71d4813d330c51e33098756dcc4a611e9e927a78d7a79d5b6b28284721299ed16a3e2d66a39dee1239d656a3c47e12c9ed132dccb67c99f363289f3932dda8e32d8caa7d05a8f6a39f2961dd87632c8cbe80f4cc332b8cc280a5a231239b69685da2268584ba) (ReplayFast.packedGroup 6 0x53b94a12fcc2e283da4bd2f6cb861138fd68678996126882e56949972e18fd611398d6654449b1269e0277f97c2600449b125849a78997c26a5465f1259dc9119c496659445f1259dc510cc43244e84a24fe443344e9c6a12b9be9086cc02056cb36310403b08e824a00e408b25084c6320815e1198eb6348845e13a84f206c81ca3948aea197a4722f684324ff93e229b815e3ada34a0d888ee022815a00e821a17144672508c82131845e1198c42119894232084c611784f20d8899628fa2be20389f31618199265cc82131894207281b24ff846611784f20d889962979156169808a4318039022c08202289f1265c9420b8878d117cb4e26541472fc81461174fab63a98e629a462b26e86290aec9ae0ae4f8f1b9918d3ddc57619a85bd3dcce326ee4f577319a4e12b9bfd04dc81604d4f4f4ce87d24cf4f1b6b493453c1cf064d1892a4d24f075bf999a5c04f030e998493a4dc0a6fe9b5664a88b66ff4e7313184c28ba47df6689dfa7b187de7ac4e478408b4a3104ccb3589159087c21e00f4cc3280965d2bcccc22bc9f1211c9ea52bcc4a62bc4cc37ea9e8611e9ef132dcb4e8464a333328fce2a649fb32d8cc232e987527ace3234949972d08d210a0cb2220b8b625a241af2c88836442413f0a093be06b948e1d889ea50f89960a093be06b948e883813e1b5942230f926e1bb9fa927ac2824ef81ae523876a8889489265c2824ef81ae52386e21b994220c7943d0a0c28250f86e630f926e73342830c689962a49a3906bcdda0a081ae4ef89ea50f861a51a87020cdcd9a28ca1210a0ca9224e41af06b94228e4929506bc9fa0b581ae0cd82821b5a3323dd906d06bc9fa0b581ae92a90f506be70606b946127ecdda24e49eb376844a2a489971da948917ccc3e30b96c1028c25236689fa18da1a617c89960288e9239146ab1b786a90b0c17a0b0493b112861a38b893a3c08e7202e89ea5534f039dea9165e2a67a5d94e7339c80ba23889ea4ef4e73355a68602e8e7227ae1a23de89be27a4e73548950a54b86524fb49eb27a9c15380c54e705493b4d293a24e788e23559296194939e380873390c80b1112c61a112861a4e790c24dd83264b080b21cc9c150a7cd460a7461b5e0893a1da861a5e947331cc870d394e35a1424e470f382a1266c23a6cf882124ec93a550899a5c7493b39182d624e9391391ce465508e525b2874a92e9391394ce4655086d65c786da4e496be5eaa332418a1964e18dd1391d4825e0446f6018e4611c846e6154e47624847e6134e2b02c86c536bc2e20b69c1d350da3e1299a55333ccce6b184726a84ccf128848a7924cc733184a211c9911331d9161229989312d9d64bb4b735b597ae96795492dadf7635e9fd92bcc48e79549f327c8af212884a66cc9b4a25e9a2d2bcdace12e8af12c4cf062c4848e5cb923e7b84b1379b9e4e35e9e612bdc5ba2d5a7d60ab4aab185a0e61688f8529fc1e6906817d27cdbc265284aa6f49fba25e9fed260c2fe4f449337f39daa1279ef9239db7a7339bf21279c69007c01e62d43ab00783a9089c01e08948af007930d043c01e043488b00796b1210c01e2da482300798250d1c01e0d142670078265042c01e04243170078315207c01e8fb41bb00781b9206c01e2394803007a37d1f6c01e570478f00795fd1cbc01e81d470f007a21d1a1c01e8e745f70079029056c01e05642f700782f5064c01e064454f007a3f108cc01e08c43a7007a1dd0b3c01e36b42cb007a0a1066c01e2c4403f007803d002c67e26aa77aa45844a00282ca06694725e48b8e30f8c2635182ce5df89465f283a6153867a17da45a80b9fee8049f4620c8496682a7da77a45f7807a0422c39eea16e8fad0e9d7922f795ce19585267e687a27cd42cf0b2819a5e4844a933953629f800a2e3867e51c87fa067a95e594419b00282ca112819a17d87fa31489f219f8c2636682ce51ba4ca0e945f75de8c260b3419b0b2800a1128c260b3819a35883a7a57964d066c01e30982ce401a4ce54c9232251a3ce26d888a0669062892a48a5938c4a15081b20e99895066c01e30982ce401a4ce54c9232251a3ce27c8a6e2eca1961a896ba8a9a15e088823a5938982066a18a206881e33199d90b3cd9a3558d46a3c93e90b2c00a112a49e112800a30a82ce3d387d2249a77aa4589aa19f82ca52485f65e8894630fa00117dc7d227c892630a900a210878e0a495ee19e9ca50b2cc2a0b38f7282c87d227c892630a82c90b3cf5e2ec8ccd0b2e4ce9dea91629b89aa3668c3e7eea01680086e22518aaa5b1953e1cb82e2978a39a596906286f400b112a77a19f800a51297425d18c265f386861ba94b6569400b112a4ce9de867e30a800a4ec952654a97ce1a186ea52d94a1002ca920c9801e29f844a30a89aa30f8a6e9de867e516920a5db920e4848d9a27e82521c396a6319a6ee088823a05ba37e5ed808e3508e7e58e8d6286f871286298de418906641b97522ec8f029578982))) (q (q (ReplayFast.packedGroup 6 0x1c9c30a8b1830d0a0ccaa0a0471f18d8cc91adc73e6ed439b1c983991abc3b66c341af01481ad1aac5b22bd464b242900918ac07a2c643670d98d3a06643231b98321126db0a2fb445b1f8a3be9499a65074cb4e2d08d19059d28a1f49285028c45a35881d21c08166028a26a3a58e762a48eb24c486aa4cc873e1b99fad116c1d21c080a289a8166366a3e241882c3865a1224de41d3028a26a0598e964b141670288a6e3cca26a3a58e762a48d563ac86529aa92b64fb92b1028c0a207482c205986e61168a923fd8f6e3ac445b366a122410a1d29e986e6376876a2a492c64c48ff64c98eb2116864a126445b1c08d9a86b89a62ef416705983072b9835a0d88b023108c61059ca6e074a6ee05e8176256a3ce26b82e20c28d8e1da8dda2a0823a222a6c20c181661ad89b2152917a1c78dba2e78f5a07f868a02b86290c1ca6e07482e29bb81760c2a6c2256a3ce0c189b21b4a6e216889d50c1ca6e074a6ee05d82e20c2888a2568d8e1da8dbe1528fd21c78bda9da8ea50b0e39206e41d337682c2074845a9de83061c086f645d93aa44d8d5619487890c1c1d20288a920c183261ab86764ea46af9d990628658daa84880a10c1c45a256a3ce26da77aa4580a20c194f254986de60882be54f4307028845a256a77aa4586ae1b782d236a8a7a0c19cc273188923e846af5a986831f486e6730445b07480a256186824cc885a028958629e8daa61483060b490423c586de4448dd21ab851e306845a263a3be5589cc1216c0a207495864b186832a4832619da8524ea46771948e41074cdda1daa5123638ce62508cfe34581ba074a2aa1d986823d641d32868dda1daa2aa1b18766090a1e629682de0749cea72f8dc673941d32a08f9e3d280c20748515180ca4243c40a3376876a028a5123638cfe34581ba090a2aa3fd8e2a1d99c6e73984a672f42b72968bd609c86760ac82b601981321809381028cdda02882c370582c206e47872b9835a2c08c4226340a302895324ed872f1b98f6d028e00a1c08a6e48d922e51b8d9a028964e23a937a1aa895a5aea3ce401a6ee319857605d82221b9878618b864a1cb95c906ec1ba92d936606e8e963868b7e39ba4b602c8222351a44627d8bb23e2902241395e287c81c65aaa1b658f41c735489861dba64906ece9670581ba052815267b8cfe3458ea506ee4b602c9c1601d87e63a58e1a2df8e6e05b822206e99ee67c86ea21681c611390ca35490d5216c99a4de885a4e2499b35486ba313938d06ece9602c9c1601d8cfe345899a263836206e8821266c0b270580760d689993a5c0b2705807629b8e962ad4b7f29b8e263e68b7d3a5c9be930a0ad39bdc1602c909e1c386ea4d3a4b64ce816e088933e3138d524d0957e4d44e5397992ad392c6667274def08880b1370d1066564d4f6018d4e11c848e6264d4f624847a6314c732628d0245f446711999ad316c0ca00f4bf33408f792f6c68a26790692f4d9ce123998d121c4862f49d5212c9e792f4c47e1239d992e7c6be37043e30f884992d6c6e61b89319267ceca3cf99f62674ac72958a523ea8d4e63049f367a9a123719a0d267cc72510499728f940523bc3261ae478f4b285ab06193a5022c942320808a676456b66b992625e99bd037c0de7ca444f092823a00f43e34048bd20f88d8a0f7840674d43e3362901265783da654415f05783e22d699590f8c49e1299961057d9ba65b849667840df12c9d75022cc82250836205781ca06c84f213a84c6022a51229b80de113899615a88c216a83b60f8a8be1a2846a00e85760b891561738b3a1e348c329ba3c916acc8206c8a6e113894207384f2057836216a8bba2f1884223088ee23ca47231189f245548c329b8a621dce81623c45ab2a492de4a883264bb456b2a08b9e3cc8e962948a5e33c856a699444f03789429448c82131808a07384ea06c815e55f8d2297a85aa3ad8e262fc844e12640df250a51232084c602281ce13a81b2057957e0378d2297a8eb63898bf21138fd6126d2d649d92a24bba6aa4bc40df1268a6e02284c606c81ca0578c822308c9a2658772267849612783ba08699e27fa809647c8eda0138ed62f98e6e11a80de0b8881620c97727ee499f1dc849a0868c8207281b2131808a26588c22b1899e66e8b5b12c99a92b1df0612c9f41267c3c20138c9a9e18b5a3b38ac63af477332081ca06c84c60228996126894294488c232687726569d820258b6e7628e2633c9d7e2fa8c5a2d68ffa0ed83d63929d6a37b83951dccc8207281b2131808a265849a07384f22308c9a1dc996276d83ce2d68bea76c8cf276f499729b8942944815e83d9b1669982e233c8312267a45d1dcc9422a4821a3499d7238987721c2449b02284c613a894212689962f69d3a74c84a67518cf23de4bdb2f69dfe12c9e0e33c9e112f6c4961279e2e33c9e31265de0a750849678a449b2508c82131808a07384ea06c815e2a48b863488eb62fc844e3f5a19e2f68996126882e) (ReplayFast.packedGroup 6 0x2f499c50cec05e0a0418b3888009044dce612e9a49008c5461508112062802213284c6038c9060cea08e5914023151854214d856e4ba80e21e787a200883d618f865a40e83ee0d4888614643ef2eb89a648783ee135456f309856d196c536154463f1548e6115bc7a2151854214d80e2044818a18f8c3e0f5dcb270a89d60f583be9f69c05062c112038853615085461e787a2388844a309890619692ee4bc8d4627d8d9a0628dca32a856d196c65a1ab8b9235199fe36090222eca19691186a20888c664cd46af29b8ab22858a1a2f799d61ab813a672465b1968a6e2ac8a1a839960a4a6465b2e489f63518642195818a4a793162aa81bd18fcf7e4b941cb20481ca23d45532d38385044c96204443871a5837d091c2425c3411318f8386154811214d87a21aa82460df8b420388542275885e19687a225d485f73284ba69441130e185361e8863e1aa82460df8ade038879e2aa8112217a1c1044c5361e886aa091837e2b780e21e78aaa150824289c85c683da6ea044485f0be82e20b69bc518fc38615480e21e787a218f444b2a48e22112463f14d8542151863e01e97fe275a9b6008465b0f6865a708463f0c08936168837e1858b4228c885e49b863e6da4a3325d9cb1275c85e72c497772784ba69043d772c9c2a0f59945217dc2a0f69d0d1a5c08201e8301044d80a044455314d8386154867316e8fbe0c045531e885360e180e215085461e7867224d85a20df86162d0885e6b886961548dc672d46971a58659217d56a1b58c264f546971788d6919ce0de19c9cf6747897a6ec46733098c2e571465b70a802212e93fe68d461f6ff9d0212c9cc5182c9ca270897631640cb26d89be03244d36fb9cb212c9c9d0e1cc621348385135dbe20f59929134c0e215087a2398891aa6d807693d43870e18536151876a1349b9257944d315087a21e78c620e1891a14d84c68ba93f2a6d807e01084ca038851e1348a023099c0670a9b627469cf628c8b2290d44d3572891a30aa9b683d9cb22c0807618293e50e1c0e2151879e1e8876a2a48e2211284d206f8c267019c2a72c9ce6178838619644d31518e222a4844a03885361e884d2135a4b22f744d73098ba5134cc62038853615085461e88aa6398885e8c48bae27587260b8836d055db7e61784b231340e315085461e884be13584d2258861e19c80e245f8b0205f8156a5e89660ce841b60d841a12384b2756441b7ae847e77540e3134861e25884d612f8542151879e038853619c87a21aa82460df8ad6187896212f8542151841919cc61e25884d213584be15085461e78cca45180e350094466b6902e677832e0089b621a580e201e87ca05f8156259441b106a7c22878f861688671332c96212f8c61313da226df461f1e8879e2588e2212f832e2a084be29b8c62150800e0d7853601e8a260b28ad60c283b21688e7e1878b7f598a479106c41a576806e45f49bb01a82c9258c54630f48970c0887f2d3965506fc16621f8b7e06f87a23888c3e0028ae2121a9b629b80768a98cc906fcd8e2df887e05981be1eb89ba002a1a20838f7a22589b62588d3a12149bb6058c3e12141bf3638b7e059879606f8ab629881ea041cabe2ae89ba0414a630838f623de41bf19e8b7e1e58166002820e31381be1328da906fc166363800a3de820e258867a86889b62df87963138a6e06f817e01d830a29889021318dab2f78a9237ea725363c8962464ab73848e0e26e8a422ad4ae32b893c5362dd526a984ae79d4d5399c800934ed09a13d84f28bb4b7f0598b7d21fc16621f8b7f30f88e527cda7e0ef9a9921fc1662a4887e388844a30f8b7e27c917e1328c262e64ccb40f836d313e2ea70580b201da4c12dfc87e388816630f8a92112853629b89f29bb917e0c382de11a8ada2bea312352912235e8c9e2df49f329b887e388800a18b89f21c981520b882fa40f846930cdeca7fa847e7794b9b6d19fea12b9de52dfddea6d284ae7fb49f305989ab30f8c61230c70e02c487f21f88970598c3d21fc62e1eb84c26a3416738980d222540eb30c9865034e53a19e8c4e26a88c259b8e2659e8f7a2418b7e33280ea3068cf6034a1a226e862e67f8ffe4da40d327d8b9a0348d4668040d303497f64a2816621f87fa86140eb389a53a19e8c4e26a8b7e230966e332967a34e8b9a35189f203480e934ece2694e8c4e26a8b7e59b867a59e8cca34e862e35199fe7fb936a1b8964a4c74d3b34e8c2e4d54d3b30b928a03489f1332ca924b783264a84c4f29b85b24f88c3692685b631982de11a85462634c3735ca99d2fbdaa66b284726bb4bdb11c9ad522ddafe6c09a1a6bc991a22d9af52b8cae26bf84ae7664bbf1239b4d2e7daa611f9a692c6c9d62eb402f6859881005c02e005817d2c0c06601d82ad2bddf0e6619ae5275cc363628df526cce9270149a764c847e64a499b3448cf669949870b28309242c6fea0148bf7369d2212c9c11222c17605e885b06a88211f8e25a8ff88bd)) (q (ReplayFast.packedGroup 6 0x18e8d5e2788d469368f36088927e02ca16d034c2364a780d249ca22204a873a4a4928e04f89ee46a831e49f40d308d929e1cd83364a48e22592a2923dea1a2083867a4a6927e03488564a186e29c5813d0cdc2364a787360cd86e20d2927e18ba5a296e927a4a6813e3578d469ca92890cdc2364a787360cda5ba04f929a0d28c2618b880a35192764118dd50cdd27e4a68a023699262351904241487aa8828f922a6a27e224928908dc2364a083361b8927e1c6928a0d28c2e18b99fe4a643370cd8c2e4a2433737490420cd927e874a33249e82364a098521ca92710cdcdd20cd928e4a688823ba8eb10cdc2364a08dd2414a20a410a1d24a6a48204f8166212929108dc1424a480a204f842649e833649c852a08d9299109e7a641c8f2e1bf81424a480a256a813d0d2c7ae00887a50cdc1428989291029c0a600f431318e8e41050c3120d2814210987020cda1da4c044274a986fe8fd92c50eac0aa0b242c71b792a9050c3aa8fd82724b190ca967a172090866a4cc82c63dd814217a43ab561870217a8d3e1b98cc24b1434b46783130c4834a49e86fe8fd92990d2e3a61baa3f627ba6ae4c443131da8a923768e320c4834a0e5d3321b79cd90d2c3128fda50e1baa3a649f43138b7874293b8dda1da8a9238ca1f64c984c61b9924a49d42bb0b48a721ea8da63f08fa22a78eaa590414f0948321020ca3a0208a5a0c24083020887e168849a14d8c3e34085562d698cd020c082168846d050cb560ea408302098aa28e82ba29698c610a98060c484be61c862a62c85ba0d285de13284c663e97f22db809a0e58ece3bba112130869263640830ae808212f842a601408305387a227189ca18a862228e80821fb82ba296865a1ab879e16e85de15b84ba62f97be22a962a20d81422b1414f1e8862a02087ee0ae842616ea7da0538dc60d247a30ae89711e7d7de12e98ad1abd8a612e97d9196d86a12e97d50aec49a1ab98060ae85ba196848e606465b1ab980662a98c663f869e1b9940a00899010aec6ae60197fe18a80821fb879e0ae87a263898b25fe98aa63997c620d8292196869e50547a312386591e7c96a17146af01e835a12f81520db84c62b694d2182465b5ff862a02087ee27189ca62b8ff262f98a66308b563ef896a2899ca25ef8bca188986a20d85de4fd462b28e8a5aa02449b2968a565ee442b19698c612497e10d2d7ea12e98fd020e3be020414f62f98ca62b98c25f8986a22a8d7a0f695c9050cb4212640830208a5a28e830d020c46e020835a27089ae050814e35393fe054834a07781e6182886e104a7e9053c46e02089c226b97fe21b8862109824229f414311b89c226b887e053842a050886d053c9c226b862a21b886207993fe053462b11b887e0d689c226ba7da25b8bce104886697c862a143465b123848a5f9456f5f88dc65fa446f2968a3a0c2435726785590d2c9c226b88669f68861015c56e1228d89009cc3e151802610ca7aa2588026262805616e8301015cc3e2588026262879e21f83b68ef83561988dce0158cfe33c8cd219686ae128834a7a4846e7a646af0159e5e798846e79a465b015848a11d834a7c1846e7bf456b1ff848a11d9efd0d5c962009898a1e7887e32683b608e85ae02085a220a8b4e1968bee0d58d2e1ab87b633f8cf23348c42183856a2f98b1e2d8a42a43383425f4479f00983011abcd7a3738cf2183466343f84761289e89196ccce6ba461343f84726ab456b15a9ab9183dab22f69b1915adade11c9b2112bd24e5ab84ae7679df635e9de113fc4fe49084ae1289d6913fdaca6bb849669a446f22882810d2de8e65f9ef902fca4e21a4027258802644397960d2802611b82fe0be879a02f836205487260758c3e334851602b844d11bc34a0bf82fa01d846e02f83621c98c3e33f81fe08e917902fc02644380bd11bc026443979502dcdc212580b50d2c46e30080264438d723108b4613f860e009846e83c8c023108b4619e8b4a2cd8b1630f975a31b8362443a2be1ec8cd233f8612003834a14585fa0ec434b05483628af861205f84ea0108fd66e8834a3ae8ed23ec8496706856a9e19c81184c17a07f858245e460f009846e83c867a30f975a31ba0f6075a2a69c2a2be3348516144c5fa9f044ff0c28dae173446f009867a9c790e502dcb06656402730f846e008949a02d867ea5f846e33f8cd233c802230d80269c7917214481d613f451307f884614340b702d846f11ba5ae83c446f3bf91529c740bf3188c36009c02602dc0220534027008898a11b8ea2318818a05e89aa3878cd233f8cf21e180b61e6802608e851102dcd725d6817619f87a617482fe0be8e466c2844e17080be18381fe21a8a2202d460f03d8a2202a40bf1848d7502dc0b602f89e61838d75009c022318879a30f8cd25d68d721738dae0c2a6ea19e8662164802627f463f3408c6115bcb9e6bb44d77709b2e12b9fa90fccae244883f2101990e62384ba65b43ef7dd84926bb43d7) (ReplayFast.packedGroup 6 0x2ce854a326809b13184be1e840570018b3a00b854638c846e346402f0018ad6152854614f80aa04c80c600ba51200397260ec899e2fc8486a6d80761748b3a0f8402f031813200b917e120805500bc0c604c80aa03a80062c5854a151853e32684ca13184be022802e3408cfa2d1848212b809a051c6e64d3409b12f9f6e611809900bcae227384d600b8146055818e6a59a6e0ef86ad063c4b6229a42676d41572e69e2e76c88ca0ef8df1051c76e05184ba9f38b99051c76e05184b22e689f22328df1051da5e6a085e217640c704c80aa03a8006151853e8378b4e2d58b420558cea051818e13184be06b81d20319b063719afd031c4ba7e29f9a6e280c67e541d37db9aee7de9f761ee9e1506bc53e15180aa0b3418f0b383ed051c0062d38ae62b5854a151853e94480164ff807a930899e46f8145055c53e0018b4e04c80aa15181d2132a51226796a104cc0aa151853e944868902ac54614f8d1602a8e761a240ab3458d123418006152854614f80aa2d583a612f838e83d8e760f840ab250894e3458d1233b8d0603a80062b78ad6152854614f8c9a35d833a2a08ad605184be0558ae2837808206b806e04c813a28680a9055c7aa4ff8b5d051c3ee003a78244a40eb151853e13084ce13684de1d980ea06381560518d160ce90350e9cb56121833b39d899d051c006151853e0e981462d583390e9cb420cec2ce1214147151853e05182cf944899d051c68e152853e12183ee051a0de3fd82ce5c99f727859f6a0d383d5051de7a7e79f9a6e281467e542cf1238dc679f415715184c203a8156063c0063408b4e12095e903ac54614f868a001818e03a872a2d38d021308546090879d08ce72612483de11f83ad063c5461d984c23fd815738c9a9d03ac5461d984c203a8596180a15903ac4c2006cc729c640071ce833a00184c218840071eb8cea1348d1694487fe001854a003801a2e8853e2ba8db20ec8e0a276a4729e0851a054a0f6036c23294a40071eb8cea15284d2345a5121ff801a20a800e2e88dda343853e9f9833a0a38546326836e0e9841a03a8e0a29782ce203a782055851a3c38b5a1c388ca2b28ffa4008e6639e87f262e883a024818e00180d91fcc06604c8a1e1fc886120ac74e0b89b263c048134e2809e4ae480b3a398ee4b647ff1eb87df1518e311ebc33a14fa7e66a384ca12f84c6134854a1eb8d121ea84236a3828e83d83c31f7842277b9a0e8139b9e791a01680c883223283c260e442312c9dce7769b7610899711f7dff27f59fc66e5842267a47af0ce853e9f99a8e12f84c61528c9a1ea87a383d87431d087a212c9a0e6e79e46811982a80547ab01fa9b51e8d7867fc47437789dce75299720d39ded0cec4d2152853e3408cda1cea7e60ce88721d0433b134873a1ca853e9f9854634087a10a0e7260ce9bde1ea9fd67fd9fc63f882810cecf7277c9dce77683de0ce47ab11f87dd1e8c2423108c021e7ca4e30d8aa21e7847e6f6479f3dca402773436b776a02680d9fd62c9847e6f79ebe13184be83d9b9a78f836a90d4743005824235c859230d85cd1ced87a134472b3418d0292844d3151853e267868a1348d027e0853e151899e1a2872a9f984d22748d027a0847e767472b1348d06340873a152854614f9f822748056837a7d621a8336646848a66344d31ce853e326872a12f84d22b8a0de9f581af06b87427859f7294299c62649f6906bde227e699ce06b9f891d0c4ba6469a926be834e6bc44d314fa7e6134473b14f8d0e33e8ce2344872a131873a9f996951cecae2837a7d622d9fa212e9f811cac4869f983ed0ebdec60fd99a1051ce863b88145026cc9a13284c612f9f7a6e19e160268b820eb8bea7dc8cfa7dd470f63c8c311abda966c891d26c741130449cbd135c4d61ab84ba12c9a711abd86e768465b01da9b6318462b36d86be38c9a8d188c53e9f98c61120c54614f899e1208b4e09144832748482340853e225a719120c54614fa71e091899d015c05612045df49499d116acd5641243df7789d4a0f799710d4c352146449344683f60f199790fbc5aa0fb849212e9e750fbdaa612383ed16ade7a6bf848a7dd41bf05484c260741072f0a6721e58ab60418cee06f81ea29841bf2f0985a06f456f22c9b6a1c19579041cbc299c879604145570038a6e26141bf0098bc206f8556699856e019815e19e8d5239d820e31245570098bc21e58ab615584ca45f456f0099a662638d52a6d45570099816318449b01e951511bc4ca6a3442b577927d109c0d209482564a943371b9925108dc0d208d961e18d833646292c50cddc1602c82221c3a66a432423703482364c490861a692a60c7c8c27054237034a26208d92c636986de194831e82992c20cd8d3e4038e4a4a8433735195b27df8b9219992a10c7c6de1da92ca1bd80a238b9fad08dc76a034831e08d80a216a937d0c7c0d28298237881a0da3c786f21a6941a4e740d303492824a682364a7919e883876249ea05a)))) (q (q (q (ReplayFast.packedGroup 6 0x54876a1e9a4e22b68c0e9f9832a10382761299d0e70a84f24409b6109dc1521e9a4e22b6a7e6103a7da0918c0e0ca876a7329c2213c91026d7424731b910e1e9423300880263a941d30748232128848a70c42334779c69074d18668f41c3008802606fc1be7339c7e1289a5506fc1be12e8d4106fdc6a12a9a4506dc02205ac026239410782e82d620882e6200816a0c340d73888105025c09603541af06b9b4e1299b2906bc4aa1289ff1065c00638f418f4758da104edcc2734993a7329c6a2139b5d03ace7694488e203a8cfe058813a0908a1a29b8a820c0830aa2da5220ab8b020ea41630d68362263413b04ea512238895a3d08a1a0048a6e2a0824287082b661e413b04e80120908ff68aa8e2904ec8e23d0a51239d8ce603a8a1a29b8a82090a1c261e813a29681620ac82a656e416329ba1c2299987a39da51233f80ea206869675c413b29ba1c2827987904cc40e9f040df24c80de129849677540db4d3801a03693462128fca3ee92fa96ca40e3bd80d21f38f4e7d892d5044c13a4d1a05e3f0a1d227b935204c92fa97492ae0449a868e9415711390a104cc11204e934627b8be204c931904eca9205888e2044c0d24d38112055813a3944113034934e4d4811203180b26989349044d3524d1a2564be81124cf41634d18e6e1c2415703492ae4d48d568b9931a03181564d1a6fe15d92f9055d2ae03493520b880c64d19fc21baa2be036830904ed34a4d4801a381a79904cd3524d1a59e06592ae8e892f9015c056082a071044cd621918d4667f878a22785a9015cdb61d4a072058a2e9006d34a015801a4cf40db2d99345015ce3e351934a4d18a0201582220368f062a640db3f18fca3958bb23ee935225fa2ae1f392fa357a06a55c9b523618d7e03492d64ce862e6d040574d1999a5ec401b4c68c9a00688e24d18a021b88ef1006cc224c68da60348a1200693469c08fc68658d46372401b308931a2a4870a3698dee61f400f1988611001c006006853e15440070068006003854a4ff400761e800e12f84c2006853e0018056044861616880d9044c5ae036c3865158301015c57688ba2be16ba2a5001c54614f80062b680561a2899e28c405700384c2006854a015836d026e7e601e8b7d003d402151854a2d68fd2003802f1d393b9006c01a340809a318401b04c80da006866a091401b04c82420368cda006854a001800e2b78b4621c802d036c09a6a3402f005802d026c1320a3801a152853e13284c612f809a05580da3438d120f08b3e81240db055809a00684be131854a32680da1ea8741036c112006815204e809a006815212f84c6132836204c80060038ada0db984a276a8b20364157006813213284be34081be0038a8a83c409b006854a13084be132809904ec54638c8de21d1a34904cc13222f813a152801a05584c283c82e29828725055c53e152801a04c813a33e8d06736972626980be152854614f92521b68fd210a413b04c85461529cda006853e001800e31f81be3188cfa3418b4a5c989a621a833504cc63e006813201f854aa6d41333408c6213184be14f854a33a8d163408d0e04c80ce326886a18789b2202813a12c8fb504ccd02006854a14f972604c413b12c9b6270a91b2743413364a993a12c9945044c54a15180ea04480c706e8a92031411300680ea151853e31fa0a6386868a26781be1218d062fc40eb9448d1639d40c7034870a028878e1ae401b00680ea13284c6044813234180c615285460a2934104cc38e044cd0224640eb2468d0242940c71c588f9030c81224395bd00bc592173400f00b854a06e800d02acd160e3402f1518e3200b8c06003402f00b80aa00380c614f89ca2a380062b589be27880c209f8ae61528546326838e6a3a38605484c6207807e01d87422ce868a17440c727789be031802e001854a151853e3418c1e04e868a26786e617740c700b80aa0038a8e0018b162b98ad6152854614f87de633811203189be278827609f80c278c813233680ea1a2824a5c3413376f838e6a3a38613284c667a9ff66e5804e2fd41130018ada044838e0db9a8d044c0062b7854614f8b461a2a25d031c0062b985461d2a46213181b607086c21b39a8e11380c62d29bd903ac2ee1d29b3e2098345031cb4618a40ab151854a001800e2d38ae60de82ea130874a2d6940100bcba2003c54615280062b680ea0038b4e00b81120c086c6168988500bc02e015c0568a993fe9ba40570b885a20bf87261b0402f1b1836e6b6400f003802e151853e61e868a0d5400f0158d060018b4a33e853e15280ea3368ad600383b2026886a340802e2b9854632680aa131814a08c844e4fc836a0a089224b640ab00180562d2854a2d1853e03a8cda2b5800e0ec8d022b9851a054844e564409b83d8351015c02e001854a1518c9a0158b3a2d48e320269a8d015cc6200184be13184ca015854a151853e1ea8b5e3438d121088689015c54a015865a17440570158d166a38d160018b52) (ReplayFast.packedGroup 6 0x7f199ea20c9fd5038c2ca087401f0028106038801e035800a14886e671a8196736401f041801e9dea91606481721b5819e53194c292794d5067c9a2002899e58ea532593419300280e303894bd05cd3de02894da0279675043c17611341070418ae62c28d4a6c24107002a0ba00780d605c819e460a73a01a9c1606481aa1d882e6041810e39c86d638d8c3e1498af5067c0d622281aa8ba81f207b819e0838c3e1338b19083c99a34183f1067c1aa22281ee1a58e7204141732228301007d0b6090830600280ea083830205c817a00787e6067420f00294ce586809e599419f06794c29ee94d5067c00a03889a21a0963905cc00a5319612027964d038c0ba58840d700280e21b580d655980ea44f956a1a2899e4b380ba9de94965568bde5578e022499f91038c00a035956655580a255b93de4b340d7002955603594960279569035d13e03595521d282b64b340d700295561b78da658d9569031e6920e840970018c3d009c00a50a402338c9cd9002c02600280221c68095009c542009409b31a8419002c0260358009025c0961ec40830108099009c096020802622f409b6f9809a2dd9dbd026c0c663d4083067808202685520cb409b020985a0d284c205c40834ff82320a9834a03882320a9834a083819e105808201e835a15582fe1c680990a9c07a0d6879616b85961b0855600842330679089083c0d61c88021067c09614da0c5038c71a008c026083819e083802203884c20dba5762b6a7e622f420f02587b60258a0a19e8096038a7ee22f40e30838022150830e13284c6311800603889665b39b39083c09606b419f0089a9d05cc0961ed40c71299bcd018c0062634043056806201090e2009819e89a817234a80c613d8c8241688769dd4173067815a018a7424388cd6059817207790320de820e7c89d8a6e09e1241f9f4d067e742438a9b601f80760678b46564419f27490e1056c21a43840c70319fd5018d0e2300815a43884ea13ba74234a816605c80620da41735f089561ea40639d090e213b8d2a05984ea3268c1a0839f227cf9d8a7d382326708b3201881722d8819d08cd0e213ba7426288c9a3069f227cf989e7629f4e2cc80620a98b6267083f6067c8363b140439d090e283c8c020d881520ed819e13a84ee0e78c422c58b462d28b3611385ce1748582107803e01082325b49b9667a9fe67fd86067c34233179820f1259dce65c9de277c884e6dd419f83c8c020d88152083819e03c8316310844e1608b46173420f300a0f6067cec23104167079a0f5031e00e7cc4037326803608c8166083966e454a9164de936631290b100dc0ea00d8e1a03140370e6819e03a83a60ea81ba0bb8d4600d43aba678d3634ca1f90e9c1ba69e419f06e8a921c2839a1b9819d0e6c1ba2a48112028839a044419f06e80120e9819e0bbce1a03492c62e28f464c4961e4cc419f0e98e1a6348a6e863801206e957e03483aa4ae92b21fe82ee2e28b8606792a50eac0120348e1a2a4832646b8f464c843a70359cce30b933d0e6d3a623b92c90e3c09638b41331dd8131000cb2200041330f285e2325406f01b81321038ad60df437b33f8cd633d81e60dadfc67c39b967f99ff621399e90d9d686234967d0d5c2fa13843536ea9732719415705da0ba05588ad0d1dcd674784a6721433b2ce88420d986c90cdc006239432b343838d0c3dcda0c39ed212e9ac10c3c48a2ef42ef0018d1d052c81e99640a7019814a02942eb14e9326199875a450844215f8c3e3f78376321401789a801506bc1ae2bd42b740181910a2c6e246642830d8878509fd3ce52795a2565a06e555427710ba7d5091dc2a1299c1908cce2611241b74558c45062c1b606241c32c481b66dc8fea2da418b5cb818a7d141b75cb84a611c9ecd062c48e79b416b15a860d025c02206280961e985ae05a40970628022025980e60481c208c81529388c123058981062c232070802206d818a0a287a5062c022070823206d824601e8096054879a9388ada2f98c0e9f99c820ed818a32684f21399b5a70682762e08d0a71d42773488452079a9b5062c1c206d8232054a4e23038022091818a9f6832a1129671062c2320708022025879a71981b60919c7e6ea973289c926d025c2760708232008827e00988e64ff828a1e98afe070802208c827e00988e6054828a1e9a4e22b6a7e64ff867e06282760d88906077854e02582b60e684e61cd845234282810b3c4a63ec42b700881c208c827e00988e60a281521e9a4e22be86b25e6428b1e6849a2b6836e8a985968af409714988e605487a69388ada303a7e60ca8852104828a7469cf665188c670aa78601480950a2c4a63299cd10a0cf2604f861a1b58b72589a32909fc1c20be82fe09d82320548362008844e09f8c463ad846a8d288e60a08ada16b8a6a9f987a613c843909fc0221c6827e1e9428360c84a6606427f16b80263ce4277008816a08c81c200882761e6849a16585ae2b6a46e0db4277091a7da)) (q (ReplayFast.packedGroup 6 0xfcc00a54043ef00293410f8c00a58543df0028e3d0f5c00a56643cb002949d0f0c00a56743bf00294310ecc00a50e43af002968d0eac00a57c43a7002967d0e8c00a504439b0028e310dec00a38e436b002950d0d2c00a541432f00295090c5c00a53742ef00295110b9c00a1a240b70029729029c00a5c84043002969100ac00600a8942003966900acb4200380060228b2e01e802a2f3837d00ac08a32080060d68042143841200a404300380060228b2e01e81b2930400f250800e33c8b36310a47226d8abd005c43611185d2111843683285bd003c00e001a5e9003cd0201083160108942005a19e340a76a0048c02262816a1fb9736331883600340433348d02005a19e25097c202280b69da8bfe29b8771005c0420058cd225080a601982e6930a2f9029c1d6676401701082ee2508ae600580a624497ca0b94043250832e2af8aba26d8a3e91c88f23108b4e010432f340832e2d383150cbc942310a47226da3cd0c5c08a262404333680410bbc9420bb81d62af89962ae42ef2508f960b9e51291042bf11d99910a2c00a1b98289056ccf205642bb047801102dc0b60adc86a004423f00286c61d98af1089e7ee9c780063a941c70028e3e37381ae97ca741049d2a646292a902ee54a00440775b48cfe5cd402ba2f8aee2de8b4206640272cb8ee6262401300a801200996be4d9402700a80120ad82d601d8125004c01201d93b200994e20cb802a0ad86de071957e0898a066ad8d46549401300a8012089807602e9526280802653882b61b78e4d02ee51e00a407701d82ee0ad809e5d940770ad809e4d9800a009807602e96a501dc00a08f80ba0ad86f201d8226172945908fc00a08f807608982b602e80260af87e627b974273082ba22696ed01dc02a015d3de00d402b00282e600a822603a945e5d18056061976d015c02a08982e60bb976a015976d00ac2e627b8a9e3f1a1965db82e60ad8076009c2b60c580260c582260cb82b61b9802a36d93662e595265d08c2e0d28a9e5b68fc228ba0da409a06658e434b0c589ee089432f0bb973e17c82b50c5c32e00283160bb82e65da9ba654880ba5d9432f0c582ee4d8431700282e63da974603a945e5db8186015c2e60ad952a06e894a01543131bea52d087c52a08743071be814d0bbc2b60b4cc9a0bb425b18986f20b486de3698f2a14b85ca884a0da3c4825a864426309886fa0c842eb2478de6875a3dd0b9c00a0ad8dda0b98e2e42942e737682b602880250afc2b61b796a50adc00a0af96f60ad82265b8a05e3f1a19646496f10afc00a0afa20e58382b608982e650ba5b25bc42e794782bf002933a00294fa02e96f10adc00a5b882b653e80ea50b81865bc42b7002933a00280b270591c282e810d08fc23e05e83010a9c52a242402b009802a02782b500ac00a027802a85b89da0af92b1008c00a00842270ba800a089969e0a9831a5d796ea0adc2e2049c12600a42a7002831a5d796ea0a996328ed80290a9c00a5d896ea1bf800a5d882a65d782e65ba42a7002975e089969e5ba82a6547a4ee8e996328d886ea0ad42ef1b98c2695c422708982eb0a9951d089c2265d896be4d7422700296ea47f935e0a9951e5ce822658c86de0bb42a7002935e5ba89a25d741c700a952504bc00a4c9855d00ac05600a800a351951e317952a212914a3f194c2865856684b94e100ac0560a9812e00a81c65d882e61bd86fe5a79632880935d0b9c67651441c704b82a6015802a35182e6071a3f50b9d21a517a5b258f82264da41c72808cc21dba26d00ae3a627d86ea071a4ee0b98d468fd802a5aa42e75d8a84e5a741c78e986ea07196320adc3125d841c78e986ea0718d5e18ea3a61ba8d46390904a2438e9d071e3f658f412f015812e8e9875e8d889f61ba81c60ad86de06995f50adc2b639395f50adc63a87841c75a7905e58c412f015812e88381c508ac00a38f9cd9071d6324fd865208a95f61d4916a071422b280916a16386ea071c2b64bf412f069905e5a7875247f82b64d740570a982e6194805604b952a0718e1a82994c23578f363d194e1071c2e601582a6194812e54a81c6530a2da53886de36995b282d82ea4ac41c71948a6e357a66a3cd82228a994e104bc0a204b8c52548405719480b2088805699a80b208881c6911963e3e2a1b6413807715996a9015c0b20889c1601d8a6e883830645aa4460158f8a08a95f50c1c0b2088865299a42e700280ea27d93b235180b208881c6911945e2eca20e40895e24fd42a700296e60b9974a03a944e5d486520c197560a9951a02c8222883a66a58b430700297520b9974a03a944e5b983069aa95190c1c00a5b982e65d2975202c822207142ef30b8f510b9c2e65a682a6546a3924d642e700296e61b788d65d442a700296e6027975108cc00a02e421f2818636a01420f7219abe6ea41f333c8cf6041419f7be99aa20c9ef5065c00a36d8e32020419333f8c3d02dc83e9cf883a02d973505cc2e28ae4107) (ReplayFast.packedGroup 6 0x7b695ae1d6a0f27bc9e521a98061073c0d2284805e00d801a14895d63309ab601892f1050c05e0018036006814e07381420c041cf00190da13f9f82334887e0e6a8ae425414f1938652034809e8e892a1050c5b616b90e9035c64e18e92cd017c03600680d60539ffa7df839a0b9828e09081426f58d5e27d95e2408a19607385967d68206488878a498805e367a3968428571053c01a035800600d814e0b985b2020839a05081cf00da51e0cd8c1a375904e3ee95e228094e9050c28e4c28142027931694792a5035c64e18e80d5053c0367e080067b8801a19c83367638cf27dc83ea035914a4b9406300d95ae409932a365915d006c11200680361108a0203695ae6ad8445006c42a12c81121088b92053844a3578642073801a0b980620609f6600b84361c18445073c0ea110a72a10e414f0068a9289884360c9843900bc2e2323802e12a9b2600c84627bf833a7c241470088d4605180b2088a4462ec8f8a408904e05381821f184b21599091060c1260c7414f03a80d229b80362a48022044893a0e38652360a6222e38011051c0ea034802210d81461cb92c9051c0ea034802210d865200d92c23518a1204981468b692a6357852a1b991d9051c43608d92a904bc02203a80d21948d46397412701880221d8875a04b86ea1d380ea03484261948322049412f03a80d200d92c21a6874e4cb408b2858011018c0221d8875a1d38436112844603a80d23518ead008c0624e9808a1d6812e4cc802203a823611b412f01893a68b6808b4c4802203a80d211b863601893a600d939e432852a02293321b6877e09792c5022c02201893a600d939e11b9ba609892c5018c02203a80d200d939e432846e14a808a018931218d947a4b1831e19b821d018c022898802200d939e02280624e28c5211b852a4b1814637a408b00890ca11b86ea1c0831e4b1406300880364e7846e03a80d2018a4a6022406300880364e7846e03a80d201880b2022c14e4b1406300880363768a6e09280620e38aad018c012088937a00880ea03480364e78c2a249a25a930a6023e09c1628aa0da8d392c5008d39611b8146008931202293a6018933240680d294780624cc8da60089312051939611b92c693a90161898eaa11ea231018c46e4e58146008931202293a601880d28d892c681786fa87a8fc628b82c1018c46e4e58146008931202293a636d82e2018939e2818636095a0ea9b192c63f28fda1d4843e88e8f2e31f82a23e38792953916603392ee1478d6613a9b26099408b3a68141008c146018939e022933256b8021022c08a11b93969b18fc2836a20689592c5022c0624e7939611b80d205082724e9875e4b195ae4cc8f2a189862e55d8f65018cc9a04b80620f78089018c46e14a812e03480624cc86da44b81824b14063326a2da01841834e5812e0348a0632680620f7808a8ab82a504bcc9a01893964e7846e0f7812e4b181824cc8312096418301883de04b92c64e7846e8ab82624c4412f11ba3620e540634e9939611b81424e9837a4e5939e11b828e02280624e2891e0ba812e8f793320608fc28b7a1664b140630de828e02293a611b8062136870207392c5136c28e0de80621369396281939e5c4846d136c37a11b855a73b84da396455b11b876e13441cf06093964e7855a8ab93a6073812f24788da04b455b11b9396281939e4cc82a64e982ea073c1ce4e242a74cc846e8478d961b78c265b6408b11b931202282a64cc86ee1b69fad0a9d312022856a034846e18d9396281939e0a991324e9421f1d29331022c6ea034846e4c49396087939d018d39e4e5855a034808a3f0a1d28368062157931215f86ea16392c6853a7de4e9874e4cc458f04a874a4e9a3324cc457f034846e4e58a0615a812a0a993a515ac46e4b186fa73b455f034939e4e5808a3f0a0da11b855e37792c673b87021bc93a68ab9331157c0d21baa3b61cf92c69f79331156c92a4de408b281a7024de40630349396018808a04bcfc28f7408b11b80d218d931202286ea8368756034846e18d93124b1812e39640634e5939e24a806104be7de04b9331022dcee1db9cd9018c546194937900ade8a7a3883220b99927a4a7da33c898e078917d003c08a00a800e01843677038d21002c00a0d9427f002827d051c00a05140eb00280e9044c00a04440db00280d9006c00a0064557002899d153c00a3c6454b00289e9151c00a3c14543002855914fc00a1b1453700295b514bc00a4eb451b002a775143c00a2f544e30029409093c00a09344d70029255134c00a50744cf0028a8500cc00a00c44c70028de1061c00a06144bb002a16d12dc00a56544b3002909d12bc00a47944ab002855d128c00a5c2449b002958d124c00a5be448f00294fd122c00a5c144870029611120c00a5bf447f00291c911bc00a4d3444b00292f9111c00a4c64443002934510ec00a4cf443700292ad10ac00a4b544230029349107c00a5c5441b0029719105c00a50d440f0029681))) (q (q (ReplayFast.packedGroup 6 0x1440e707d84fa34a405b086801a33f805a00d40e31fb80d364e9cca20d9cc1026d9aa0349efd016c1f60d98b4a274403b0c0803a01a834208e8242016917a4f2405b006830201681fa0268cfe06f409b02681c500ec30200e8b2e21f898900ec302031803a9b78019031c1ee006409b92f82e20b783026c5869621f837e8a58b2d016e74221f81ad007c04e031801e02f836203888e6292804e00780be031836203888e66fc9c6a03281e652a9cc600b81d60339cc201d80129de811e026805a0f540e3079817605e837e8378b5601d801203d844e3ec40bf42290e5007c04e00790e69c79401007c04e031836202f9cce239a0de9fb803605581de71a993a732804a7309b5e04e8cba10085ae33984f61ad94ae0f58b2a84f801d02fc19200d80be5f040c79fa90e62398cf236440930248cbe3289f05024defa3299fd1013c1ea73181da6d781e264e800601397fe6fc8c3e733940213284be7349c222fa8ca260f404f078993a0769b5e02481ea7318036732a0de30f883a3189bf273384ca0fd804e0319cd1036c0de12780d720c9da5034c8367bd40cb6fc83ea732409b047a71e73681d607980ce00ba77a1489cc66fc8a4e7308c3e016cb326d788163348cf2a119cd2732a7962328fee4f694a6574805a6db40777319cc220b9cc9014c1f201d404b0c08696054817e8ef804a03080ca73d805225e8345014d9468ef9cf60149cce03085b216982ae0269cb2725a3961de83fa3a283be39a87d203940cb01280c28ef84a6730993a01480ca16c85a62d582ae0269c9e723838649ba396081a5be3a080120e48836708841273240cb8ef82cd030dbb21299bad012dc6a71f804a16c8dc60d1404b71f99366ea9c6a8ef82ae0d49c6649b820e1698b567188386012820696f8e820048392687841209140b31299a59026c8c61299c9e6eb829264e408f0b786960b8846a2b6838605882ca0e783b62f982da8d7808e026845216b8302006917a81280ca1458102143801237680b268784a6743947e681998232b8c5502cdcce02c80c23158ca63279efd030d9e67ef88367f740b365e9e2620d9e29026c666a49406301884f23a940630d6a3be05e917a0b681d6077802e05d806226f89de27885f608282168f388660c2a2be290809a02c84fa28d853e1528c6a0de9ffd02cc50a2bc823e31f8c6a15ba3c5026c50213a8e1608f406301884ea3a940630d681a205e917a0b681d605d80b2038830a29b816e16085960ab8f5a3a9806213ea7ee23183520ed809902cc35a068810d026c4d61298c9a7349c2214c9939018c4160ef83b230b982d00dc86a5cd801100bc17605e885a0d8835a00b90e500cc956004402f0b583620d6817a75581e207a81da1f089be277833ea2680061378c3a23f8099008cbba066401b0188022006814600b92bd008c09e008402f0188022027801a00d80324aa8da600b963500dc062027801a00d40630068436018846e10e81120c98a92243854615383ee03688060dc8fe631e84462948a5e23781161ba85ca034406310e801a10d80220c980222808a9a3f18a92036801a10d81128b6a492111401b0068062175811212c8182036401b030806202c80fa006932a03586364628021006c01a02c87521f1831e03e85f24dc401b02c80220188d5e8d88752034825618d8a761588db60b58586503a1ba40780ce3be85ee0e080066c986e6099801903ec12603e80d1049e51e02cc06202c80d203aa3a61ba802218e8d46390914a4e640b31b9806286a80fa01890d64e6831e02c86ea0888d6d03ec06296c8021035e51e0344063008a256030930a2128fc686580621129cda0e685666e992f5030c31a051406389586e6112405f201801100dcc5e4b2403300c80d28b69ba603ea5b26aa809e05140330b880ea8d8a1c28b68a3e53a80fa357863a532878a4ad8d461f4a72a41280c20048fe64b0402f02782c5006cd4600d802e00680ea94784d1006c0620178036006812a00680d201880362848032480402f018801a01780d600d802e0b9812a40392c253286fa186893a0499f6500bc0620178036006802e04ad00e1b5402f03a806200d801a04a802e18692be1be87bd00bc06200d801a28088ce4b092ca2e487821ba86ee00b92a904acdda1bf87be24e94ca4b04063017801a4b380624bc812a4a894ca1c792e603a80d104ac0624bc805e4b3801a035812a03aa1364b992d2280a61904ac05e4b3801a01892f21bf80d603482e69879f661d292d1018c01a00d92ea01792ce42080624a88182947812a4b980d24b8891e81aa1528f740634b380d653286fa4b980ea04982e67d9405f006805e03aa26203480624a891ae42392d28b692f1018c05e2a4803600680621ba875a1ef8939018c01a0178a9200d80624038939018c05e03a803600682368b6812e4cb405f08a80370178006006814e00d866a8e89ee2148809e4a840370068036017814e05080060348a120739ee27c29f0e16c859e0e68336) (ReplayFast.packedGroup 6 0x73240d734880b5027cf221b08009017dce26fd83ea71b40571b084be0598431010ca6e018400b002804202780d9010c00a01080d60178056058405f01780f9035c05e03580fb00994b9035c0d600240db002805e58180d6002805e58181620158041035c0fa04f405f03696ba002804204f80d6055a6c63f1a1960179cba409405f01780b5036c00a027813e002802603581560108a125398a9e3f1a19672e84c5035c04201780a382980b5017c0da010400b0e9804202883ae03680b606481562128fc63d78bb2356830205b8c2e0028c7a05d805d002c40e002a321028c0d605583ae0ea80a206040d704f83ae96c83a9028c13e1918d5e1cc4043009818e028815601080d604f8d9a9b18fc6865a1225ae40d73178155028c18e04c80b604f828e04780a2035418f04c80b60eb818e064ca9204781830608315063c13202d839a05583ae04f80069b19cda3f19c8a2ec8d5a0c0812612984727488eb67174133326838e3268c2641d40db0368132063809e5ae418f4c18131036c13232680d904cc3ae009831604c81830c983a504cc13e0eb8a123268a920f78a9e3f18bb235681320c28a4291d4133299a47501cc07204640630228061017c132017404301094f504fc13e06083a20279425017c05e00488fd060c0264ea417f04b844d00cc0320ad417b00c80b5053cc8202d413f03a815661e812604a817a03b814e04f828200f88ea05d8162581a7ba57e417b61e812a049824203a8156007828a1a1805204181770e984e247e41631b98161014c05205382b1058c16218c863a18d862e509824256080de0ab416b037822d058c15600989ee98581a653c40ff03f80b5057c00602d41570099485042c05e23f40630188ab103ec0b60c180db00985f253940b7009810a02d80da03e401b07f8019004c012006403300c8019043c10e00640f703d8019053c2ba00641472518019050c95a006413f078801904ec1e6006413306c801903cc0f2006412f068801904ac17a006412705d801903bc0ee00640270098019008c35a008409b0269cc901fc07e73141230bf835502fc0be074411f00981b9046c8161f941172058bdd004c93e00441132f38011043c12200440f703d8011010d056010410b03e80da17c978903ec0fa0cb41071b9801d03ec5f254b40e709e8589038cc9a0f740df0468019036c23200640d72a484ce4f094f606196dd034c33220b883a66540c37ad9eae20c999d00dc86a00480c2034803666c40d320b883a66b40c321a80c2004409321a801200780d202480d620c99b61259969035c65e7c640d321a801200780d2035883a1178035035c46600740d320b883664f40c37c999b620c9f19008cb42008a7e902ac4966fe409b700849671e409377484967c9408f20b9c71021c4f683f407f6ff849671d405b0fc8712106402f2a4852e02893c1009d6be00b871606aa4ba30289de016807e0098901016c1aa0b5802e92f8716001805a0d0810a0e680829ea81ad009c4f63228ede009407f92e81aa0b5802e92f837a01f84c230f830d01fc2d600ba4be257805b00b8039014ca1e004404f10b82e5011c2e21b440377c588367c9402b07a8019007c01a00d802a0074037011803630f4047011891900dc046007805202a8046014801e013832a00d4053013805a0074047013801e0118052016cd0633e8035014cc3e011d93a014804e0169cce034807e6c49e260119fb501fc07e73290fa708407f6c6834e6a540630048952006405b5fb801d014c01e12f9402007840a225404f006801e001804e01f80860c0404f1f9a77a08a402b14e804d007c01e0168a4e0078c3e006801e016805200489562ed80c296f80362b08081007c01a007808e02487ee00d8062736401f023801e736a77a00a8806a04837900ac08e016809a239401f023805a00a80d63498d222f3801d035c0d6263808e13e81fd035c02a023805a8ef80c300da5be9fa402b023801202487ee00a8105024c012016815e037809220e8ad22c3408f023895603080821168029030c08e25587ee00a9cd9023c05a0359cda030981a3a988e6012808e0de82fe168818d035c0d6254801203888e5035dcda030c05a3428456239806225483dd024c15e73380da0674063016801e00a806264e81de05890de01e841215e81761fd860a04f9c9e733805a71a847a0a480c270f85a20be82fe063838d018d93a7338012067849e01880d60374063733802a01894b2024406300a94b2016801e00a84120049cce0ed806218680e67ec9fbe2459e25018c05a07f8dfe018409b01881fd00acc9a004805a00783b6733809a3428cde067849e11e802a64e80e67ec9fbe7698bea43784127da9e2604c8b827e984f26e340e720c9cc5026c05a00d81de3398139016c1be016898a04487ee0448012016810e05a809a039883603e4113040801a2558c3d043c10233d8c3d040c20200640fb0af991d039db1211d9e89016cc3e086801a01680e6255801202087ee)) (q (ReplayFast.packedGroup 6 0x9f680d6013806e00385a20458056055406f057803a028800200581420098a6e3de80aa01e8126239a7da035806e00ba956019828216e830a015850e141400f057803a02880020058142009800e3de80aa01e8126239a7da035802e019828201585c606281c2088824e0618489015c00e2238a9214d8a6e2a08c0e052808e01a830a04782220dd8161005c14229b8ab226b815e01e812a0498f7a02a800e2a082825d68d720228c369b8801601c819a015830a29a80fa01f8212170803e02b80f2155906901fc07e0b940570be805501cca6e2a08bfa8408122015c172173401729b8ab226b807a04a8a829ea85529da81660b6a101000c15e000813a05d4003028802600e815e01581760128002049a956005827e12684b614689220258109005c15e0a0810e005807202140a3057828261e812604a80a202f80de03b803e02d80e502fc15e61e8a4e02f8082054809a02440bf08b8551028c15e060987a04a8126057828202880de03b803e239815a03940a3090987a03a815e94a839a08b88e605680f500ec0a203a815e00e80be020403b057816a1aa803a0568111028c15e06080a202fc39a04d80fe02f4183020812f7369c8a11c84a6717a7aa74840a30578282009814229b80a22ac89b600b807a04a81820c2806a0b2812e02d41830508a92028802614d806600382220608163063819612381620da419729e8252061848a35586560a74187061841e064cc2e192418f12683c206183c9060c14229b8ab226d818204bc12e03c8285060c142057807a0498282113407b0a0803a0c0a4be040807a26e417f057817706f81d29ea8431059c2820498a4e00f80f200d4163a6f82ed029c0a60d2414f2488049032c09a0228035005c07e00540a7120832602940bf057803a02dc0be032814e23940773268075008c02202d414305080b500bc02e02d415b1a3822602d408302080b5055c68e08f415305680b5053c68e9fb414b1a3a35d04fcc9a135400b9bb800904dc00a56b80b504ce162002411f1f68009045cc66002411317a800903ec68e59840f712e8009039c2f200240db8b68009034e59200240cb1a3a0f1031cdbe00240c336e800902bc6be00240ab38680b5027cd0a02d409b33f80b5025cc7a02d408f31d80b5022ccf202d406b0b8800900dc01e00d847201a40870239c7901fc0f2113407b03c810101dc3de0459d1501ac2b603480c1003c00e02d405b0009c69001c05a025800602d826a1329a9d016c002722404b016804a1f2829a30f405b016806a02d8006012405b0168f5501acc9a01688ba97c9d01016c04a1329d060259d0218797fe73f8c9e057404b0009c75011c4fa035403304480b5000c05a000828201a803206f8ea6054810e006817e0124033000805a01a807e9ea804607481120438a4e00c406b43988e63008c3e31081122d2810e024405b000807e01a90e62398c0230f8c422f1805901ac07e000807606f806a01e83761fa407701fa7aa2d381d201e87ea021847201d4087711882e20c9c4e9f6993101fdcc601f84a611c9d029ea9c4901ac06a129807701da7da007406b3ed9cf69f6883265140472d380b683b8cb632c9cd211c9c55000c00243988e63008c42000807e23980462cd805b2d2809a01d882e02a4047000803a049812a0a090e62398c3e83c8c020568c422d18b4a0ad80f600f844e16085cd000c05600ea71e01180027339d0272c877a016806612da7ea126851a035892a053405b9c7a7ea8378fb5000c03a000a7ea83784a601d400300e8002016406729b808a2ac405b9fa84a67324003015803a9c78b8632e80d602fa0de13b84a67309cc6708889e0004047165803a9c78066035805a16b986201180869fb40477259cce71480461a78009016c4a616c85ae8378fb1015c3b602f805a01583b6019e7ea00e405f15d8009016c0562398c020568389015c05e239805601780662ea83b601680bd019c3d20ee9c01016c05e0f980ae300836201580ca03683b610c8522149849613a84ee0db806604e815202d9bfe6d59c0a05282f6139803e2329bf6016975a144405b1b281b636da41601683e208e80e5017c0da0ed805e01aa71e2d380be13a8276031406b01780da0ed85ae02f84ee06f80d604e8049017c056036805e01a84a609183d2743406b01a809e100992d027dc260f39941017dc220f49cc9015c0da71e80564589c1a0f19bea017806b2d38275017c0da0159c7a70683c66fa85b27219c6a3719c7d015c05601780da0eda0de16c820d017c0560d79c6a03683e602b806a17e85fe718809e0178692002846210c80660bd80e600f406b0eda7c25d688e5015c0da0ed85ae0f982aa0b983b603685ae0f980ae01a82aa04d835e71e9c6a17e85fe718809e017869213b800a72080560bd86ca8af807e0188caa06580b5036c3b62b380da9c78039036c0da71e9c6610199360f69c1a0ed81be02f84ee04e80d5036c0da1299cb20ff9d0d035c9fa03540db72783fe) (ReplayFast.packedGroup 4 0x3f2a23a004800a033813a43b8295002c006122801e00b994e002807629186660038542128829200e401312080060088049001c042120a6c63f0a1d200a8a460018012124800e1288046122400f120a6c63f1a19601580d1001c4820128006006800e0e6402b0108009003c00e124400b009848e120800a128a6c63f1a19601580d9002cdda967839a002800600a804e04b88bd01ec036007804e7484003166800101dc07600040731f8800101bc13e00040679278001016ca9600040571a88001013d5460004047920800100ee79a0004037308800100cc926000402f2e38001008c92e000401f0388001006c91e00040170b48001003cc923e98a5e02e4003057800205f810604e86e601640030088002057a3be00b8036003817a027801e02c9a1d003c0a20008016008802e8ef802600e815e040801a0038b869fa80320298a7205384860ef8f0a1224037057812d00be3be057a7aa032812d008c15e0208002008809a02281022938091008c15e2394017000801e057814229b8f7a019807a006812a1b8811a01a830a00588e60228091005c5a204c80c6030a76a008800f0118035000c0a20578282009803a00081423de806601e80aa049802e00588e6))))) (q (q (ReplayFast.packedGroup 3 0x1c887a05b824a051a4be07282c9006c00201e8026000836a0198041004c0062a480260078012006401f0018012107401b00083260fc4013000800a010822206440070078005003c07a0004007013806e7484003005847e0018486013800200383be03a987a09080e6120812a049803e09b848a0148d5e3518059003c006121800e1208a6e018800a088848a357802e35187d5003c006121a5b2122400700183be01380025628112017824219a80de1aa85bd001c006002822200380da128803a122400f0138001002ca6e0c2804e0008069001c00628380261238252120a6c6) (ReplayFast.packedGroup 1 0x580022a48005000c0020028326006400b00384ae010800a000803200d8012088a602)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2243:=zu 43 0 [42,41,47] (by decide)
  have Z2244:=zu 43 0 [42,41,35] (by decide)
  have Z2245:=zu 43 0 [42,41,59] (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3644:=zb 34 1 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3721:=zb 42 3 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3773:=zb 48 4 (by decide)
  have Z3793:=zb 51 0 (by decide)
  have Z3794:=zb 51 1 (by decide)
  have Z3799:=zb 51 4 (by decide)
  have Z3800:=zb 51 5 (by decide)
  have Z3821:=zb 54 2 (by decide)
  have Z3823:=m.conC 3 (by decide)
  intro h8 h16 h22 h42 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u106 := (R u42 (m.sepC 41 (by decide)) 42)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u62 (R u45 (R u42 (zu 45 0 [44,41,61] (by decide)) 42) 45) 62)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u41 := (R u45 (R u43 (R u42 (zu 40 0 [41,42,44] (by decide)) 42) 43) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30226 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 54 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1008,(zp true [11,26,47] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1807,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Z1807,Z1807⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z177,(zp true [11,55] [32] 0 1 (by decide)),Z177,Z177⟩,⟨(R u87 Z1193 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2048,Z2048⟩,⟨Z2881,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R Z405 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1393,(zp true [26,28,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3246,(zp false [18,23,33] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u102 102),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1582,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1582,Z1582⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,27,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3575,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,(zb 61 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z35⟩,⟨Z1034,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1034,Z1034⟩,⟨Z1859,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),Z1859,Z1859⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [19,28] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1235 87),(zp true [14,47,55] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2083,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 (R u42 Z2952 42) 62),(zp false [17,18,51] [] 0 0 (by decide)),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1422,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z1422,Z1422⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3317,(zp false [18,51,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,(R (R (zp true [35,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3641,(zp false [23,53,54] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,19] [16] 1 0 (by decide)) u8 8),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u87 Z2823 87),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z300,(zp true [26,47] [32] 0 1 (by decide)),Z300,Z300⟩,⟨(R u90 Z1286 90),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),(zp false [3,18,53] [] 0 0 (by decide)),(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R Z3074 u64 64),(zp false [17,23,54] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u90 Z1453 90),(zp true [28,31,38] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [5,17,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3412,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z936,(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),Z936,Z936⟩,⟨(R Z1647 u64 64),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3707,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1176 87),(zp true [14,26,35] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2859,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u87 Z343 87),(zp true [31,35] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,30,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1513 u94 94),(zp true [28,38,55] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3493,(zp false [20,51,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z992,(zp true [11,14,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,51] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2666,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2666,Z2666⟩,⟨Z3758,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 55 3 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1019,(zp true [11,28,31] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z181,(zp true [14,26] [32] 0 1 (by decide)),Z181,Z181⟩,⟨(R u87 Z1198 87),(zp true [14,31,62] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2052,(zp false [3,5,20] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2885,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [35,59] [32] 0 0 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1399,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1399,Z1399⟩,⟨bk43.2.2.1.1.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3262,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u124 124),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1591,(zp true [31,38,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u113 Z2521 113),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3589,(zp false [23,30,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 61 4 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨Z1040,(zp true [11,35,47] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1875,(zp false [17,23] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2795,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [19,47] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1245,(zp true [19,26,28] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨Z2093,(zp false [3,17,18] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk43.2.2.2.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [38,62] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1432,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1432,Z1432⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3324,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1614,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3654,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,28] [16] 1 0 (by decide)) u8 8),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1944,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1944,Z1944⟩,⟨(R u87 Z2833 87),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z328,(zp true [26,62] [16] 0 0 (by decide)),Z328,Z328⟩,⟨Z1306,(zp true [19,31,38] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3078 u64 64),(zp false [17,27,39] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z579,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z579,Z579⟩,⟨Z1467,(zp true [28,31,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2435,(zp false [5,18,27] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3432,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z960,(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),Z960,Z960⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2646,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2646,Z2646⟩,⟨Z3713,(zp false [27,39,51] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z161,(R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u124 124),Z161,Z161⟩,⟨(R u87 Z1180 87),(zp true [14,26,55] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2017,(R (R (zp false [29,63] [46] 0 0 (by decide)) u64 64) u94 94),Z2017,Z2017⟩,⟨Z2868,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2868,Z2868⟩⟩,⟨⟨Z348,(zp true [31,38] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [19,38,47] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R u62 (R Z3182 u46 46) 62) u64 64),(zp false [17,39,51] [] 0 0 (by decide)),(R (R u62 (R Z3182 u46 46) 62) u64 64),(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1517 u94 94),(zp true [28,47,62] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2505 49),(zp false [5,23,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3501,Z3501⟩⟩,⟨⟨Z996,(zp true [11,19,35] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u42 Z1742 42),(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R Z2675 u124 124),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3762,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 59 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1026,(zp true [11,28,55] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1841,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),Z1841,Z1841⟩,⟨(R u62 Z2748 62),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z186,(zp true [14,35] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R u22 Z1212 22),(zp true [14,35,55] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2060,(zp false [3,5,53] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2889,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z459,(R (zp true [37,47] [16] 1 0 (by decide)) u102 102),Z459,Z459⟩,⟨Z1410,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(zp false [5,6,53] [] 0 0 (by decide)),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3300,(zp false [18,27,53] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1602,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z1602,Z1602⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3615,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 62 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1082 87),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,(zp false [17,54] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨(R Z2812 u23 23),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [26,31] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1254,(zp true [19,26,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2098 u102 102),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [47,62] [16] 1 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u90 Z1440 90),(zp true [26,47,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.1.2.1.1.2,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3351,(zp false [20,23,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1618 87),(zp true [35,47,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3674,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u22 Z1109 22),(zp true [14,19,35] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1956,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z1956,Z1956⟩,⟨Z2843,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z332 87),(zp true [28,35] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1341 90),(zp true [19,31,62] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1472,(zp true [28,35,55] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(zp false [5,20,24] [] 0 0 (by decide)),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3439,(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z970,(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1669,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1669,Z1669⟩,⟨Z2650,(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2650,Z2650⟩,⟨Z3719,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,28] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R u87 Z1184 87),(zp true [14,28,35] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,(zp false [33,53] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨Z2873,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z391,(zp true [31,55] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1365,(zp true [19,47,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3234 u64 64),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3525,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩,⟨⟨Z1000,(zp true [11,19,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R (R Z1778 u102 102) u106 106),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R Z2680 u124 124),(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3767,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 59 4 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.1⟩,⟨Z1030,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1030,Z1030⟩,⟨Z1850,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z190,(zp true [14,55] [32] 0 1 (by decide)),Z190,Z190⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R (zp true [14,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R Z2072 u8 8),(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [37,59] [16] 1 0 (by decide)) u102 102) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1418,(zp true [26,35,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R (R u45 (R Z2312 u41 41) 45) u46 46),(R (R u45 (R Z2312 u41 41) 45) u46 46)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z764,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u124 124),Z764,Z764⟩,⟨(R u87 Z1606 87),(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3620,(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1097 22),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1888,(zp false [18,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2819,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (zp true [26,37] [16] 0 0 (by decide)) u102 102),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1279 u26 26),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1445,(zp true [26,55,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,17,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3359,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z923 90),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u102 102),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1627,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1627,Z1627⟩,⟨bk49.2.1.1.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3682,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1965 u46 46),(zp false [27,53] [40] 1 0 (by decide)),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2850,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u87 Z336 87),(zp true [28,47] [32] 0 1 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1348 90),(zp true [19,35,55] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1503,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨(R Z2483 u80 80),(zp false [5,20,51] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3465,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z986,(zp true [11,14,35] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2654,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2654,Z2654⟩,⟨Z3735,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z173,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z173,Z173⟩,⟨(R u87 Z1188 87),(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2043,(zp false [51,57] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2877,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [35,37] [16] 1 0 (by decide)) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,(zp true [26,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u43 (R u42 Z2244 42) 43),(zp false [3,33,57] [] 0 0 (by decide)),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨Z3239,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1575,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,27,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3559,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3559,Z3559⟩⟩,⟨⟨Z1004,(zp true [11,26,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R (R Z1782 u102 102) u106 106),(zp false [6,53] [40] 1 0 (by decide)),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨bk49.2.2.1.2.1,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3799,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 54 5 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1009,(zp true [11,26,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z178,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),Z178,Z178⟩,⟨(R u87 Z1195 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2049,Z2049⟩,⟨Z2882,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [35,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1395,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1395,Z1395⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,53,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3258,(zp false [18,23,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1584,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1584,Z1584⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,27,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3578,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 61 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.2⟩,⟨Z1035,(zp true [11,31,62] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1861,(zp false [17,18] [46] 0 1 (by decide)),Z1861,Z1861⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [19,31] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1236 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2084,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2084,Z2084⟩,⟨(R u62 (R u42 Z2958 42) 62),(zp false [17,18,53] [] 0 0 (by decide)),(R u62 (R u42 Z2958 42) 62),(R u62 (R u42 Z2958 42) 62)⟩⟩,⟨⟨(R u90 Z499 90),(zp true [38,55] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1423,Z1423⟩,⟨bk109.1.2.2.1.2,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3319,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z776,(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),Z776,Z776⟩,⟨Z1611,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z1611,Z1611⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3644,(zp false [23,53,57] [] 0 0 (by decide)),Z3644,Z3644⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1102 22),(zp true [11,47,62] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u87 Z2828 87),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z315,(zp true [26,55] [16] 1 0 (by decide)),Z315,Z315⟩,⟨(R u90 Z1287 90),(zp true [19,28,62] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R Z3075 u64 64),(zp false [17,23,57] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1456,(zp true [28,31,47] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,17,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3413,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z957 u23 23),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2628,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩,⟨Z3708,(zp false [27,30,53] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1177 87),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2003,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2003,Z2003⟩,⟨(R Z2861 u64 64),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z344,(zp true [31,35] [32] 0 1 (by decide)),Z344,Z344⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u62 Z3176 62),(zp false [17,33,39] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z618,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u124 124),Z618,Z618⟩,⟨(R Z1514 u94 94),(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.1.1.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3496,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z3496,Z3496⟩⟩,⟨⟨Z993,(zp true [11,19,26] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2667,(zp false [9,23,53] [] 0 0 (by decide)),Z2667,Z2667⟩,⟨Z3759,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 9 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.1⟩,⟨Z1020,(zp true [11,28,35] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1837,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Z1837,Z1837⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z182,(zp true [14,28] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R u87 Z1199 87),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(zp false [3,5,23] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2886,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2886,Z2886⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1407,(zp true [26,31,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3263,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1599,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨Z2522,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,⟨Z3591,(zp false [23,33,39] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 61 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1041,(zp true [11,35,55] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1880,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨(R Z2809 u23 23),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [19,55] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1246,(zp true [19,26,31] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z2094,(zp false [3,17,20] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [47,55] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1433,(zp true [26,38,47] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3325,(zp false [20,23,30] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1615 87),(zp true [35,38,62] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3656,(zp false [24,27,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1106 22),(zp true [14,19,26] [] 0 0 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1946,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1946,Z1946⟩,⟨Z2834,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z329 87),(zp true [26,62] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1335 90),(zp true [19,31,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3105,(zp false [17,27,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1468,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1468,Z1468⟩,⟨(R (R Z2456 u46 46) u64 64),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3433,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨(R Z962 u23 23),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1656,(zp true [38,47,55] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2647,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2647,Z2647⟩,⟨Z3715,(zp false [27,39,53] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1181 87),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),Z2018,Z2018⟩,⟨Z2869,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2869,Z2869⟩⟩,⟨⟨Z380,(zp true [31,47] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1360,(zp true [19,38,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u62 (R Z3184 u46 46) 62) u64 64),(zp false [17,39,53] [] 0 0 (by decide)),(R (R u62 (R Z3184 u46 46) 62) u64 64),(R (R u62 (R Z3184 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1518,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z1518,Z1518⟩,⟨bk113.1.1.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3505,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z997,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z997,Z997⟩,⟨(R u42 Z1748 42),(zp false [5,18] [40] 1 0 (by decide)),(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨(R Z2676 u124 124),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3763,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 59 2 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨Z1027,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1027,Z1027⟩,⟨Z1843,(R (R (zp false [15,33] [40] 1 0 (by decide)) u16 16) u80 80),Z1843,Z1843⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z187,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z187,Z187⟩,⟨(R u22 Z1214 22),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2061,(zp false [3,9,23] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2890,(R (R (zp false [15,54,57] [] 0 0 (by decide)) u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R u42 Z463 42),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1411,(zp true [26,31,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3310,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3310,Z3310⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1603 87),(zp true [31,47,62] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3616,(zp false [23,39,51] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 62 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1083 87),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1885,Z1885⟩,⟨Z2815,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [26,31] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1275 u26 26),(zp true [19,26,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2099 u102 102),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [47,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1441 90),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk109.2.1.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3353,(zp false [20,23,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u124 124),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1621,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z1621,Z1621⟩,⟨bk49.2.1.2.1.1,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3675,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [7,35] [16] 1 0 (by decide)) u8 8),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1110 22),(zp true [14,19,38] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1959,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1959,Z1959⟩,⟨Z2844,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z333,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z333,Z333⟩,⟨(R u90 Z1342 90),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨Z599,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z599,Z599⟩,⟨Z1477,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨Z2475,(zp false [5,20,27] [] 0 0 (by decide)),Z2475,Z2475⟩,⟨Z3460,(zp false [20,30,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨(R u87 Z979 87),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2651,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2651,Z2651⟩,⟨Z3721,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [11,31] [32] 0 1 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1185 87),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2026,(zp false [51,53] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2874,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z392,(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),Z392,Z392⟩,⟨Z1371,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3235 u64 64),(zp false [17,53,54] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp true [31,35,38] [] 0 0 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3545,(zp false [23,27,39] [] 0 0 (by decide)),Z3545,Z3545⟩⟩,⟨⟨Z1001,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨(R (R Z1779 u102 102) u106 106),(zp false [5,53] [40] 1 0 (by decide)),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2681,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z2681,Z2681⟩,⟨Z3773,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 59 5 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.2⟩,⟨Z1031,(zp true [11,31,38] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1853,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z1853,Z1853⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z191,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z191,Z191⟩,⟨(R u87 Z1232 87),(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2080,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2080,Z2080⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u90 Z488 90),(R (R (zp true [37,59] [32] 0 0 (by decide)) u102 102) u124 124),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(zp true [26,35,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3314 u126 126),(zp false [18,39,51] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1607 87),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.1.2.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3632,(zp false [23,51,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1098 22),(zp true [11,38,55] [] 0 0 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1889,(zp false [18,54] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R u87 Z2820 87),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z275 78),(R (zp true [26,37] [32] 0 0 (by decide)) u102 102),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u90 Z1281 90),(zp true [19,28,35] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3047 u124 124),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1447,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,17,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3375,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z924 90),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1630,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3683,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [7,47] [16] 0 0 (by decide)) u8 8),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1114 22),(zp true [14,19,62] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R Z1967 u46 46),(zp false [27,54] [46] 0 1 (by decide)),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2852,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z340 87),(zp true [28,55] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1349 90),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1506,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨(R Z2484 u80 80),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3467,(zp false [20,39,51] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z989,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z989,Z989⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2660,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2660,Z2660⟩,⟨Z3737,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z174,(zp true [11,38] [32] 0 1 (by decide)),Z174,Z174⟩,⟨(R u87 Z1189 87),(zp true [14,28,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2044,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2044,Z2044⟩,⟨Z2878,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z402,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z402,Z402⟩,⟨Z1386,(zp true [26,28,35] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R u43 (R u42 Z2245 42) 43),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z3241,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z3241,Z3241⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1576,(zp true [31,35,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.2.1.1,(zp false [5,27,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3560,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3560,Z3560⟩⟩,⟨⟨Z1005,(zp true [11,26,35] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1784,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1784,Z1784⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3800,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 55 0 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨Z1016,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1016,Z1016⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z179,(zp true [11,62] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R u87 Z1196 87),(zp true [14,31,55] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2050,Z2050⟩,⟨Z2883,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [35,59] [16] 0 0 (by decide)) u124 124),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1397,(zp true [26,28,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3260,(zp false [18,23,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1585,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3581,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 7 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨Z1037,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),Z1037,Z1037⟩,⟨Z1862,(zp false [17,20] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2787,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1237 87),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2085,(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z2085,Z2085⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [38,55] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1430,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1430,Z1430⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3322,(zp false [20,23,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u87 Z1612 87),(zp true [35,38,47] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3652,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1103 22),(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u87 Z2829 87),(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z318,(zp true [26,55] [32] 0 1 (by decide)),Z318,Z318⟩,⟨Z1292,(zp true [19,31,35] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u42 (R Z2179 u41 41) 42),(zp false [3,20,23] [] 0 0 (by decide)),(R u42 (R Z2179 u41 41) 42),(R u42 (R Z2179 u41 41) 42)⟩,⟨Z3076,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3076,Z3076⟩⟩,⟨⟨Z559,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u102 102),Z559,Z559⟩,⟨(R Z1464 u124 124),(zp true [28,31,55] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3417,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z958 u23 23),(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2642,(zp false [6,27,53] [] 0 0 (by decide)),Z2642,Z2642⟩,⟨Z3710,(zp false [27,33,53] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z139,(R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u124 124),Z139,Z139⟩,⟨(R u87 Z1178 87),(zp true [14,26,38] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2006,Z2006⟩,⟨(R Z2866 u64 64),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1357 90),(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨bk107.1.2.2.1.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(zp false [17,33,51] [] 0 0 (by decide)),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R Z1515 u94 94),(zp true [28,47,55] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,23,27] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3498,(zp false [20,53,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z994,(zp true [11,19,28] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2670,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩,⟨Z3760,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 2 (by decide)),(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.1⟩,⟨Z1021,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1021,Z1021⟩,⟨Z1838,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),Z1838,Z1838⟩,⟨Z2734,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z184,(zp true [14,31] [16] 1 0 (by decide)),Z184,Z184⟩,⟨(R u87 Z1200 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,(zp false [3,5,27] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2887,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [35,62] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1408,(zp true [26,31,47] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,6,27] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3298,(zp false [18,27,39] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z724,(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),Z724,Z724⟩,⟨(R u87 Z1600 87),(zp true [31,38,62] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3613,(zp false [23,33,51] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨Z1881,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1881,Z1881⟩,⟨(R Z2810 u23 23),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1247,(zp true [19,26,35] [] 0 0 (by decide)),Z1247,Z1247⟩,⟨Z2095,(zp false [3,17,23] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨bk43.2.2.2.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [47,55] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R Z1435 u26 26),(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3326,(zp false [20,23,33] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u87 Z1616 87),(zp true [35,47,55] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3658,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1107 22),(zp true [14,19,28] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1949,(zp false [23,53] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2840,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z330,(zp true [28,31] [16] 1 0 (by decide)),Z330,Z330⟩,⟨(R u90 Z1336 90),(zp true [19,31,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(zp false [17,27,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1469,(zp true [28,35,38] [] 0 0 (by decide)),Z1469,Z1469⟩,⟨(R (R Z2457 u16 16) u46 46),(zp false [5,18,53] [] 0 0 (by decide)),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3434,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u87 Z967 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1658,(zp true [38,47,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨Z2648,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z2648,Z2648⟩,⟨Z3716,(zp false [27,51,53] [] 0 0 (by decide)),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1182 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2020,(zp false [30,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2870,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),Z2870,Z2870⟩⟩,⟨⟨Z382,(zp true [31,47] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1361,(zp true [19,47,55] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3211,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1521 22),(zp true [28,55,62] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3506,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z998,(zp true [11,19,38] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u42 Z1749 42),(zp false [5,24] [40] 1 0 (by decide)),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨(R Z2678 u124 124),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3764,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 8 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1028,(zp true [11,28,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1847,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Z1847,Z1847⟩,⟨(R u22 Z2750 22),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z188,(zp true [14,38] [32] 0 1 (by decide)),Z188,Z188⟩,⟨(R u22 Z1216 22),(zp true [14,35,62] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2063,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2063,Z2063⟩,⟨Z2891,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R u42 Z474 42),(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1412,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1412,Z1412⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R Z3311 u124 124) u126 126),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z1604,Z1604⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3618,(zp false [23,39,53] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1093 u86 86),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1886,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨Z2816,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z244,(zp true [26,35] [16] 1 0 (by decide)),Z244,Z244⟩,⟨(R Z1276 u26 26),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2101 u102 102),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1442 90),(zp true [26,47,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2328 109),(zp false [5,17,27] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3355,(zp false [20,23,54] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨Z883,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨Z1625,(zp true [35,55,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3677,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1111 22),(zp true [14,19,47] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1962,(zp false [24,53] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2846,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z334 87),(zp true [28,38] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1343 90),(zp true [19,35,38] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 (R Z2225 u41 41) 43),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z605,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z605,Z605⟩,⟨Z1489,(zp true [28,35,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨Z2478,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨Z3462,(zp false [20,33,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨(R u87 Z980 87),(zp true [11,14,28] [] 0 0 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1673 u94 94),(zp true [47,55,62] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2652,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2652,Z2652⟩,⟨Z3722,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [11,35] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1186 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,(zp false [51,53] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2875,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z395,(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),Z395,Z395⟩,⟨Z1383,(zp true [19,55,62] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2242,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2242,Z2242⟩,⟨(R Z3236 u64 64),(zp false [17,53,57] [] 0 0 (by decide)),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1572,(zp true [31,35,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3553,(zp false [23,27,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z1002,(zp true [11,19,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1780 u102 102),(zp false [5,57] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3793,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 0 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨Z1032,(zp true [11,31,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1856,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z1856,Z1856⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z192,(zp true [14,62] [32] 0 1 (by decide)),Z192,Z192⟩,⟨(R u87 Z1233 87),(zp true [14,38,55] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2081,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2081,Z2081⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [37,59] [32] 0 1 (by decide)) u102 102) u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1420,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3315 u124 124),(zp false [18,39,53] [] 0 0 (by decide)),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1608,Z1608⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3633,(zp false [23,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1099 22),(zp true [11,38,62] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1890,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z1890,Z1890⟩,⟨Z2821,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z284 78),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u90 Z1283 90),(zp true [19,28,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u42 Z2175 42),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z3067,(zp false [17,23,51] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u90 Z1450 90),(zp true [28,31,35] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3388,(zp false [20,27,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z929 90),(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u102 102) u124 124),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1636,(R (R (zp true [37,38,59] [] 0 0 (by decide)) u102 102) u124 124),Z1636,Z1636⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3684,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1115 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z1968 u46 46),(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2853,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z341,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z341,Z341⟩,⟨(R u90 Z1353 90),(zp true [19,35,62] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk107.2.1.1.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z615,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z615,Z615⟩,⟨Z1507,(R (R (zp true [28,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1507,Z1507⟩,⟨(R Z2485 u80 80),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3488,(zp false [20,39,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z990,(zp true [11,14,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,18] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2661,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2661,Z2661⟩,⟨Z3739,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z175,(zp true [11,47] [32] 0 1 (by decide)),Z175,Z175⟩,⟨(R u87 Z1190 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2046,(zp false [53,54] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2879,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R Z403 u80 80),(zp true [35,38] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1388,Z1388⟩,⟨(R u43 (R u42 Z2246 42) 43),(zp false [3,39,51] [] 0 0 (by decide)),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨Z3242,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1578,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1578,Z1578⟩,⟨bk113.1.2.1.1.1,(zp false [5,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3572,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩,⟨⟨Z1006,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1006,Z1006⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3821,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 55 2 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1018,(zp true [11,26,62] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z180,(zp true [14,26] [16] 1 0 (by decide)),Z180,Z180⟩,⟨(R u87 Z1197 87),(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2051,(zp false [3,5,17] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2884,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [35,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1398,(zp true [26,31,35] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3261,(zp false [18,23,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1588,(zp true [31,38,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3585,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 61 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z1038,(zp true [11,35,38] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1870,(zp false [17,23] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨Z2790,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z2790,Z2790⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [19,38] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1244,(zp true [14,55,62] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨Z2092,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2092,Z2092⟩,⟨Z2999,(zp false [17,20,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z512,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z512,Z512⟩,⟨Z1431,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1431,Z1431⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3323,(zp false [20,23,27] [] 0 0 (by decide)),Z3323,Z3323⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1613 87),(zp true [35,38,55] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3653,(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [7,28] [16] 0 0 (by decide)) u8 8),Z88,Z88⟩,⟨(R u22 Z1104 22),(zp true [11,55,62] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R Z1939 u102 102),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u87 Z2831 87),(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1293,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨bk43.1.2.2.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R Z3077 u64 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z565,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z565,Z565⟩,⟨Z1466,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1466,Z1466⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,18,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3418,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2645,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2645,Z2645⟩,⟨Z3712,(zp false [27,33,57] [] 0 0 (by decide)),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u124 124),Z141,Z141⟩,⟨(R u87 Z1179 87),(zp true [14,26,47] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2015,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2015,Z2015⟩,⟨Z2867,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,27,53] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R Z1516 u94 94),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3500,(zp false [20,53,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z995,(zp true [11,19,31] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1731,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1731,Z1731⟩,⟨Z2673,(zp false [9,27,53] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3761,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 59 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1023,(zp true [11,28,47] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1840,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),Z1840,Z1840⟩,⟨(R u62 Z2742 62),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z185,(zp true [14,31] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1201,(zp true [14,35,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2057,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2888,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z455,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z455,Z455⟩,⟨Z1409,(zp true [26,31,55] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3299,(zp false [18,27,51] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1601,(zp true [31,47,55] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3614,(zp false [23,33,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 6 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1068 u23 23),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,(zp false [17,51] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R Z2811 u23 23),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1253 u86 86),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R Z2096 u102 102),(zp false [3,17,27] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1437 u26 26),(zp true [26,38,62] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [5,17,18] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3339,(zp false [20,23,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1617,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨Z2574,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2574,Z2574⟩,⟨Z3672,(zp false [24,51,53] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u22 Z1108 22),(zp true [14,19,31] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1955,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z1955,Z1955⟩,⟨Z2841,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z331,(zp true [28,31] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u90 Z1337 90),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨Z589,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z589,Z589⟩,⟨Z1471,(zp true [28,35,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(zp false [5,20,23] [] 0 0 (by decide)),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3437,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u87 Z968 87),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1660,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z1660,Z1660⟩,⟨Z2649,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z2649,Z2649⟩,⟨Z3718,(zp false [27,53,54] [] 0 0 (by decide)),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [11,14] [32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1183 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2021,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2021,Z2021⟩,⟨Z2871,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z383,(zp true [31,55] [16] 1 0 (by decide)),Z383,Z383⟩,⟨Z1362,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1362,Z1362⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3232 u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u62 Z1523 62),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3524,(zp false [23,24,53] [] 0 0 (by decide)),Z3524,Z3524⟩⟩,⟨⟨Z999,(zp true [11,19,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1754,(zp false [5,27] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2679 u124 124),(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3765,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 59 3 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1029,(zp true [11,31,35] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1849,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Z1849,Z1849⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨Z189,(zp true [14,47] [32] 0 1 (by decide)),Z189,Z189⟩,⟨Z1219,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1219,Z1219⟩,⟨Z2066,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z2066,Z2066⟩,⟨bk49.2.2.2.1.1,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [37,59] [16] 0 0 (by decide)) u102 102) u124 124),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(zp true [26,35,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R Z3312 u124 124) u126 126),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z750,(R (zp true [7,28,55] [] 0 0 (by decide)) u8 8),Z750,Z750⟩,⟨Z1605,(zp true [31,55,62] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3619,(zp false [23,39,54] [] 0 0 (by decide)),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1096 22),(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1887,(zp false [18,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u87 Z2817 87),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z247,(zp true [26,35] [32] 0 1 (by decide)),Z247,Z247⟩,⟨(R Z1278 u26 26),(zp true [19,26,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1444,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3357,(zp false [20,23,57] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1626,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),Z1626,Z1626⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3680,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u102 102),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1112 22),(zp true [14,19,55] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z1964 u46 46),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2847,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z335,(zp true [28,47] [16] 1 0 (by decide)),Z335,Z335⟩,⟨(R u90 Z1347 90),(zp true [19,35,47] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1490,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1490,Z1490⟩,⟨Z2482,(zp false [5,20,33] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3463,(zp false [20,33,51] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z981 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2653,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2653,Z2653⟩,⟨Z3733,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [11,37] [16] 1 0 (by decide)) u102 102),Z172,Z172⟩,⟨(R u87 Z1187 87),(zp true [14,28,55] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2035,(zp false [51,54] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨Z2876,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z400 u80 80),(zp true [31,62] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1384,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1384,Z1384⟩,⟨(R u43 (R u42 Z2243 42) 43),(zp false [3,33,51] [] 0 0 (by decide)),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨Z3238,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3238,Z3238⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1573,(zp true [31,35,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3555,(zp false [23,27,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨Z1003,(zp true [11,26,28] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R Z1781 u106 106),(zp false [6,20] [46] 0 1 (by decide)),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3794,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(m.conC 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1033,(zp true [11,31,55] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1858,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80),Z1858,Z1858⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z193,(zp true [19,26] [16] 1 0 (by decide)),Z193,Z193⟩,⟨(R u87 Z1234 87),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2082,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2082,Z2082⟩,⟨Z2946,(zp false [17,18,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,(zp true [26,35,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z3316 u124 124) u126 126),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1609 87),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3635,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1100 22),(zp true [11,47,55] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk45.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u87 Z2822 87),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(zp true [26,38] [32] 0 1 (by decide)),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1284 90),(zp true [19,28,55] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R Z3073 u64 64),(zp false [17,23,53] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u90 Z1451 90),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,17,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3390,(zp false [20,27,57] [] 0 0 (by decide)),Z3390,Z3390⟩⟩,⟨⟨(R Z932 u86 86),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1646 u16 16),(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3691,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1175 87),(zp true [14,26,31] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1969 u46 46),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2856,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u87 Z342 87),(zp true [28,62] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1510,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1510,Z1510⟩,⟨(R Z2486 u80 80),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3489,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z991,(zp true [11,14,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2664,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2664,Z2664⟩,⟨Z3756,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,55] [16] 1 0 (by decide)),Z176,Z176⟩,⟨(R u87 Z1191 87),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2047,(zp false [53,57] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2880,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z404 u80 80),(zp true [35,47] [16] 1 0 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,(zp true [26,28,47] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3244,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1579,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1579,Z1579⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3574,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3574,Z3574⟩⟩,⟨⟨Z1007,(zp true [11,26,38] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3823,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
