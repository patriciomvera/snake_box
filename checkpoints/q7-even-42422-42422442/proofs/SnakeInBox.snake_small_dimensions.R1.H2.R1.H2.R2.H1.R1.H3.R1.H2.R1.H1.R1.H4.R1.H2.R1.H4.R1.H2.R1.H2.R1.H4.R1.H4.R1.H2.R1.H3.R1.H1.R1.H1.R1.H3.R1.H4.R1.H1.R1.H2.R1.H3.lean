import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s13875 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 15973220462) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1466539) (lf 7852679219) (lf 927820696397660176)) (node (lf 5301854223) (lf 123709085573321) (lf 3277077) (lf 1008898681950502940)) (node (lf 1269907) (lf 1007709) (lf 3506545) (lf 1144001175227432990)) (node (lf 128654337392778) (lf 16443613413) (lf 900827139132686376) (lf 14966390792))) (node (node (node (lf 4630683653) (lf 101166210285606) (lf 4630683653) (lf 4630683653)) (lf 17047216286) (lf 8523817079) (lf 711652306961285144)) (node (lf 720655664502898824) (lf 102762974726248130400632900) (lf 3490079) (lf 1117002666804314140)) (node (lf 8191210140077751713934) (lf 9224371956932425629850) (lf 3383707) (lf 524332)) (node (lf 368657) (lf 136905372803301) (lf 13423370312) (lf 14966734898))) (node (node (lf 1122313) (lf 98531217785703672605851654) (lf 136905775456441) (lf 1080947480969183256)) (node (lf 14295408773) (lf 103367511432038938879508502) (lf 3342661) (lf 131949717749788)) (node (lf 88255274378863047984037892) (lf 1826975) (lf 734173610880778264) (lf 1008922871206674496)) (node (lf 1515699) (lf 13429734148749317144620) (lf 17047249022) (lf 8781397851398063046664))) (node (node (lf 7379454317793767399558) (lf 100949364644900102929465414) (lf 2089087) (lf 927825094444171288)) (node (lf 10330573028832560988168) (lf 8120967257) (lf 3440987) (lf 86869740617758)) (node (lf 7046766631) (lf 1925351) (lf 1597468) (lf 14228095060)) (node (lf 1515577) (lf 9372026984762366017742) (lf 1008885487810871312) (lf 93467883945996)))) (node (node (node (node (lf 1597573) (lf 8781397866791225835556) (lf 1597573) (lf 1597573)) (lf 1564735) (lf 68727329415253) (lf 9150666003643397701648)) (node (lf 711647915559436422) (lf 132506252353737) (lf 3473689) (lf 123151745122332)) (node (lf 1279072873654468620) (lf 679963) (lf 3424633) (lf 954855485616947240)) (node (lf 3020201997) (lf 6912794663) (lf 1116985077504344104) (lf 122606285127700))) (node (node (node (lf 11074084997) (lf 8707718980185845383210) (lf 11074084997) (lf 11074084997)) (lf 565315) (lf 1040503) (lf 7822131139562495524888)) (node (lf 3422740499) (lf 8117540287063797563540) (lf 3162419) (lf 14227767324)) (node (lf 123705863905425) (lf 6510321693) (lf 3506559) (lf 1080987063388209196)) (node (lf 532497) (lf 132506789159081) (lf 1144024269602144328) (lf 16376389748))) (node (node (lf 84122371432583) (lf 57729259987013) (lf 9187586568371679461560) (lf 1008889885857677336)) (node (lf 204823) (lf 2023635) (lf 3457359) (lf 92369580261406)) (node (lf 335911) (lf 1585320401457348688) (lf 13087473688) (lf 1117015860944044096)) (node (lf 1515685) (lf 16108069092) (lf 131952335093872) (lf 104462731952136))) (node (node (lf 13624270987) (lf 100949364644899552838074382) (lf 14093884494345342271550) (lf 9150666008041444212760)) (node (lf 7969714099905612644488) (lf 8120901657) (lf 3440993) (lf 131951999451166)) (node (lf 7046766629) (lf 1925283) (lf 123156241842204) (lf 139653010145376)) (node (lf 3825541145) (lf 1144046262788341966) (lf 8855148803294062952464) (lf 134149948997646)))) (node (node (node (node (lf 1335435) (lf 8707628904894762926116) (lf 1335435) (lf 1335435)) (lf 4362592287) (lf 16712114419) (lf 9372062961325334003728)) (node (lf 1187857) (lf 1080978823360086160) (lf 3391773) (lf 109955995140124)) (node (lf 10551960982613777399830) (lf 104576584825608356753915930) (lf 3539321) (lf 116559507521576)) (node (lf 516139) (lf 16577781927) (lf 1335360) (lf 122607493185586))) (node (node (node (lf 1006706695) (lf 130855843250256) (lf 1006706695) (lf 1006706695)) (lf 1663171) (lf 17114783987) (lf 9371657641756916432920)) (node (lf 46731190542357) (lf 729159) (lf 3506487) (lf 1015836)) (node (lf 123156108083344) (lf 15101305045) (lf 107212047613968) (lf 954873077803057216)) (node (lf 4362444817) (lf 7315742795) (lf 14227767363) (lf 8559955857719852957704))) (node (node (lf 92919001391241) (lf 99135754527523827993837576) (lf 8523833451) (lf 8265042148516679974936)) (node (lf 10268893319) (lf 2023575) (lf 3391829) (lf 1008893184392396830)) (node (lf 1035920284480454790) (lf 8302034753247350751392) (lf 1144021517937393688) (lf 136347764326464)) (node (lf 2007205) (lf 7584211023) (lf 139651063988348) (lf 765699906978791436))) (node (node (lf 79174300680324) (lf 8781650092566125297806) (lf 1148555359906676926) (lf 1143997876692549656)) (node (lf 7969822190145161560200) (lf 14564368537) (lf 3539297) (lf 8265096195010743402526)) (node (lf 7046766601) (lf 7852630117) (lf 756694358199435294) (lf 139654620758136)) (node (lf 66524279021593) (lf 7584194641) (lf 1008885487811002384) (lf 11007164452)))) (node (node (node (node (lf 7158066364012550996100) (lf 8707718976887310499876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1040447) (lf 16712114389) (lf 10200776728)) (node (lf 114908697059465) (lf 1990867) (lf 3359007) (lf 8322023452)) (node (lf 105014166282391) (lf 1810587) (lf 3416479) (lf 9371954888128416448552)) (node (lf 909351) (lf 66528037642281) (lf 123156241842240) (lf 1826976))) (node (node (lf 11208302727) (lf 1026930679425286276) (lf 13872496543863466164312) (lf 756688308603781144)) (node (lf 117108257235091) (lf 778263) (lf 3440961) (lf 1008922871206674460)) (node (lf 1351843) (lf 778271) (lf 1008895936393117712) (lf 16107044928)) (node (lf 7583834129) (lf 16040943819) (lf 16644595832) (lf 8781388844198808289288))) (node (node (lf 6198790635083801870468) (lf 8560262142083443769540) (lf 1711436586065756268) (lf 116558433779736)) (node (lf 1253401) (lf 5973385289) (lf 3359063) (lf 954849988058808350)) (node (lf 22542605918217) (lf 106994141370981130044981282) (lf 4295254044) (lf 139651802185806)) (node (lf 11437512784544570687526) (lf 140203907735783) (lf 9150269686876188377104) (lf 8707601870102859120652))) (node (node (lf 9664831620) (lf 53331750412361) (lf 3260675) (lf 954849988058529820)) (node (lf 2080595979) (lf 16711885001) (lf 3178861) (lf 9150666011339979096094)) (node (lf 1044936279962468516) (lf 15906709733) (lf 927831144039825438) (lf 9372026976508780085344)) (node (lf 136901614182553) (lf 132507057856721) (lf 116557896908816) (lf 12349341752))))) (node (node (node (node (node (lf 1106053) (lf 16375873652) (lf 1106053) (lf 1106053)) (lf 1400987) (lf 9224480056519836713138) (lf 8855446040869469945872)) (node (lf 87420906365067) (lf 132506252353743) (lf 3375385) (lf 109955994976284)) (node (lf 1279038238836817932) (lf 761883) (lf 3178869) (lf 11274649640)) (node (lf 3020251173) (lf 15906676933) (lf 13087604776) (lf 122606285062156))) (node (node (node (lf 4630814725) (lf 104464745218086) (lf 4630814725) (lf 4630814725)) (lf 4362592313) (lf 991351) (lf 711652308303462424)) (node (lf 936836693155233928) (lf 102762089264516544363790356) (lf 3522847) (lf 109959484866588)) (node (lf 88521357598865) (lf 1810525) (lf 3408255) (lf 1117002666804314156)) (node (lf 925741) (lf 132506789388489) (lf 954873085252239432) (lf 14966784056))) (node (node (lf 22541666230281) (lf 13893181639) (lf 1121531563521933528) (lf 1116976278525018136)) (node (lf 954846693886673028) (lf 1777863) (lf 3293511) (lf 136347764326428)) (node (lf 10773348921001831055364) (lf 1843297) (lf 89620398571544) (lf 1080980466318344256)) (node (lf 1466533) (lf 131957302051044) (lf 1080980471888609364) (lf 6789203534629336137736))) (node (node (lf 7379454317793767399556) (lf 100948774286038799349235726) (lf 14093884496544902529118) (lf 8855446045267516456984)) (node (lf 10330573028832560971784) (lf 6510288921) (lf 3318163) (lf 900806795214782494)) (node (lf 57727112241161) (lf 1892547) (lf 116559171977244) (lf 139652204838996)) (node (lf 4362543145) (lf 1144046262788374758) (lf 79173158928400) (lf 10738581518)))) (node (node (node (node (lf 1138823) (lf 91270471270436) (lf 1138823) (lf 1138823)) (lf 532543) (lf 68727597867093) (lf 1080943083728535568)) (node (lf 7600770206283894702214) (lf 123709085524113) (lf 3490073) (lf 136347495268380)) (node (lf 1279072873654419468) (lf 1007691) (lf 3449251) (lf 1008898681950699560)) (node (lf 7315234853) (lf 16040927463) (lf 107213659013160) (lf 14966489108))) (node (node (node (lf 13221568645) (lf 104465013653546) (lf 13221568645) (lf 13221568645)) (lf 581699) (lf 16712130803) (lf 8264852997332330070040)) (node (lf 3422773267) (lf 9003002018649834406036) (lf 3326259) (lf 15033171996)) (node (lf 88521290481808) (lf 8389369941) (lf 3539327) (lf 1144037459110920236)) (node (lf 925761) (lf 136904835670185) (lf 13826023502) (lf 6051198663690790535176))) (node (node (lf 92919001325703) (lf 40136939708425) (lf 1121531562716496056) (lf 1080947480969347096)) (node (lf 253975) (lf 1728663) (lf 3490127) (lf 8264898036627138740254)) (node (lf 92370185240710) (lf 1585320401457315920) (lf 954870333587488792) (lf 123153624596544)) (node (lf 1515669) (lf 1957999) (lf 131954482577520) (lf 8781695088973470040072))) (node (node (lf 13624500363) (lf 131405532717199) (lf 115457101795695841518534718) (lf 1080947481775046680)) (node (lf 7969822190145161576596) (lf 15101272277) (lf 3473761) (lf 136350046027806)) (node (lf 57727112224777) (lf 1990851) (lf 123158389325852) (lf 136355548954736)) (node (lf 8120639529) (lf 1144045712696983758) (lf 711647914283483152) (lf 10738630676)))) (node (node (node (node (lf 1597579) (lf 93469494558756) (lf 1597579) (lf 1597579)) (lf 8523358271) (lf 16443662549) (lf 1143993478646038544)) (node (lf 1140973581) (lf 696403) (lf 3440925) (lf 524316)) (node (lf 10551960982613777399822) (lf 1810643) (lf 3187075) (lf 11275305000)) (node (lf 352271) (lf 15503777959) (lf 1597504) (lf 127558315409512))) (node (node (node (lf 4764803079) (lf 134156391448686) (lf 4764803079) (lf 4764803079)) (lf 1613893) (lf 17114783975) (lf 92369177608216)) (node (lf 10182728842672787832836) (lf 974937) (lf 3350935) (lf 17046683676)) (node (lf 303139) (lf 794719) (lf 878294295977984016) (lf 13825065024)) (node (lf 7583834157) (lf 7449960523) (lf 14228676692) (lf 9002677715489687502856))) (node (node (lf 110511187435657) (lf 128107132035269) (lf 17114816755) (lf 8855337958876459368472)) (node (lf 10671546515) (lf 9076798002143725928598) (lf 3424597) (lf 1116979577059901470)) (node (lf 126455045701766) (lf 1013431976714764448) (lf 89620801110044) (lf 116561655005256)) (node (lf 2007189) (lf 8523735143) (lf 684626311150501904) (lf 10738565132))) (node (node (lf 79174300680324) (lf 8781650092566125265038) (lf 1148553160883421374) (lf 86864371630108)) (node (lf 2080612379) (lf 15101272265) (lf 3162467) (lf 8855446048566051340318)) (node (lf 128104447402121) (lf 7852564549) (lf 900809546275553310) (lf 17046683772)) (node (lf 12416524441) (lf 13577312605488510992464) (lf 1116971880478507024) (lf 828753601639153702)))) (node (node (node (node (lf 1409359877) (lf 8781695104366632828964) (lf 1409359877) (lf 1409359877)) (lf 8523341855) (lf 16443547861) (lf 1008889885857382424)) (node (lf 88520417976457) (lf 1728659) (lf 3408159) (lf 139646432968732)) (node (lf 105014166282383) (lf 2056403) (lf 3441021) (lf 9150666016837537234984)) (node (lf 909327) (lf 66527500509225) (lf 123158389325888) (lf 14966620196))) (node (node (lf 11208351879) (lf 1026937276495052932) (lf 13872496543863466033208) (lf 9371702677753190219800)) (node (lf 10268876933) (lf 974919) (lf 3506497) (lf 1117015860944044060)) (node (lf 1368227) (lf 1843423) (lf 107212048400400) (lf 16643981376)) (node (lf 1378164161560985618) (lf 16040943787) (lf 1335420) (lf 90169080578056))) (node (node (lf 7379382255801213173892) (lf 7969930299079227113608) (lf 1711436586065756252) (lf 136349643374616)) (node (lf 10330428896601853558792) (lf 8120901717) (lf 3424599) (lf 1008893184392560670)) (node (lf 57727112241189) (lf 1925349) (lf 10939269148) (lf 123159530176596)) (node (lf 11437512784544570687510) (lf 140203907735759) (lf 711647907975233552) (lf 90169349013516))) (node (node (lf 1171471) (lf 44535523123217) (lf 3514795) (lf 1008893184392282140)) (node (lf 10671579283) (lf 14564270233) (lf 3285391) (lf 1080950780309930014)) (node (lf 1044928033423917192) (lf 16443580645) (lf 1008895937332641822) (lf 1144037459111149664)) (node (lf 136351858360472) (lf 1085498367919587536) (lf 131951059927056) (lf 12751994942))))) (node (node (node (node (node (lf 1138821) (lf 6789149506826970382372) (lf 1138821) (lf 1138821)) (lf 2056363) (lf 2007157) (lf 1008885489690476560)) (node (lf 87420906365063) (lf 123709085573265) (lf 3408153) (lf 360476)) (node (lf 10478164980977407000588) (lf 680011) (lf 3375481) (lf 900812289283194920)) (node (lf 3020251149) (lf 16443547845) (lf 1008898686447255592) (lf 14966423564))) (node (node (node (lf 9463472261) (lf 114360350015526) (lf 9463472261) (lf 9463472261)) (lf 175926223028280) (lf 8523800691) (lf 7379409281792660979736)) (node (lf 936836693155217544) (lf 102762974726248130400632852) (lf 3178789) (lf 1144024264971190300)) (node (lf 123705863954585) (lf 6510321749) (lf 3441023) (lf 1015852)) (node (lf 532521) (lf 136905372803273) (lf 1008916278633300040) (lf 14966833214))) (node (node (lf 40133852274697) (lf 8486430125394151096454) (lf 1121531563521933496) (lf 10201071640)) (node (lf 1237015) (lf 2023641) (lf 3457353) (lf 139646433460252)) (node (lf 10773348923200854310916) (lf 12986944728738600517712) (lf 107212584779800) (lf 116556554731584)) (node (lf 1466517) (lf 131957302051044) (lf 116561319788628) (lf 8560117987306438590472))) (node (node (lf 9597722763) (lf 100949364644900102929465358) (lf 14093884496544902398014) (lf 1008889887736987672)) (node (lf 101715631349897) (lf 8120901705) (lf 3375457) (lf 116558836432926)) (node (lf 3825541157) (lf 1892515) (lf 116561319460892) (lf 136354475212896)) (node (lf 4362543129) (lf 1080995317913796814) (lf 1143993478645252112) (lf 8781505941087655018510)))) (node (node (node (node (lf 1335431) (lf 6789167521225479897124) (lf 1335431) (lf 1335431)) (lf 4362592287) (lf 68727329300565) (lf 9372026932528314974224)) (node (lf 927820697673220230) (lf 132505178546321) (lf 3522841) (lf 8321859612)) (node (lf 1302559) (lf 614427) (lf 3473785) (lf 92367298756648)) (node (lf 7315234829) (lf 15638257831) (lf 123156241842220) (lf 122606553661476))) (node (node (node (lf 13221666949) (lf 104465953177656) (lf 13221666949) (lf 13221666949)) (lf 1614019) (lf 17114800375) (lf 8855148807692109463576)) (node (lf 7748434236364146507923) (lf 9002984002601856041108) (lf 3359031) (lf 16107044892)) (node (lf 123156108132504) (lf 6241820701) (lf 1597475) (lf 1117024657037197356)) (node (lf 925713) (lf 9150666052579048063176) (lf 14227767331) (lf 6567707497755597504520))) (node (node (lf 84122371432581) (lf 57729259986953) (lf 1121530463204868280) (lf 1116976278525181976)) (node (lf 10268893331) (lf 2023623) (lf 3539279) (lf 756691607138664478)) (node (lf 126455112851618) (lf 123709622460577) (lf 1008895936929988632) (lf 1144037459110920256)) (node (lf 2007225) (lf 69826572574799) (lf 1144046259834699888) (lf 130851011411976))) (node (node (lf 1155085) (lf 8781650092566125297862) (lf 1148555360443678942) (lf 9372026936926361485336)) (node (lf 7969822186296669536392) (lf 14564368585) (lf 3490145) (lf 10604216350)) (node (lf 3825541129) (lf 8929278100447367282850) (lf 13087244316) (lf 16107143280)) (node (lf 8120639513) (lf 1974385) (lf 756683906530738192) (lf 747687708834709540)))) (node (node (node (node (lf 1335443) (lf 8560118002699601379364) (lf 1335443) (lf 1335443)) (lf 69823350956063) (lf 136905641205973) (lf 83565836730392)) (node (lf 79724190736521) (lf 1745107) (lf 3490077) (lf 123151745286172)) (node (lf 10551960982613777367054) (lf 1810635) (lf 3375485) (lf 139649252048936)) (node (lf 516135) (lf 1908841) (lf 116559171977280) (lf 134155385176180))) (node (node (lf 4764852231) (lf 11953940565910645915652) (lf 1144050661371822310) (lf 8264898033328603856920)) (node (lf 10182981046450943836164) (lf 729111) (lf 3375425) (lf 954876376337989660)) (node (lf 319523) (lf 778319) (lf 107212047908880) (lf 14227767360)) (node (lf 7583834153) (lf 16040960235) (lf 15033983072) (lf 10738532360))) (node (node (lf 110512261177481) (lf 128106595131529) (lf 17114816747) (lf 900803496679899160)) (node (lf 10671546503) (lf 1777753) (lf 3490133) (lf 1144001175226777630)) (node (lf 1384489) (lf 1013431976714698912) (lf 92369915805724) (lf 13422788680)) (node (lf 16443023509) (lf 8523735119) (lf 8264825971336519286800) (lf 6272631652368769122316))) (node (node (lf 9664831626) (lf 8781650092016033906830) (lf 9408965512754617893054) (lf 86865713807388)) (node (lf 1946378259) (lf 16711950553) (lf 3342691) (lf 1008893186271871006)) (node (lf 128104447385737) (lf 7852564517) (lf 10940039198) (lf 1080977168588996686)) (node (lf 16711622825) (lf 132507192107241) (lf 900799095143661584) (lf 11141382182)))) (node (node (node (node (lf 2483134469) (lf 93469628776486) (lf 2483134469) (lf 2483134469)) (lf 8523341855) (lf 1117027414004498644) (lf 83571205439512)) (node (lf 114909770817677) (lf 1744981) (lf 3440927) (lf 13422362652)) (node (lf 8191075032088930599054) (lf 2056395) (lf 3506557) (lf 1116985074887098408)) (node (lf 368681) (lf 108807456308923179341512744) (lf 13087244352) (lf 14966636582))) (node (node (lf 11208417415) (lf 1630279) (lf 13872496543862660726840) (lf 900803493190008856)) (node (lf 117108257235077) (lf 581655) (lf 3522881) (lf 123153624596508)) (node (lf 1400995) (lf 1827023) (lf 1144021517400522768) (lf 1015872)) (node (lf 1466515) (lf 15772246187) (lf 1597564) (lf 6789149491433807593480))) (node (node (lf 7379454313395251101828) (lf 8560262142083443769480) (lf 1711436586065690716) (lf 10201563160)) (node (lf 10330573011789929414664) (lf 5973385241) (lf 3490135) (lf 1080950779504230430)) (node (lf 3825541159) (lf 1876163) (lf 13086752796) (lf 131955623329876)) (node (lf 11437512781245633052694) (lf 140203773485263) (lf 79169132396560) (lf 6789167508031340363788))) (node (node (lf 43432789811215) (lf 62128917192783) (lf 3547567) (lf 86869740339228)) (node (lf 10671579275) (lf 16711884953) (lf 3408241) (lf 9372026940224896368670)) (node (lf 1044936279962468488) (lf 15638241477) (lf 89620801880094) (lf 1144046255204171888)) (node (lf 1564851) (lf 132507124957392) (lf 9664692240) (lf 13154648132))))) (node (node (node (node (node (lf 1335429) (lf 8560036937906308562980) (lf 1335429) (lf 1335429)) (lf 1126004372394033306) (lf 66528306159701) (lf 9371954874934276915216)) (node (lf 113810124972175) (lf 132505178595473) (lf 3424537) (lf 116553870049308)) (node (lf 1279072873654468628) (lf 1007699) (lf 3408249) (lf 11274813480)) (node (lf 7315234859) (lf 15369543845) (lf 1080956280485314600) (lf 14966439950))) (node (node (node (lf 10000343173) (lf 8781695105466144456742) (lf 10000343173) (lf 10000343173)) (lf 1597507) (lf 8523800679) (lf 86871619387416)) (node (lf 3422724115) (lf 9003002018649834406084) (lf 3326245) (lf 13825064988)) (node (lf 123705863954577) (lf 8389402717) (lf 3473791) (lf 17046683692)) (node (lf 335889) (lf 136905372803241) (lf 109964250021960) (lf 15571083368))) (node (node (lf 40134926082057) (lf 1646665) (lf 1121531563521802424) (lf 954846689523925016)) (node (lf 2080579607) (lf 1777815) (lf 3359055) (lf 756691603112132638)) (node (lf 1026913085091496068) (lf 1585320401457348696) (lf 10939990040) (lf 1080987063388209216)) (node (lf 2007219) (lf 16108069098) (lf 1144030866671910996) (lf 101164197019656))) (node (node (lf 11476787339) (lf 100949364644900102929432590) (lf 14093884496544365527102) (lf 9371954879332323426328)) (node (lf 6789122479188201341064) (lf 5973286937) (lf 3408225) (lf 123155906297886)) (node (lf 2751766537) (lf 1925315) (lf 123151745048604) (lf 15033401440)) (node (lf 8120705081) (lf 1144046262788374734) (lf 86871082516496) (lf 104463134605326)))) (node (node (node (node (lf 1597575) (lf 7010528450110397169700) (lf 1597575) (lf 1597575)) (lf 8523358271) (lf 13724936103172250681444) (lf 1116971880747565072)) (node (lf 927828394254614662) (lf 132506252353681) (lf 3375389) (lf 139646432804892)) (node (lf 10551960965571011592206) (lf 1007643) (lf 3506553) (lf 900812292772921384)) (node (lf 352295) (lf 16040911015) (lf 109964249595968) (lf 122606687879206))) (node (node (node (lf 13221798021) (lf 130855037943876) (lf 13221798021) (lf 13221798021)) (lf 1630403) (lf 16712130791) (lf 711652312329994264)) (node (lf 1220629) (lf 9003002017000365523092) (lf 3424567) (lf 16643981340)) (node (lf 123156108132496) (lf 8389369885) (lf 878285499884830736) (lf 13422362688)) (node (lf 7583670313) (lf 8855486620552901755048) (lf 14228414548) (lf 6789068426640514777096))) (node (node (lf 92919001325701) (lf 44535120437257) (lf 8523849851) (lf 7822320290746845429784)) (node (lf 10671562903) (lf 1630359) (lf 3375445) (lf 9371702681051725103134)) (node (lf 1035920284480454790) (lf 1013431976714764496) (lf 107212585271320) (lf 131949717749824)) (node (lf 1351829) (lf 8523751535) (lf 136350381604984) (lf 738678309214519308))) (node (node (lf 24740957921293) (lf 8191291231262545068174) (lf 1148555360443547838) (lf 1116976278794076184)) (node (lf 7969822190145161576584) (lf 16711885013) (lf 3514795) (lf 139648580960286)) (node (lf 7046897705) (lf 7852597349) (lf 139651063988252) (lf 139654083887216)) (node (lf 66524816023577) (lf 7584211025) (lf 756683910557270032) (lf 765702107344224292)))) (node (node (node (node (lf 1597587) (lf 101166076067876) (lf 1597587) (lf 1597587)) (lf 516127) (lf 16712114405) (lf 83567178907672)) (node (lf 88520417992845) (lf 1728707) (lf 3522845) (lf 131948912050204)) (node (lf 86441664369572064459407374) (lf 2056413) (lf 3391869) (lf 8265096200508301541416)) (node (lf 319503) (lf 66528037642313) (lf 116561319460928) (lf 1310803))) (node (node (lf 9597689991) (lf 954873085387358340) (lf 2039929) (lf 8855193843688383250456)) (node (lf 10268876947) (lf 974931) (lf 3408193) (lf 1117005965339246620)) (node (lf 417827) (lf 1040479) (lf 13087408144) (lf 15033172032)) (node (lf 7583637521) (lf 16846282987) (lf 16107724912) (lf 6789140484234552836104))) (node (node (lf 110512261243017) (lf 128107132035209) (lf 2089211) (lf 9371846792941266337816)) (node (lf 711652314142883974) (lf 6510288981) (lf 3539285) (lf 10603724830)) (node (lf 2751782949) (lf 1013431976446263456) (lf 10939105308) (lf 116562057658446)) (node (lf 1098979476094877844) (lf 140203907735787) (lf 8855121781696298680336) (lf 6789140486433576091660))) (node (node (lf 9463480452) (lf 1712209) (lf 3162371) (lf 10603446300)) (node (lf 2080595987) (lf 15101272217) (lf 3309929) (lf 9371954882630858309662)) (node (lf 828755251310133384) (lf 6778560549) (lf 13087522846) (lf 1080980467123880020)) (node (lf 16711622809) (lf 132507192074449) (lf 9664200720) (lf 11409817642)))) (node (node (node (node (lf 2483200005) (lf 8560118003799113007142) (lf 2483200005) (lf 2483200005)) (lf 17114325151) (lf 2023543) (lf 6198817661073102192664)) (node (lf 114909770817673) (lf 64327135043605) (lf 3473695) (lf 954873077803057180)) (node (lf 8191210140627843104918) (lf 1663131) (lf 3359103) (lf 1144006672785571880)) (node (lf 532525) (lf 136905372803303) (lf 139651063988288) (lf 14966669354))) (node (node (lf 13356032135) (lf 5302198343) (lf 13872496542763149099064) (lf 1008889885857513496)) (node (lf 14295441557) (lf 974871) (lf 3547567) (lf 1144037459110920220)) (node (lf 1466531) (lf 2089183) (lf 107212584484888) (lf 17046683712)) (node (lf 1990835) (lf 68727060930605) (lf 17046986878) (lf 8560036922513145774088))) (node (node (lf 7379454317793297612932) (lf 1053955576127045770) (lf 1711436585663037532) (lf 139648178307096)) (node (lf 10330573028832560988180) (lf 6510288969) (lf 3391835) (lf 1116979577060065310)) (node (lf 2751782921) (lf 1876131) (lf 1335324) (lf 136353669906516)) (node (lf 11437512784544570589206) (lf 140203773452495) (lf 9663905808) (lf 8707628891700623392780))) (node (node (lf 5301739535) (lf 53331750412305) (lf 3178773) (lf 92363272028188)) (node (lf 1302683) (lf 761931) (lf 3482023) (lf 1116979577328959518)) (node (lf 1044936279962452104) (lf 15638241445) (lf 1144021518340046878) (lf 855758701561626632)) (node (lf 1564843) (lf 132506990739664) (lf 139647641436176) (lf 15839002732))))))
set_option maxRecDepth 524288 in
private def p13875 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7c205cc0eb01de02e402440fd868203f2244c0b1066607a4458443f898e147215dc34104122142153c42d03ee0946223844b0822218a119c33310f907c614a804705d207c428682bf05760384244848b09fe13bc262850f04a210fc1198405054d2326174832f1191241606788ac868f0ccc1a3490381e613d228bc51708b5240644e80da8a1b0a5417481f10736240421e82bd0a1a143c27f84ef098a122c12880db046602bc154490185d207c4023839b01c213e421e48ff824a03aa47ec0f3111123ee19d812510a123e610c81d891ef0ce40638110897f02bc4524487890e142c25c8224892f12fc24b4891819e048c02980e88a4310f4282851f8a420cdc28f846490bf217c21e484391220ad4159884291eb07dc22248f3884610f2151c293054523c619d8353069e23be147812a91b302c443444af893a142c25788d891db083445944d3865203cc26948eb885a111a269c33909a620e224cc4e50a42126441f48b3865203cc19c88b2830304f40c048e9818e037a41ac28d01451f0619c821b1069135619480f3067213543dcc4e50a42126427ac33909e913561708346898f13bc26a415b8f961ee40ad87c081c7148426340db81c60ad406d48e784322362461c33b024a230a472c4430532218a083c30f0602041a471c2b50566077a470c20f04492186163886091bf10bc1cf8442848b0b4c22183a5048922c606488b091bb1c840d2870291370b7444d48db819e0d04091811d01de03ac04180b7009123660a481de90b70ce442d42ab852a0aaa469c421089e084c43d451791a6145a421c3371085235617488d491af0ba419782930162102c15288c1918210ea43dc33710f5232614980b1119107661998327089e076246ac0df09f210ea469c5190a0d234624a84ef0a39233e19680b1018e21a2421c8430221233617880ea91970a4c464c40b0549231e19782e90816124a462c33b11870bdc1a9484780a6211a460c47b0a0d01260268049003121ae210886a895b148425648bf8a0e10ea45ec8870a09136629084d9058121fe187887e91770cec14482f3069d12f625f84bc8a4f149c264c4ff099122e6058840b10d122de02280e0916b082c112489b8162037a444c3390436226a27ac217106912ae1708329068d07662328889068d02a61b7835909ea12cc255819903b2077c05481ba915b0d0410f883c855702fc155486585ca0e5c21e4273850e09ca429c10710a6219244dc44f115a20d243ec32910f913b625a84bb0a4213bc24c84ed11360442226c295089922ce43e80c709e20444251c4bf094522c619482e310fa037c27488af8a16121a456c0f110fd216e42d81109157146428b845c9153113c22948798582120c29084d888ab12d425d852109de1264276811106060d1a229c20f10f22202201c45508a60db214cc29908a6100a453c33f08ae087c23a48a5852a0aaa1f8c3270666139428a834907e21172451c295054d228627784ec904b08fc16f8279066a0c9c1a3882509ca065c29084c704cd227e06480de913b041c248848490ab03cc06388550221018e42280de80c30794112400380c2000c03148638742218a44dc2b5068d2266208841706d9124e05882930925225e1eb83d906d92256199883709ca148424c883491270bf40754891866e2242432c33710c922461a384e50a42219624c851f10c921d619b887490cf0cbc43340fd81fa020c08e486985ba0a4c434488f906e223611284ed09de12ea445c2f9074a112a444c4e5110f148428f4885889e20dc27285210a3e21fa441c44f11030cdc214820f08c921fe19b842904361192433c21510cd21f6171834690f7119443cc51f0a4212d41124877842a0ce443ac32710b221ac28b82b30a32139c1a34873885221c6107886a90df146428b486d87d220da435c337089e216423285170a32148a434c2a501be134626885190909219e19b844f10b2145c28c849b0a46219608882bf08c9134e24c852109ca0d1a249c2a509a6142c249810687170e2c23643e987d2145a431c42d067e0e7c1b6845507ae11b2250c4ef0941124628c849090c30b44223485f89da13bc287485d841a20fc42dc2250932148425a4859889e116a42bc0f3107e2156083849910a714842474851819e20f21e4c33b0791213e216841905de111a0a0c02302810e4e0f782e901c10e461c9839105a500fe09d8393007d13e628784a989de122a03cc48d094901d603a800500f10c7616182c50639113619882aa846b0be41d5844882a308a411a403f807e0542222c445058a113223bc4770001123628984a888fb11f4246423b845a08ea1e0c38b075d0e1e27c83c0805f08b4017838704710eee09c802f070e051a0c0c3bb03010f2619882eb06a10f1e1e3835b079121362908498875b0df41d6484b8a12142c25c431d86760d34236831d04d90ee619d82f506a50ede1dc83b70641212617d80ec908f0bec07744cb89ce11ee28c84d0820b0414269850b09250fa628c84e6850311ec265424385e60cec1408243062a0d3a15cc2bf05721192121c24306760a0413743e788ae11c21b0c3e906c20f9a422c4990a42120a421c46501e31284277852881cf03c416380e690830dec1d6483f867203cc41c483d81fe047a41dc2e903da10ea41cc20d106920de19982d7064a0d1a41ac0cb0221) (ReplayFast.packedGroup 6 0x7600e88e70289007600e81c906760d0409681f30f361e1407280a6803b07243c1878d03120072053c1890e0501e60e481cb038207343cd878b0f421ea420080a706ea06ec03c8142828f0dfc0ba8029028d05ce0b98958828b1e9411187a2803b07240e581c1039a1e343c487910f2a00741ba8145014e1004252848d03751e3e0aa878d02ae05a43c789590f2503963cc879b01ca059c3c0495f803a05121c7c38f029925761c6814c807700ec0a54027804e01724adc0390295256601c838d029d255e19482df0169246e096879891ef113c4214475884211d2473c33f06820882460c42905ae076242fc2fd089513de1ea846680cb009404a806488ef0b7c1a5447585be08fc13c83d50696239c27240bd8076054a026c2f1009a02f407443b7911a0d1a12ac02b06fa095411c4399800e004403b410b83d60b841cc885f068d040e081830302150e7613282ff06890c2627b839c83bb0d8c1b383e482a7054c219838f08e902d643f83468063085c00dc01b11ee045418480f301f203dc01882c1016a08ac23b4137898622bc1db4135826a04dc0ee43b785d213fc1db80de8437086c48d87c090f30a341d4825c8eff0cd4064842305d208fc02288c10efe21e24aac2e3068d254e07987b98f7220da4a8c84d1205203e0c5880e929f10a40ec4501864a1402069c0fb01a5253620288d48c9f02c416e80f300c50b9616d82e50c9d252e179828b04b90a8620582a0927b0bcc145835691b30cb406488d8922b03cc47b48c185d22452150c8c10541216649e811680c7031c03188f68ca30c041a3451f864a0a9216cc2d705ba0b6432844658852147c1a2443f887e21621cdc44f073611921aac28306a9244616d840b0656244246bc42311ad252610680cb0666089249cc445059a105c12e893904b1147e28f84e4928f102c21d494585f20e9412c494390c611124a0c38d02a524fe07984f5109a1394119493d91e6099a43fc87f09c924ee2568482927300ac11d493784620c8249ac3db04d9246e078846889f3102c27c48f9885223e2259c2d102410e061c083b506d9129e03e891b04c90eae1d5844a87bf12cc25343dd87be0f741b6493188da11bc1e582091262099a3e0c0f30f8124ce07981109263133425181128a1f143c497c8a1068d24b6068805c923f22841a4404b8096034448f492b85a203aa494c2fd074e07e422545018a020a921c3c359070d09462168250924f01440734925885a11b2491c2c3059e03b2490c4291075247e17e81f901d913ae26484ea923b033c077491b861a043a1a9c2eb06a5246606480dc922f0bcc1448356922b011445e450b8192142a489c3a70889244646082a488c70cdc064842908f214a4231407384c2149c231406580ca01ca487c3a703ea11120c0c1811135243601b805a9217087c4834909883207d4223490788ae11ba479c4c9093d239e071888704c20c2c23148e1861e119243fc84d110e21fc3e04519889e10842314249849210e223ec0b103da14620c0c47d0a55019e033818089f322f427c84fe897f0f5423443b7880a12fa135c3b704d6097a45fc1ed11e522f606481ed01c122c621081d8846f00ac11b489180ca01da250c4a1022921f617a834e820b0cbc0588105119121a607f812089970c94205883709960a8242ac329068e03cc272884d021d140623d84e7068d0a0613083f305021402428c1ed01bd20f6210883b889e119241cc0ff02390e161c282388a330b74205832b054a21a423d82bf117d141e17a83568497108c16e829308160cac27f85050a0e136423d824b0541144e18682628a1b01ec08740d381a602b2285c1ed11351426179834e89f70df411c40dd85d202c446484d101b911fe19882eb069d11de23b847e89e7102c27f44ef91462294060823889db0eac222402d805a08e2271c3cf043211a21a9c33106a51386013802b0551115620280af055902e617880b8854f0bf415343338666115226fc33910a9124e196849289bb0ccc27644db8852239a19ec1e711c109ce19e827282830ddc0a044ab866612aa089c33902250d2e199834a837704dc0dd414582660512131c33504c50a9614982a485430a4c150434986660d22232c33708c9045e19c8116821f0ce4087411586720452233c33708cd118e19b846288d70cdc2354269866a09a2133c33504cd098619a826084cb0cd413241438266050a23cc4ef08f1125627784948583142c16044c38a161422260c519098512ce25984c08483138c120448189f612021acc51306b111de289847686b313cc1ac431189c20c42261c4df06210b0626d82c088f31374160424189860902000c4790001044619c8110868b0ccc1a24469866e11a227fc42310750f9e19c883887170cfc1c542fb85f6224214dc33f07cd02b614d80ac828f04e40a341538276054a1aac33b06a90d4e19d835286a30cec1a8434f86760d3a0a7c13b029d053609d814c829704ec0a542af852a0aba154c29505510ab614a82ac84bf08c412f4237845a08da11cc22d047109be19e826e86af0cec1ab4271867a09c2136c33d04d909d619e827488eb0cfc23a446d867e11b2238c33f08e104761a0811c898b0d0441e411f8682047a237c33f08dd11ce19f8472853310c414c412186820482245c3a508850e6e45e843a871710cc1c541f18736)) (q (ReplayFast.packedGroup 6 0xd46216892886970ca41a343398162137a15cc215110e213415c42ff81c621341a842b1893e0ce426482b104cd01b61a4834b05fe01b2131c3e709ca098a161c1270585100e16b851e86070a342794095812a1e22122c8df048904de0f68136856b0c9c201426380fa09fc26d834b06060bfc158811311e6098a036c2b500d90996181834880db01f403682648573044c08a830f0571136e13f834907ce13921a2c0810689133e1d3844a899b2134443846708d20c3c08844cb910e0fc2199c215096a12ec19988871142194415c44b7889e1172010c021081d042e040810a8943128427b44af85c607944a444a18a52020425044a783d2136a1f4c04307d110f61df845c8873247c29443e983d203821f3c0e3109a01f408a8113057a144a02bc1f300ad0a5e14b893687531e6c272439d87d2117202bc05710910e5e1d48258870b02bc4a6435180fa129c15e8266868b11b423783cb04120ce40898303061a0d1427582648673127c42684c909ca0e72027c1f3009d0abe056804884d702c41524249914a0abc176802e847b09ac237410590f6041411241eb8356067c320415985520e144524117925e12ea087c421021e10f4180850e821f108429040b78f6a1fc40ac87f4815b02dc056410b841a0452082c4b70922041a06fc2110ff500c600d80310e79028618b846e806300c400d83390142037c322873505ee0a4c20582db127a1cbc1258739072e032c21184390a0a213426c823d047e1ccc1428351062a085c137869300f603cc08b40df86a6028600d8737014200c400d82e1064e041406f87390e6a0ef4273847b119602bc3c2810b0e0d041617080a100360ce408286930e6a032c21182930816132c1de84e509d2043c26c84c304921cba087c4e5109a03cc02983e6820b00c406fc01b0c89037623681bf112d0286018801b01ba0284324878703d61c2a06ec0df01e600c400d80a10c921e1c211870b0196085c25784f481430e4c06f40318062006c39e406d899a128c087403181be03cc0638031020a0374464806d0082133c42680a1021d00c600d873506a600c400d873689e70b3416283a90f3d037e00d8692806324fc00d869903da0ba41de84e9115e130c272884d00361564063833901be0384279803087cf032c28688348063108c018439385c20ef44a884e4814b0144052435985b6251a080c19908d102b608080ac86ab06a40cbc1ab0c15006e0f3801a809f013c05d80e68037217400d402186b2140a00dc001033e1a32000c431032e006c06c802100021ae4010801b032e0d543c381a90bc10d561788295003a1a040a581490fe9006e2188021032e186c0f780c705d2159c211820d0f4223a41c980c703de216c181801a8543078443d424b85ee0d52010c24b01b22024218800188160cac16d82930672108c0f3820d01961e9c15089110a0a08a4010884d095a13641f38115026a0002404c3530f9710c435447a985b61e4e20587a6849710c43c9891706a60b9419c86190d3a1aa4063824a8f2710c43c6c1ab0d5909b601a83db05060c5418b826d059a11b227cc1a90356175a240c2e107791136195879280c707bc031419785c2065c1dec327068d0e0e14683fe832f139442684ad03ce065a1aac28f06ad065e211820d0196065a18ec2e103ce2522050c07b0141097e1de825e8497092c27c40f985d6113207bc4210f1902ce1c1837904b100d61ed828306aa0c741a74001806a03dc07c8001090202ca3d3c42303ce10ea3d2c1ab0e53067c394401b83de031c1748339044a216c25a84b709720c3c426886f0036116e205845a8f47087441e47a1841a120c42684ad032f04540cb81de8f3f015412e479d808e038221ac36306d610d4066479b910e11a21c8c0030f69052e0a5814d007a0e423ccc88709c51e560bf8177071a210227dc25309f51e4e16d88ca84c701f41314791806e0162184c42303da032c46a422b84560c223c7c1b503661c0a3c6c21510b60c3c43d41bd85d207bc21e40cd845e0a5c16940ad837a0334056478b858a24aa3c4c037004a01722b2c5630aca00623c3c0bf0f0b07cc493478380ae07cc07342c3850a0d4416182c704de0c7c08e410b8846042a271c42909c5132e16b84ca8f030ba445f45cd85d222f2120c2ef121108ae115824088e303cc43343e3867e0f8a172c2e905c9050617a88ea826704cc0a0414585d605120dfc1bf053110ce19788b88863079c42e4403889e0854421426b886610c4201889708e1098613c823f04c101a6190806904d5124e09180cf01de03f402443e3852e08bc17e842d05a50dfe02883ae82d70bac19888a282c708c41b3822f06c60a141f1415b86fe056c0b1816b1011117e11682f1017e0aa21f1c3e304d911661e883d50b990dfe3e5882702b2206a088c2bf0221088e2d582790b41064e1438231045e24d20bac22d045e25120a2c3310551039616e849281371164180845e812f0ca405a407981e623da01cc87f0691007e1c1823a803b007419d8341003e07fc3cc879f025e025c0c98786803f051419d801f03e60d0448d401f8286007c0fb8079039200743cd81670f02009401c805901361e3a00fc1c9003e03940fd4143833e1c0a03cc19f0285007e03c81c903961e6c00f878a82871c0c3ce815702be05843cd8781028e1e9a053c2d70169) (q (ReplayFast.packedGroup 6 0x88c133823f0b41023e109851280db01b42bb808f0b25044e16e832d0936127423d88af04d6212444d408f8ac216ac040820d019603cc41f84a30a56023c44181a50b8216e408a82f5067616ac1b38363085a11b441e83cb07ca24a43cf81750a6614242c0408f8b72045417a833b00da0d9c1b1808f085a11b441e83e512521e7c2c581a70a75023e009800f011e16ac1b3836307d6088410c85d080db01b42da85930b7216ac130811303ba04942a48561108a079406481810b86226c24188871106172a0c0c84502ea16cc06481e508520cd414982dd1136120c44384d9110608fc2d341138b72098409288450b26044c2d584e104c60f340dc85f90a5e14c4107842903ca03240c0846884c706e429e42618b26044c2dc81dd04c206e42de844f0b061582130c53b107214bc27084e30a79045603685b48227164c03685b9022616d421785b70b7a138c2a481b510a9044e2e084e10b7101b62dc806d022604542d5827d044621442db4115822a077627085c0822b16ac08a85b710a216842c9847709ca038c44383d504c1045621c83270b79044e2dc82630aee16ac2db827d07a2044c0ee85c1010210b4239820905620452131c06d0b7216ac428822304fe15dc1a282df0226098a1a2c85109ba044c2d4427f8aee21442d082df044616ac1b3836304c611841f542638b8210b422b834480db16e42d5853710ce098c1e585ab00da15da131c27f04c613742bf427f84fe044c2bb48678b72219c2de4839819e004c007883890cf164c2d58537064e09fc270834909ca221c44185c0822702041ea821d0562044a131c27f042e098a41cc08d1071210610784be84c3098418588808fcb0794420421987aa08643f243978816169a02cc22d001208bc00782f3072e0a2402c484782461fa6067884684b701f43f4405980b2096a42dc34302590e5e116822f05e60a241cb4859811a04822c1c5bd0b6e0cbc4398453080a07840f189130b0507e609181f890ab04940fc858287c7033c1f14175851205d2428c28d02e9212620281e102812116116841902d5210e05884da9083082c287401b825a006a41ec90b019920d6107894e8fc710643f14297868203fc14b482788460d6222fc33108bd206e20287e385e21f8a40ac2e311f101e610e80788fbb0bd422147d78fae060c3ee480983da0e6a3fbc0bf11991fbe0bb894102fd07e606781f880430094151837300410f2614783c88fc702fc15644cf85ea133a3e8c44f0a191f3e28985f8892707bc46b442f824e124a215c2f511760a241d2888b066224e2108c2110c9d100e422840287fb079446c40e581e603921cfc42f073e112a1c0c42f08560ffc1c083fc894f032425347a18f7a055c3db40cd801e005c06b80cc82d305a440f431b867e0e3c0a5831b12491e7e094849287d303241f44339865a0ce23c4c35311de11fa3b7c28908fd00d601a83db078b0c5c492437986f20fd41e247598eb21f440c187ce8eb306240c287ee86c301d43e981850fed02e635981370ee217042df80b907ce197a05cc1e5041602e43b482690eb204dc3b884930ede0d841e8880083f301443c440b9865204dc3b885c10b7e143c44782250cbe1d8c25a84bb019e12b445080fd068e02e447181f902921c523b9c1290061018e1088062826f1dcc359879f026e197a3cfc7a10f3e1c540f981e70ff11e8609b87e30cbd04de3d0876903de0324219876305d60cc409b87fb897213aa3f1c43708621bbc09287690e7e1dc43d0865f02461c9e2ff81b10e4d1e8639f86b303de143c105873e87770eec156479f834a1cfa266c0c9026d0f7e10a84cc82670f7c099479b841a0794327478985fa07e407746b9885a23921cdc40b08420e6a151c0b105451a3609680308ca3085445943a9875208ca320c42d120d0096196826a8017009402d800b00e108d62168234856b03cc15a411f81fe033c091811e8c170bf40fb80ec8acf033c09188388ab3107c16143e785fa0f9a01fc129007d0afe07982150212123c426888712660afc41d452980de0422293c05101d9148617c825c814310b405083b88a3f108423445138656102c435450f911a08ca286c1e708a506de2fb81b70e71142611f827b00fa216221ec123120910ee092803e87570bf40fc83aa821f0cbc21e40a987a6083c21482e103ce10ec054810e89ef0b8445844f3824a2412275c1e71169138e22782d289c310b448544dd885a11b2199c1f711250ace25a833309ba221c15988e089bf032442842d383ca114a0a7c4e102b100fe17b8356807b00fc0a7803d05a5024e3f180930fa5136e0f2889e8993049c49e41158102032c08a44b38516142224fc1291189100e17388b6872302440228390861b02bc2014269850a09a2068c0d10246021408e42ff81d624b40734153865e1d9a0a1c2e110a903560d2814280cf087c07f890705360b440338120800b00dc02d8005011901a603484b2817b054c05e80d502410aae17882aa859f0ba40f7843a85870bf422342bd902a058440241df8852077a137c125019e20e2134c0870586049c18a831904de0996167811c8203139444384ad03de1084064820f0202077a036c27f05fe1394132806c8227045408982bd057e0c3418782690a4e11aa236c45708d910e621c84e289270a3c28343e783ee03ee46d80fb0925) (ReplayFast.packedGroup 6 0x1d5a078c5b303561d743e5875f0b5e03c43b182f504a207d40d2871081e3092c32c81ab0b5a16c410a87610d522454078811084971aa41258763107e128c29588830ec1092e0d5875d0f9608143af42458f961d7a102c5b30b5e0a9a0afc1ab0eb9036606c815f006206560d485f882cf06541e583cf07aa1d740b38756832b113c0ca875b05a6196417b8127034a1c44101c05103e624720cac6a9089e065432c823309ca221c1098466832b16cc2d78123057613dc0c8c3e70ebd0406017810080e701cc182846282670814101806b064103a617b8125019e03a2011c1330045063e11984e5095a0794064842903be06641d44173810e159a0abc15700b105b639085430b1a1f942ab4167810e0a1c1388273063e09920b2c1570e0505760ae8823032220720aec18f032a20aa0abc15d02ce05cc0b281571041057640b816d02ba1eec0b9880a845f1c0c0b3881702da1eea0b3c16702ca1f1a0b0c1610e2e1b2c340864f0c6906261ad83ea8307060c0c487e0830b1f6c0c28812830f061c40c81831051061e0c3880e844f147424a810282c3085c3654111842a20ec2128427056e113c19b832f01e611c408882bf093621bc260816107620dc40c68386822303cc088422391121c6210cc20f08c90846195844f03de1084205851706b101a6164806883db0be4216848a805b05ac01680f883bb0494067833283ab222c17c81cd0885068617781a0801f08bc00b8119001e0f6c13a41a183261054221419386fa0dec451418b89ca0d2a0c0c42d05ea05041bd844a82f301240744111842a044441d417582f20164381401f8056007a044c089031206340c28810811302243ec81830fbd02260c3818b0fa9004e0b8873e801f003c009808882e304dc3b8416f835206ac30141698fae06240c2880c82c7085415940a985ae02a20b0c32f096d057e086885a82a70b74151402386ee008a0a8c42d0fb905161da8378804b0b7401241438652054a090c163002d01ae035825e8233064c00b40dd8352068439040cb802e0912046c45701b9015602a88788047008c0a8408b81e614a2040c1d1077501b6040806d0fd902060af815d0f4101b60b287f280c7018c036816f02da1efa036c0630f7a05c440f406382ba057c0b087c480b301640ab815d0579016602c816502d10166402816f100d006e094824a802f005c06585ab00da005c2b080590035016e0f98526803701b400b856101e6020400d805b0b3a153c0f7806304221712031c54f05d208b40a280af00c5016e03680170ac2020400d822d0116151402d814502d602bc202830880b715142cb840b00b5022e03680170862158200dc10d0036166a040c06d002e158404084310b3502062d5806d002e1584086843706d6004c1ae800f08be10743b9808b086216742cb85350816096a03dc21d0941016e0f688ce80b302040a1401780f616d42c985ab00da15dc0ba808d058e031402d811903ba10dc116800906d6005c1ae83570ffa0d4c48b80c302420a3c20e82e50fd601644018209053e07540c041dd80da15dc08c85ab02ea023402d836706c60f8422c8800823315dc04680e385a2242a02dc2d1018a049c08c80e3120e016602c854f0fa2154202cc22d03de01642718121028a05ac211838480b30024007853b0ba206e410785cb00b2016c3bf85a681c708b42a2859d0aba108c0f684330b2e05141c2816a811b15dc009800f01c6087c4568869024e0232071c57702ea0d040368437086a0b5417982eb01c6077426285450b3a165c2cf82091011077609385350a8a16742cb858f0aba011448c40e380da10dc2bb8341086a0bac17981dd024e0d340ba8009001e016c036812106d610dc1ae841d0b5608b41b3836307d60f543e68833106220bc12780e283bb01b421b8577068210d417582f305aa05d42d584c504120604104812103ce0e6c0eac4e30a95060619a854f0b8a108c2d385d1052603241ea823f0582149428f41758aee0d040368437019e05d40c082f70869060603d85b482eb06042bb41158846032426c41019146075415440a98162140203dc57700da0d0421b85ab00f602a4080859f02ea15142ae823309ca221c1ea8114820301ec08085c082eb033c1788434820302a403d806d068210dc0ba82ed0202033c21a41018202139424084ab0ad9040644388830ada153c08084aa82eb01b40ee81750b4d07762d5847500d905d610984f68153164c03d806d05c2089c2e084210ac214b42d984ab09ca13a4256888709861e9c440820f080e114405484688243167c2e385d10ade124c2a841158842146423482130b39038e1cb85a280f7115c14b832300da0b84116834709ca13a407184c3115e04840ba807b0aba04543d3881b0a7d05d622b8297064601b41708347024213a42618009002e004c007855d0ada1ea42b2412180da048410f80ff0026003c0ba8457052e0c8c170834709e2069e25e84ea8243069c22b8297064601b4170834709e212f427488af09861394071822d03ba01ec08ac4ff08aa137a03dc21f01fe0b1416382ed114e04841e5807b022907762758596834f115c14b832300da0b841a384e9115e142c10f80ff0026003c0d3817582ea15120d3c457052e0c8c03682e1068e13a426181810f26153a0c0c21f01fe004c0078175819e10f442c41158b56)))) (q (q (ReplayFast.packedGroup 6 0x17f40d88724826b06a40cf85f0806b00840078173023e082400b82fd03ee03ec01a85bb118216fa01ac01703f20bf40fb80fb034a1612010c021014e00d409a865d0c6604862278120826b0cb4487840510e6197201ac021001e197a010c17d014e003c0c784e3066e0b7414983fd019205940f28429041e00d42418485115e13641148373095a221c23d81df026a00840ed418f921e069438a417d880a0ff20bdc19f0c7d05d60f281e30c7505be0cd83de822b10a410d40ab8daa0454395402983ca00a2053c1ab014e06a42fd40218712100416e8337065a0a4c010840f08a2140c235848d076606ec055831082db01bc113810e827b138c27c413b83c61b32090c1e308a50256090826f03f200ec04a40df827604e40bb409583f20bf40fb83e7108e24741af8365027204f41b4809507860ebc0448174817310fc15240a7814e05b400780b901be10a40b7821b079e1db20b7c121035617241f386fa82db003c05c80df014e083c21481ab0cd61e6c0b286fb090609a444384bf0ee9059616e884281bf06ac3be40b9814e003c05c88fd0107113c22980df03c2078c0d586e90252048417a826f03f224740418587055d037e27181ea8173003c05c810d0442059409480de82cb003c3cd80ef835619b205cc6ef024e02e2053c00f01de0cb40b280a70f490596079811703561de2077c0ef03561bcc37e81650df5059e3158631106a18ba0b2c20f118103be0b282fd03f2033c2b3812303ee02b401d8083010e1fa40778017012a01241af8365027204f41d7875902e905960d5820b02ce19ac0b2866282cf02c416e810a82cb0b5c4a7888f03ca19b20a9c1c30111046e0d581a50e3501c60f1885c801f046c038800f02a6006c0594153823601c4007832d09e6054c0cf872c82a702cc09486eb10ae217405781e1124e1e3a08dc00f02360cb40a982d7068e1394426883f0dd5058641f86d282a7003c3b2411b80e2003c08d413f833e1c9208dc43d0165044e0918926816706a40cf85f280e3003c02fc65b01620b74105810a806b0cb444d84d102a5004610f80ff040d003e059805f001e00d400b801b06a210b40fb82a70856217c0068011000e04e409e813f00e1003e059800f00bd044609782fe801f0444086842d03ee217c1a884dd07ea003c1538139027a05941cc808882230bf41a8842d03ee217c445839f0586105c208811080e301c402e8089045d044621684dd12160f2c1ed83d707ee0c6c007836d0af615f42bc88250ae5017e059805f05ea10b4088810d11e20c4c18b846f0412044c08d81608227031c089891482c300d400b82f50a8e094209fc3f907ea0f1443e411185ea10b448588f10626044408dc1cd085a242c01a801705ea0cfc0a881bf10c6003400a80d70195044601a801705ea15d4128406d841a078c447405f8166017c036810d09ba0f5c1ec800f1132067c0b6406d821a10b414e8907037e003c104806d03c207d4327888f034a18d2036c06d1285017e02f80b2801f08c400740c383c618d2036c13f000e005409c80c303ad017e216890b120e082402f81e103ea223c14e81a502c1017e26e83db002e10b44838209121604b41ec83d711160b6402f844511321504058810a80bf10b444584dd07b6005c1ec83d712160e841d3838f00be2264046405f801a001c09c857100be01b2059c11102ce06ac0d485fb085a0bf40fb844b030204a424f8317071602cc08d80e682cf059c0b781ab09c20b5c1aa83bd09ca213441f81a90bd105be0b7816783561e94088843d05ae0cb41a384e5109a20fc374415f91a2026a0aac1e50ff1046e0e981cb0281044608881ea822f083444a411585ae134a088c2dd01621904104810b83ca121c26d40f192a2123a071c3e91276129a03ec07d047e09ec4984073889e0b9c11f83cd085201ca06cc8870f4502ce029837e80f30ca403c409385a20b1c0fa83a7089102460be81c902f501fe3cc851480d3083c0c74029841e0b8c112806905a5001600280290eb501a618081168053036439a402381c622b2005c45700d1001600281110eb9001600285f902161cd2002c00501e21b9400581250cb21d8439a84e30ec609b43ab807f0416087c3f3400581e21b9400581250cb21d8439a84e30ec616cc2d7811b000a1d4c179828911760c5c237823d059a0e8c05983fe800b002c07886e50236049432c87610e6a138c3b1826d0122091c022800504161f22005c6a9122e1d4c04881150cb20e4402281550f6a002c11b87d30ffa01bc01187f100522434049411581e21b9439a8115120a1d8a08ac761065e113c439850d08a610143af81e103c6244c38840f181e21cd2088c1ab0e6901a607f8341043e242c034829a81b30d0c3b081950eb60364088876281b30364372843d0d5219643f2875a8223036437285b30b5e083c27b84e30221042e08587630ec2113c08a410b8ec20364372810b087a138432c82e90ebd045606c86e50b6616bc271850d0223064432c410b81b21b94093893d01b21b9409381670ec61d4c08584e10ebd042e06c86e504d21d5c11f8335024e108c0f384eb096a12e426188650eba006c3cb81150cb1036635480f10eb603643b182b50ec103660af824501b2081432c40d981e21d6c17180d9109a13941de876081b303c43ad80d90ebe031c26e83db0216) (q (ReplayFast.packedGroup 6 0xf401d80390f06014c0974039833e00e2029c053017e0bc40f9892300a900ee0cf800f02c21c8c42682df031500e6007817d0da500760248039010a003c00e8461016602fc17880ff019e02b409180fd0ace034402d804d086a00ec00c87f50292162201cc069007101c6067812301fa05e2034c049087a003c05940498052067c00787e50c8500f60d5800f0ed500e60078770805b132c44140298eca003e042800f0043106407c80c102d611fc27d81cb0889005620c80f9018205ac0a884fb08fd003e0168021025e003c01c8049002a00a401e82b50ca2197201ec461014500a600a8461017600a42718626802b00f4002806906520054017865e802b10641778295003a10b40668037011a003400a80d701960f6c4928317014a2292034c76908320bbc00e842d03da033401b82410186023429c854d0b4a031c201883e807b04bc03486ef08320bbc14a801d085a07b406680370482237c001803d012a0232034c6290fca1bc2024c00503ee0bf420c80bf0fc6039c3c58086806f0bbc20a83a1088500d60b782b8804302140168039016e008405f81f70286012401b803500d202ac038871f12ae1c3a055c2b500e21c52034c1f7006a01a4380813b0dc6083c16f83b6806b014c1d28923006901a60c786ee806f02dc0248069006d017e0fb841900bd01a609f80f300e2088a024c0bf05de02ac02d40378286045c37b4021810a00b401c80b701c600dc010804900d223b4038863880d30ad40ba885c80930c0c1204021804223b433889570ca9008615a8499004100de05b8037009100a6014862e806f01a405b820b020a079401b4069816e0904181810700d202dc1208303020e03bc0f28104820f189416f8166820b143c454863081df02dc10786ee81c700b40428039016e028c05d40c383ca030a051c0a301e621740f288890ccd02ee315811d0ded02de08c842d067e0bbc14a8419109e110c0fb83a1011a003400a80d701960f6c26e4095827202dc2b8408387e60a0427e830b1155012631780290e0100e6042841901060124194802d012a02ec07188ed0ce219ac08a83ef0071038e15a84af01dd02ee05d862f00d301a438040bb825a02ec31681b30c4102ee05d84e30df902ee0da80bb03ea055205dc4e30d9d02560168049010a025420c84af035620fc42e884d03c2078c2728637069608d416f8652812b1f943134049810a106402480830129028e0178664812b06ac0178662810707dc02fc8610129012601686e6805f079442e402d801e012404180050662230c002805f01460cc427082f5083203e40b580c106aa21f445d88df09f6243c141802d005e000c1ad814d07d602ec32e87550e260b9c07140bb8bde18041ea815a8147001402f80bb089e0cc445d8213020a1014051410586620bd401681930342111420f82a0817704f402f40a3865e21ca041c00f000a02ec024800f0106028c08280690cb90416024808309c606a40cf85d28147001405180bb819e0252051c1a90c0a138c2ea4095883202fc3f181f70c160954222408784aa1122041c04900bf06a427085fe8093003c02f8049024e10bc230810d010e020c04a865c810711840414087885e021c214820f03ca106407c80af0209021e27181ab0eed012602f800f000a028c05d804904261064177808703c2078c3198419048204fc109844f1106253c44382df07e2067c08383030c79041e2768652810f10a419482251152041425a84bb015e221c45088a5108211a41a483150cc20f2c13b808704e102ee024817a8147017c03480a281570b4412040a380be138c3b3405f80be021404bc12706a50216007800480bf138400780050092017c3f2865e80bf13843b44049819e048c05f833280430ca4119834705be195a007c1a9001e008402f8049010a23f43074085801e025c010812901560a3c04280a28157008408d809702520cb43c280a5815e215a051c85d11fa078c38e404980be0084059802100921baa042c051009e029444880a2809302b404b812905ee003c0108567010a080c02485cf02421622024c129019e03f413480170091017e010805e814f06ac30440498092006405d80e8812f025c01080b2812f02ac053800f05ae00841078097129e1bfa055c0a7001e20dc273849109ca221c16b8021041e253c0148881111e041c0f081e3015e19bc09180cf015a05cc073811301fa005c2c48048814f00843b2400f801e00840b8403580a60a342904021804202ac01a80a70212063447e879f02c90636376832d031a063e45481e30d9106360fb84cf1226107c2028870821302ac05380350042042409ac8fd027d042610981f7026a1bd441b888f09ce04ec23d8108826b07dc196811705ae21d40ec84050ab1045e10786f5124221cc45481e30a461014365849110de024c09a84b7015e040c0c686d08157008401a80a7001e045c055417d80e21c0a08bc79f0e4d02ae37780f30156045c3bd41099252244c1688405061a04d2055c6ef0156042416b8499077904260388718815703cc196883f10ae126c057849110de042409a8093080a026c0c680aa826b0bf402d812f0665047627186f4806f078c30f40358042029c01a80cf024a230c18c811d122e10bc17e81f703ba2474013c037004e074c4894035806a003c3938135106e1394443888302cb) (ReplayFast.packedGroup 6 0x34c47e8744804b012400f80248007002c3c48003010a1914005802501a61cc42ca8597018e1f0417380ab093a1c2445781e90f390096005804f0dad000e3c4800b0256245c00280030c89007e024800b001e007c01082690992049c28382770c8a002c39c872f0e7a01cc39940218092002c3228049001e00940158021000a010e17a8331007213bc0c98444804b101420c8025000900ae0078021000a11fc01c816b04a61112010c0490162002c2fb873901c61cf200fc0490016003c00f8645004210bc0028003810e002c058806f005607340e984cf0006010c05c402b8162002c17a890f088e000c02181e1039607040e487ad0f561ecc2008375005501be0538405004b009426b84970162002c081806f0e41029e05880870016243c0018043014e02e40e281cf0016010c058808700161cf406b88d90f861edc204840d005502e606b87ae814f02c40f081cb0382072422087b10f661eb43d5836f080200ae48080db01ea12140dd8491091a040c252806f12bd007e0078021085e0bd4144842b074a07d40e681d511be0b3412c825d0056007c053823b07f6090c0c440498d66012434940ab851e0e9c48781f50702133a042c2f5085e1e7c3c4828f074a075416682591296007c1c1404980620124094801b078e02543ff40498d62138c30c402f887602b401781dc8063177c0d48692804f07dc1378085004e02b2017c1d304ae23d2007c00f0092004e005873a801f004c06c804901ba003c0188129005d00c6002847f06a60a14093803080f71e540684031889e002c322873300f61b5a007c44f001602e4058800f025202ac01840dd8076012206cc0490183002c059c0dd0bed012635780f701ba02cc19885df0d26127c02440b3816603dc06e80c101b21dcc33b40d98bb617942ee80d90bf1030607b80490c2e1a6c0608004816703dc06e80b30bc61dcc07440b381ee02cc34c40f781ba03dc1a981270bbd03de35880dd01ee10ec47d826f015a082404c87cf0bc903de349800b0d621abc30c86b304220012078c6c300161d42077c74f00161b02074c6e1001619f2073c42d05ea05440e6844a80ff002c03f40e3889e05b439040df83a2051c22440d9842a144a059c0b30c3902ae055851d0a36131c261844d015e02140f0882681af07a438340d58b22002c2af40d38db2002c33c402981e200a203dc0c700f503460b5817f02ee094c1c683ac819b031c079832d0162227444d407f80fe1c82065c00b0d59030e0f88706815b049405640c18182113c05c80ab0162145406c867481831a6402786e0806300c436b40b985b6102c19580b88093002c05d80b30092067c34740b383de002c36280b30cf902ee00580b7833e1852059c0c701ed02b617b80e903962472055c32b08b5023e00586a50d421a8c047869e814b02942b440a780061e4417c802b04b10296005859881471ca43a3409d835a06ac2ee4097836e1c1a04ac6ad0d620efc342408d83a2073c124408780160cbc39e408585ee033c47f407f889e01fc087406f801601bc2fb408180161b5a027c21d0671011647e873c8087010c2f680470be9010e02280430e0900ee005873c805f0d4c002401980161cda007c64500170064017803b009e00ec105800b0032003c0f78067043e00440e0882c8017067c00580190e5600f62718724803300ec01e800b00321b9a027c00b0dcd00660438085033e020405680ff019e023409180fd02e6034400b88dd03e6014402780df003102360d4800b0be1021e0cf8086811707040694087807602040058087087a1caa043c00f03ce020404380d5041607cc41640878016087c0d486068103067c005863f007700ec27884bd0101021601d84f1097a0cf4007400b801604fa040c4eb001d01ae093802280ab0efc0af80288017002c007840b05b60152005c00b000901a6112884b059d016e091820280a7073c040403d8862003a008c457002100ee255800e80670f641eb83db002e0db2014c32f0115002e1a9803300a60494014803d035217ac09a800b007500ce007806900b600a41f6833105d613342928881060e1084107846903de032419b82e9034a21041e9819903be12c425684a908f214142e68033037a0b3c126836f045501a6029800b00b601a4380833105d6003c266849d107d01a6029800b024e06a4309405b8cba014e005800f0fa200ea005c02900160cc4155841b04da005c20982eb0ede02fc0ac8007112e053c23682d1039a03b200ec26d003a1e22014c00f00a610c401481250dd101563d381a70a21014e0dc8029024a04a400784310bcd00a60d48028803b03fc22b821f003900a60058029032e002c014800f0356175c306804983de234a014c47f06620bac19d8295024e12cc142809d02020f1c014872502660222014c1ab0dd200a401dc137001d002e198803b001604aa01dc127001e10c4313800f06620bac26687fa801f003c042401d86620a5419d832100d6081c0e281c701f1003e0d4803b003a0cc4461803b003a0cc400780490c1e1764271800b0c21012604b801c80770074007803b009200f405940498076003c053801d0252003c3c3811a807700743c481ab007500f609483c88077003c37c802f0cd100e60e581cd01f100a619780f3042a11c4227840501f202bc429401d803a02140148049017e))) (q (ReplayFast.packedGroup 6 0x23c16f821904f21adc28986b4804b048c00581f705fa07e41f3891d0272155c2aa806503c605a200ac0050176067c01e4005800a1c8400480b300230bc4067805b0246047c07e8053009a07fc03b801080132054322400580120012008c1830309001e00080070022001c0018001002a1d34011c00b0d7d008600086db001619ea00ec02100390056003801500021e9434a40158002001c03f80a2800f001c077800703461c92003c007002a032c227802c802b001c006c00b00061aca004c2d711f1001e39c81a30e41000e00180090016067c00e4003800610b4004800b0002005400682fd03ee008c1a880070586017c44581d30222046415385630aa601b42aa40238012002c3c6400d800600243208209027e002c05b82e3077a13c425e806080130094011800100060bf41a881f7085a0b0c44581d3001a001c08881190b220a9a003c00700120a9a006c42d03ee222c1a882fd019e0f8c07580ed054e048c006800700b900960158001004a00a43854025804a1c843a7802b035e1c32012c721000610b401181f705fa00ac00a833f006e009422484050832009c33f8217005d009e17e81f708920744013803300b100be079802f112a1d0a017c3bf013621b40024025804600540158003006e1c840fb895d004a10640e88157006219fa012c02b00460054001842d006e1c840128473028a00bc018819d0cfd00c607981a30f721d0a017c72105fa014c01c8201042e061a012c721041207f401c802f0d2e00140188024805f07dc17e80f3005e075c06f80ed018a24cc42684e5106e001201cc1f705fa02fc02981d6806f1c8436e81af0d8d00ce165814a80630c3c44a402f817e2254002402b80060054000802b025e1c8432081ff06c100ae0118003085a07cc01581d1058500ae001802300a210b40f982c303a6012c3f7402783ee0bf422481d303a2182c4ad8058804b0c941df839d106d008e0118003004a005400086db0c921c2c0f48695019a1d0401380298e8e06bc39040258c8a1cf41718001002a04b40018023077a13a44578025004e00a433f80c903d203843fc8047039a07b4348402985c60ef4272884d0c82082448a800509121b1a013c42d08320bbc01b884f03da072c0e08026804b005417183bd09ce21bc272884d064e009433a86970e420efc22e830f09e9009600a82e3077a139c43784e5109a1c84014810f004900a618784f50dad009e156822d0472001c35c402380261cf439080030046185c01384190c8e13844a98622804f243c0d1864a80470b8c39080030046101420884170832009c27083bd09ca139c426886f01360efc012803309b9009e2ca80a90ab5008e39080230005009634b89030db9008e48781a30e710076000868880370bec0e588468033048c06782f1017e1fdc045807080231d2c00586bc8007004407880110032006c0018023087a0072001c0110032006c00a800b0002000c33e40238022006400580010d790076005831d0cf9006e00c801102c9006639e80118032004435740198032120427884bd002213ac349401980220004355401581fe115c10f80148023002c39d8011003210f40604019801e002c1c986d68027000439b401188ae002c00880130dbe087c07f8015817a0062009c00b00220004326893f0e91004600780110026087c22b80ff017a002c00a86448033087c033815c802b12ac27488af0986002c3c085cd072a010404881fb00c61c1a009c00100060202008c00f000204c426a80230101003e0008018800704343464001803a006c0008003002a0044094849f001e0c5c00980e703ee24940a081810782074c3c24011802a007400d80010006004400981f7028210440c0842d01e60bdc005859301aa009401383dd08d9009e39785f705221ccc1a7831700f9009621683ab012d00560018025004e005400240278002007400940258002009400e800b0006004c32280cd10920392012c027004a0002013c01d0002000c008810d02560d4c002810d0256002c322873b06720824050401d8036000421b801d000a0d4c23f803906620234175800b004e04a4259809f00f61914061872e804f006c000801d000a0d4c008810d02560cc4155840500161ce4013873c803b007400080110036002c39c873d08161dcc013c5f700aa1c8200ec001003a00460008011004b0204035800280230004040800100161c8400d800300ea0f1c03381530021006e00d80010043002c390401d81e6002c39e88c70c89006e01280010016000c06a80210e76006c322847d003a001200dc00b003613cc2fb80290dad0086001826d002e0bd401080e6804b00ec000c0250006157c2b0800105ea0ee40738507062e0c8c1ca802104ee1ac449286ad0796027449e82850d3a1a9c11f80950105000635780250d62000c011867700021a4a012c0030abe158401286af05ea039c01086ad0d2606cc3424025806204a409386930d62186417481ef0cee108c106810b00d202bc202840b01f20012010c25110c607340e08298803f177c0d886848007012400580030e7d003e145803e8007012400180450092002c007843b11f609bc05681dd005e019404c81cf004e07fc39083c70111000e024800b0c8a003c024801f000600840058025009e00ac20c8042808b002c02286d6809f002c25983310057) (q (ReplayFast.packedGroup 3 0x1aec2868694801300140048021003a067c00088fd0d2900260048005003a07dc17e8001014a003407d8013001606c42f0400d8ad6002c2cd4009800e113c00280010c360b4c34a4007801e0016002800d00061cfc002c005064e001c00480150e42002c339821502c621dc27b8225080a1a2c44280b503c61a1c16f8703017e00443414015833e005403c8692802b067c00286d68023024c02b4009800a0c9c004800b033e18543398955006a1392002c003000a004400586b28023000c39f8005800a0044005801e802300140058003002a006c08f856702e608240ff8017004a009c00c80110aad009e005844f064e) (ReplayFast.packedGroup 1 0x409f873d0003001c0008003000a008c0038005000600043a640078012113c0028001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13875 : (runProg 6 (evenMask 217) (s13875,get4 s13875 0) p13875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h78 h87 h88 h90 h93 h94 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u93 (R u90 Z1546 90) 93) 94)
  have u86 := (R u94 (R u93 (R u90 Z1550 90) 93) 94)
  have u126 := (R u94 (R u93 (R u90 Z1552 90) 93) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13875 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u94 (R u93 Z1497 93) 94),(R u49 Z2902 49),(R Z4887 u126 126)⟩,⟨(R u23 Z320 23),Z2080,Z3417,(R Z5083 u78 78)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 Z2300 45),Z3831,(R Z5312 u126 126)⟩,⟨(R (R Z1091 u86 86) u87 87),(R u113 Z2553 113),Z4280,(R (R Z6028 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7530 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1623 u87 87) u91 91) u96 96),(R u43 Z3005 43),(R Z4922 u86 86)⟩,⟨(R Z400 u88 88),Z2176,Z3465,(R Z5162 u78 78)⟩,⟨Z776,(R u109 Z2328 109),Z3881,(R (R (R (R Z5465 u38 38) u86 86) u96 96) u102 102)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z2665,(R (R Z4592 u38 38) u102 102),(R (R Z6532 u64 64) u128 128)⟩⟩,⟨⟨Z141,Z1807,Z3087,(R Z4962 u86 86)⟩,⟨(R u90 Z505 90),(R u43 Z2225 43),Z3641,(R (R Z5188 u78 78) u126 126)⟩,⟨Z906,(R u109 (R u107 Z2421 107) 109),Z4054,(R Z5774 u96 96)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z2757 u38 38),(R (R Z4648 u38 38) u102 102),Z6803⟩⟩,⟨⟨Z192,Z2017,Z3211,(R Z5040 u126 126)⟩,⟨(R Z590 u16 16),(R u43 Z2248 43),Z3737,(R (R Z5275 u96 96) u126 126)⟩,⟨(R u24 Z996 24),(R u113 Z2511 113),(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R (R Z5826 u38 38) u102 102) u126 126)⟩,⟨Z1413,Z2834,(R Z4763 u78 78),(R (R Z6970 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7408,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1572,Z2952,Z4898⟩,⟨(R Z347 u87 87),Z2092,Z3436,(R (R Z5097 u78 78) u86 86)⟩,⟨(R (R Z695 u16 16) u30 30),(R u45 Z2308 45),Z3860,(R Z5376 u96 96)⟩,⟨(R u24 Z1107 24),(R u49 Z2591 49),Z4302,(R Z6172 u16 16)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7608,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u43 (R u27 Z3018 27) 43),Z4931⟩,⟨(R u1 Z420 1),Z2203,Z3553,(R (R (R Z5166 u38 38) u78 78) u102 102)⟩,⟨Z821,(R u45 Z2333 45),Z3885,(R Z5499 u86 86)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z2673,Z4620,(R (R Z6712 u64 64) u128 128)⟩⟩,⟨⟨Z172,Z1840,Z3102,(R Z5016 u96 96)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u107 Z2233 107),Z3684,(R (R Z5200 u38 38) u102 102)⟩,⟨(R u27 (R u23 Z941 23) 27),(R (R Z2459 u16 16) u64 64),(R (R Z4092 u38 38) u102 102),(R Z5780 u96 96)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z4714 u126 126),(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z2022,(R Z3236 u64 64),Z5051⟩,⟨Z613,(R u43 Z2252 43),Z3760,(R (R Z5288 u38 38) u102 102)⟩,⟨(R u24 Z1002 24),(R u113 Z2517 113),(R Z4170 u78 78),(R (R Z5831 u38 38) u102 102)⟩,⟨(R u27 Z1421 27),(R Z2838 u87 87),Z4780,(R (R Z7172 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7419,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1580 23),(R u90 Z2976 90),Z4902⟩,⟨Z353,(R Z2098 u102 102),Z3452,(R (R Z5148 u78 78) u96 96)⟩,⟨(R Z747 u16 16),(R u45 Z2312 45),Z3864,(R (R Z5391 u38 38) u102 102)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u113 Z2616 113),(R (R (R Z4558 u38 38) u96 96) u102 102),(R Z6252 u16 16)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z7841 u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u113 (R u65 Z1723 65) 113),(R u107 Z3037 107),Z4936⟩,⟨Z472,(R u43 Z2212 43),Z3578,(R (R (R (R Z5170 u38 38) u78 78) u102 102) u126 126)⟩,⟨(R (R Z829 u78 78) u96 96),(R u109 Z2356 109),(R Z3980 u78 78),(R Z5755 u96 96)⟩,⟨(R u24 Z1215 24),(R u49 Z2687 49),(R (R Z4627 u38 38) u102 102),Z6759⟩⟩,⟨⟨Z184,Z1861,(R u45 Z3119 45),Z5024⟩,⟨(R u107 Z547 107),(R u107 Z2240 107),Z3708,(R Z5217 u86 86)⟩,⟨(R Z986 u91 91),Z2483,Z4120,(R (R Z5786 u96 96) u126 126)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u23 Z2797 23),(R Z4732 u126 126),(R Z6919 u16 16)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z2046,(R Z3261 u128 128),(R Z5056 u126 126)⟩,⟨Z617,(R u107 Z2272 107),Z3764,Z5298⟩,⟨(R u24 Z1008 24),(R u49 Z2527 49),Z4190,(R (R Z5836 u38 38) u102 102)⟩,⟨Z1433,(R u24 Z2856 24),(R Z4808 u86 86),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7464,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u27 (R u23 Z1590 23) 27),(R u90 Z2988 90),(R (R (R Z4913 u38 38) u78 78) u102 102)⟩,⟨Z386,(R u109 (R u107 Z2140 107) 109),Z3460,(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨Z756,(R u109 Z2317 109),Z3875,Z5411⟩,⟨(R u24 (R u23 Z1155 23) 24),Z2646,(R Z4570 u96 96),(R (R (R Z6292 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1780 u102 102),(R Z3073 u64 64),(R Z4950 u126 126)⟩,⟨Z489,(R u43 Z2221 43),Z3616,(R Z5178 u78 78)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2395 43) 45),Z4030,(R (R (R Z5764 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1221 24),(R u113 Z2719 113),(R (R Z4640 u38 38) u102 102),Z6790⟩⟩,⟨⟨Z188,Z1884,(R (R Z3180 u30 30) u64 64),(R (R Z5030 u38 38) u102 102)⟩,⟨Z565,(R u43 Z2244 43),Z3716,(R Z5271 u96 96)⟩,⟨Z992,(R u49 Z2505 49),(R (R Z4149 u78 78) u96 96),(R (R Z5822 u38 38) u102 102)⟩,⟨(R u27 Z1382 27),Z2818,Z4748,Z6942⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z2054,Z3323,(R Z5067 u78 78)⟩,⟨(R u45 Z633 45),(R u107 Z2276 107),Z3810,Z5307⟩,⟨(R Z1037 u88 88),(R u113 Z2549 113),Z4226,Z5865⟩,⟨Z1459,Z2878,(R (R Z4877 u38 38) u102 102),(R (R (R Z7361 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u94 (R u93 Z1500 93) 94),Z2942,Z4894⟩,⟨Z328,Z2083,Z3432,(R (R Z5093 u78 78) u86 86)⟩,⟨(R (R Z692 u16 16) u30 30),(R u45 Z2301 45),Z3842,(R (R (R Z5319 u38 38) u86 86) u102 102)⟩,⟨(R u24 Z1096 24),(R u113 Z2554 113),(R (R Z4284 u38 38) u102 102),(R Z6040 u16 16)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7545 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1630 24),(R u43 (R u27 Z3009 27) 43),(R Z4927 u96 96)⟩,⟨(R Z404 u88 88),Z2177,Z3467,(R (R Z5163 u78 78) u126 126)⟩,⟨Z808,Z2329,Z3882,(R Z5478 u86 86)⟩,⟨(R u24 (R u23 Z1205 23) 24),Z2666,Z4600,(R (R Z6568 u64 64) u128 128)⟩⟩,⟨⟨Z158,(R u107 Z1815 107),(R Z3099 u128 128),(R Z4963 u86 86)⟩,⟨(R Z507 u78 78),(R u107 Z2228 107),Z3649,(R (R Z5190 u78 78) u126 126)⟩,⟨(R Z907 u26 26),Z2435,(R Z4062 u86 86),(R Z5775 u96 96)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R Z2781 u102 102) u126 126),Z4680,Z6829⟩⟩,⟨⟨Z193,Z2018,(R Z3232 u64 64),Z5047⟩,⟨(R Z591 u16 16),(R u43 Z2249 43),Z3756,(R Z5283 u126 126)⟩,⟨Z999,(R u113 Z2513 113),(R Z4166 u78 78),(R (R Z5827 u38 38) u102 102)⟩,⟨(R u27 Z1418 27),(R Z2835 u87 87),(R (R Z4766 u78 78) u126 126),(R (R (R Z7067 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7410 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u27 (R u23 Z1577 23) 27),Z2958,(R Z4899 u126 126)⟩,⟨Z348,Z2093,Z3437,(R (R Z5099 u78 78) u86 86)⟩,⟨(R (R Z697 u16 16) u30 30),(R u45 Z2309 45),Z3861,(R Z5377 u96 96)⟩,⟨(R u24 Z1108 24),(R u113 Z2602 113),(R Z4308 u126 126),(R (R Z6232 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7611 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u107 Z3028 107),Z4932⟩,⟨(R u1 Z423 1),Z2204,Z3561,(R (R (R Z5167 u38 38) u78 78) u102 102)⟩,⟨(R (R Z824 u78 78) u96 96),(R u45 Z2335 45),Z3886,(R Z5502 u86 86)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z2674,(R (R Z4624 u38 38) u102 102),Z6749⟩⟩,⟨⟨Z175,Z1841,(R Z3103 u128 128),(R Z5017 u96 96)⟩,⟨(R u43 (R u27 Z531 27) 43),(R u107 Z2234 107),Z3686,Z5203⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z2460 u16 16) u64 64),Z4100,(R (R Z5781 u96 96) u126 126)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z2787,(R Z4716 u126 126),Z6875⟩⟩,⟨⟨(R u65 Z239 65),Z2038,Z3237,(R Z5052 u126 126)⟩,⟨Z614,(R u107 Z2269 107),Z3761,(R (R Z5289 u38 38) u102 102)⟩,⟨Z1005,(R u113 Z2518 113),(R Z4172 u78 78),(R (R Z5832 u38 38) u102 102)⟩,⟨(R u27 Z1422 27),(R Z2839 u87 87),(R Z4782 u126 126),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7422 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u23 Z1581 23),(R u90 Z2982 90),(R Z4903 u126 126)⟩,⟨(R u24 Z356 24),(R u45 (R u43 Z2103 43) 45),Z3454,(R (R (R (R Z5149 u38 38) u78 78) u96 96) u102 102)⟩,⟨(R Z748 u16 16),(R u109 Z2314 109),Z3866,(R (R (R Z5395 u38 38) u102 102) u126 126)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u113 Z2617 113),(R (R (R Z4560 u38 38) u96 96) u102 102),(R Z6276 u16 16)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7852 u64 64) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1731,(R u107 Z3042 107),(R (R Z4944 u38 38) u102 102)⟩,⟨(R Z480 u26 26),(R u43 Z2213 43),Z3613,(R (R (R Z5171 u38 38) u78 78) u102 102)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 (R u43 Z2383 43) 45),Z3988,(R (R (R Z5761 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1216 24),(R u49 Z2693 49),(R (R Z4628 u38 38) u102 102),Z6762⟩⟩,⟨⟨Z185,Z1875,(R u109 Z3143 109),Z5025⟩,⟨(R u107 Z551 107),(R u107 Z2241 107),Z3710,(R Z5219 u86 86)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z2484 u128 128),(R Z4122 u78 78),(R (R Z5790 u38 38) u102 102)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R u23 Z2805 23),(R Z4736 u86 86),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z2047,(R Z3262 u128 128),(R (R Z5058 u78 78) u86 86)⟩,⟨(R u45 Z622 45),(R u107 Z2273 107),Z3765,Z5303⟩,⟨Z1025,(R u49 Z2530 49),Z4218,(R (R (R Z5837 u38 38) u102 102) u126 126)⟩,⟨(R u90 Z1453 90),(R Z2861 u64 64),(R Z4810 u86 86),(R Z7310 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7480,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z1591 27),(R u90 Z2992 90),(R Z4916 u78 78)⟩,⟨Z390,(R u109 (R u107 Z2141 107) 109),Z3462,(R (R Z5156 u78 78) u96 96)⟩,⟨Z758,(R u109 Z2323 109),Z3876,Z5412⟩,⟨(R u24 (R u23 Z1158 23) 24),Z2648,(R Z4572 u96 96),(R (R Z6348 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1782 u102 102),(R Z3075 u64 64),Z4951⟩,⟨(R u90 Z499 90),(R u43 Z2222 43),Z3618,(R Z5184 u78 78)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 (R u107 Z2409 107) 109),(R Z4044 u126 126),(R (R (R Z5765 u38 38) u96 96) u102 102)⟩,⟨(R (R Z1279 u26 26) u29 29),(R u113 Z2720 113),(R (R (R Z4642 u38 38) u102 102) u126 126),(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨Z189,Z1885,(R (R Z3181 u30 30) u64 64),(R (R Z5033 u38 38) u102 102)⟩,⟨(R Z586 u16 16),(R u43 Z2245 43),Z3719,(R Z5272 u96 96)⟩,⟨Z993,(R u113 Z2507 113),(R (R Z4150 u78 78) u96 96),(R (R Z5823 u38 38) u102 102)⟩,⟨(R u27 Z1383 27),Z2821,(R Z4751 u78 78),(R (R Z6945 u64 64) u128 128)⟩⟩,⟨⟨Z300,Z2056,Z3337,(R Z5068 u78 78)⟩,⟨(R u109 Z657 109),(R u107 Z2277 107),Z3823,(R Z5308 u126 126)⟩,⟨(R Z1038 u88 88),(R u113 Z2550 113),Z4234,(R Z5868 u126 126)⟩,⟨(R (R Z1464 u91 91) u96 96),(R Z2887 u128 128),(R (R Z4879 u38 38) u102 102),(R (R (R Z7376 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7401,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u94 (R u93 Z1501 93) 94),Z2946,(R Z4896 u126 126)⟩,⟨Z331,Z2084,Z3433,(R (R (R (R Z5094 u38 38) u78 78) u86 86) u102 102)⟩,⟨(R Z693 u16 16),(R u45 Z2306 45),Z3858,(R Z5373 u96 96)⟩,⟨(R u24 Z1098 24),(R u113 Z2556 113),Z4294,(R (R Z6100 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7556 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u43 Z3011 43),Z4928⟩,⟨(R Z405 u88 88),Z2178,Z3488,(R Z5164 u78 78)⟩,⟨Z810,(R u45 Z2330 45),Z3883,(R (R (R (R Z5486 u38 38) u86 86) u102 102) u126 126)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z2671,Z4602,(R (R Z6628 u64 64) u128 128)⟩⟩,⟨⟨Z159,Z1833,(R Z3100 u128 128),(R (R (R Z5013 u38 38) u96 96) u102 102)⟩,⟨Z512,(R u107 Z2229 107),Z3656,(R (R Z5192 u78 78) u126 126)⟩,⟨(R Z908 u26 26),(R Z2457 u16 16),(R Z4084 u96 96),(R (R Z5777 u96 96) u126 126)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z2782 u86 86) u126 126),(R Z4688 u126 126),Z6843⟩⟩,⟨⟨(R u65 Z221 65),Z2020,(R Z3234 u64 64),(R Z5049 u126 126)⟩,⟨Z608,(R u43 Z2250 43),Z3758,(R (R Z5286 u38 38) u102 102)⟩,⟨(R u24 Z1000 24),(R u113 Z2514 113),(R Z4168 u78 78),(R (R Z5829 u38 38) u102 102)⟩,⟨(R u27 Z1419 27),(R Z2836 u87 87),(R Z4767 u78 78),Z7149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7413,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z1578 27),Z2963,Z4900⟩,⟨(R Z349 u87 87),Z2094,Z3439,(R (R (R Z5100 u78 78) u86 86) u126 126)⟩,⟨Z724,(R u45 Z2310 45),Z3862,(R (R Z5380 u96 96) u126 126)⟩,⟨(R u24 Z1111 24),(R u113 Z2605 113),(R Z4350 u86 86),(R Z6236 u16 16)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7747 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u107 Z3031 107),Z4933⟩,⟨Z455,Z2205,Z3572,(R (R (R Z5168 u38 38) u78 78) u102 102)⟩,⟨(R (R Z826 u78 78) u96 96),(R u45 Z2336 45),(R (R Z3942 u38 38) u102 102),(R Z5503 u86 86)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z2675,(R (R Z4625 u38 38) u102 102),Z6753⟩⟩,⟨⟨Z178,Z1847,(R Z3104 u128 128),(R Z5018 u96 96)⟩,⟨(R u107 Z542 107),(R u107 Z2238 107),Z3688,(R Z5206 u126 126)⟩,⟨(R (R Z984 u87 87) u91 91),Z2479,Z4102,(R Z5782 u96 96)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2795,Z4720,(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨Z247,Z2043,(R Z3258 u128 128),Z5053⟩,⟨Z615,(R u107 Z2270 107),Z3762,(R (R (R Z5290 u38 38) u102 102) u126 126)⟩,⟨(R u24 Z1006 24),(R u113 Z2521 113),(R (R Z4184 u78 78) u126 126),(R (R (R Z5833 u38 38) u102 102) u126 126)⟩,⟨(R u27 Z1423 27),Z2840,(R Z4789 u96 96),(R Z7293 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7448,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1582,Z2986,(R (R Z4906 u78 78) u86 86)⟩,⟨Z380,(R u109 (R u107 Z2129 107) 109),Z3456,(R (R Z5152 u78 78) u96 96)⟩,⟨(R Z749 u16 16),(R u109 Z2315 109),Z3873,(R (R Z5396 u38 38) u102 102)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z2628,(R Z4566 u96 96),(R Z6288 u16 16)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1756 u38 38),(R Z3047 u91 91),Z4947⟩,⟨(R Z484 u26 26),(R u43 Z2214 43),Z3614,(R Z5172 u78 78)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 (R u43 Z2393 43) 45),(R Z4012 u96 96),(R (R (R Z5762 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1219 24),(R u113 Z2708 113),(R (R Z4632 u38 38) u102 102),(R (R (R Z6778 u16 16) u64 64) u128 128)⟩⟩,⟨⟨Z186,Z1879,(R u109 Z3145 109),(R Z5027 u126 126)⟩,⟨(R u107 Z556 107),Z2242,Z3713,(R Z5221 u86 86)⟩,⟨Z989,(R Z2485 u128 128),(R Z4126 u78 78),(R (R (R Z5794 u38 38) u102 102) u126 126)⟩,⟨(R u90 Z1353 90),(R u23 Z2807 23),Z4746,Z6933⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z2048,Z3263,(R (R Z5063 u78 78) u96 96)⟩,⟨(R u45 Z625 45),(R u107 Z2274 107),Z3774,(R Z5305 u126 126)⟩,⟨Z1031,(R u49 Z2531 49),(R (R Z4222 u38 38) u102 102),(R Z5848 u126 126)⟩,⟨(R u90 Z1454 90),Z2867,(R Z4859 u96 96),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7500 u64 64) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u23 Z1592 23),(R Z2993 u126 126),(R (R Z4919 u78 78) u126 126)⟩,⟨Z394,Z2155,Z3463,(R (R (R Z5157 u38 38) u78 78) u102 102)⟩,⟨Z772,(R u109 Z2325 109),Z3878,(R Z5415 u126 126)⟩,⟨(R u24 (R u23 Z1202 23) 24),Z2651,(R (R Z4584 u96 96) u126 126),(R (R Z6400 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z128 65),Z1784,(R Z3077 u64 64),(R Z4957 u86 86)⟩,⟨Z500,(R u43 Z2223 43),Z3619,(R (R Z5185 u78 78) u126 126)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 (R u107 Z2419 107) 109),Z4048,(R (R (R (R Z5766 u38 38) u96 96) u102 102) u126 126)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R u113 Z2726 113),(R (R (R Z4644 u38 38) u102 102) u126 126),Z6796⟩⟩,⟨⟨Z190,Z1888,(R (R Z3182 u30 30) u64 64),(R (R (R Z5034 u38 38) u102 102) u126 126)⟩,⟨(R Z587 u16 16),(R u43 Z2246 43),Z3722,(R Z5273 u96 96)⟩,⟨(R u24 Z994 24),(R u113 Z2509 113),(R (R Z4152 u78 78) u96 96),(R (R Z5824 u38 38) u102 102)⟩,⟨(R u27 Z1384 27),Z2827,(R (R Z4758 u78 78) u96 96),Z6961⟩⟩,⟨⟨Z309,Z2057,Z3339,(R (R Z5071 u78 78) u126 126)⟩,⟨(R u109 Z659 109),(R u107 Z2278 107),Z3827,Z5309⟩,⟨(R Z1040 u88 88),(R u113 Z2551 113),(R Z4246 u126 126),(R Z5871 u126 126)⟩,⟨(R u94 (R u93 Z1493 93) 94),(R (R Z2891 u88 88) u128 128),(R (R (R Z4881 u38 38) u102 102) u126 126),(R (R (R Z7382 u16 16) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7406,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1518 93),Z2949,Z4897⟩,⟨Z335,Z2085,Z3434,(R (R Z5096 u78 78) u86 86)⟩,⟨(R (R Z694 u16 16) u30 30),(R u45 Z2307 45),Z3859,(R (R (R Z5374 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1099 24),(R u113 Z2558 113),Z4298,(R (R Z6168 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7558,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1678,(R u43 Z3016 43),(R (R Z4929 u38 38) u102 102)⟩,⟨(R u1 Z414 1),Z2202,Z3496,(R (R (R Z5165 u38 38) u78 78) u102 102)⟩,⟨Z812,(R u45 Z2332 45),Z3884,(R (R (R Z5487 u38 38) u86 86) u102 102)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z2672,(R Z4616 u126 126),(R (R Z6688 u64 64) u128 128)⟩⟩,⟨⟨Z161,Z1837,(R Z3101 u128 128),(R Z5015 u96 96)⟩,⟨(R u43 Z519 43),(R u107 Z2230 107),Z3680,(R Z5198 u96 96)⟩,⟨(R Z932 u86 86),(R (R Z2458 u16 16) u64 64),(R (R Z4090 u38 38) u102 102),(R Z5779 u96 96)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R (R Z2784 u86 86) u102 102) u126 126),Z4692,(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z2021,(R Z3235 u64 64),Z5050⟩,⟨Z612,(R u43 Z2251 43),Z3759,(R (R Z5287 u38 38) u102 102)⟩,⟨(R u24 Z1001 24),(R u113 Z2516 113),(R Z4169 u78 78),(R (R (R Z5830 u38 38) u102 102) u126 126)⟩,⟨(R u27 Z1420 27),(R Z2837 u87 87),(R (R Z4776 u38 38) u102 102),(R (R Z7151 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7415,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1579 27),(R Z2968 u26 26),(R Z4901 u126 126)⟩,⟨(R Z352 u87 87),Z2095,Z3451,(R (R Z5101 u78 78) u86 86)⟩,⟨(R Z746 u16 16),(R u45 Z2311 45),Z3863,(R Z5388 u126 126)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u113 Z2614 113),(R Z4556 u96 96),(R Z6240 u16 16)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7831 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u107 Z3033 107),(R Z4935 u126 126)⟩,⟨Z459,Z2206,Z3575,(R (R (R Z5169 u38 38) u78 78) u102 102)⟩,⟨(R (R Z827 u78 78) u96 96),(R u45 Z2339 45),Z3976,(R (R (R Z5753 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1214 24),Z2677,(R (R Z4626 u38 38) u102 102),Z6754⟩⟩,⟨⟨Z181,Z1850,(R u45 Z3108 45),Z5023⟩,⟨(R u107 Z545 107),(R u107 Z2239 107),Z3707,Z5207⟩,⟨(R Z985 u87 87),(R Z2482 u128 128),(R Z4116 u126 126),(R (R Z5784 u96 96) u126 126)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R u23 Z2796 23),(R Z4722 u126 126),(R Z6917 u16 16)⟩⟩,⟨⟨Z261,Z2044,(R Z3260 u128 128),(R Z5054 u126 126)⟩,⟨Z616,(R u107 Z2271 107),Z3763,(R (R Z5291 u38 38) u102 102)⟩,⟨(R u24 Z1007 24),(R u49 Z2524 49),(R Z4188 u78 78),(R (R Z5834 u38 38) u102 102)⟩,⟨Z1432,(R u24 Z2850 24),(R Z4797 u126 126),(R Z7294 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7452 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 (R u23 Z1589 23) 27),(R u90 Z2987 90),(R (R Z4911 u78 78) u96 96)⟩,⟨Z381,(R u109 (R u107 Z2139 107) 109),Z3458,(R (R Z5153 u78 78) u96 96)⟩,⟨Z750,(R u109 Z2316 109),Z3874,Z5403⟩,⟨(R u24 (R u23 Z1154 23) 24),Z2645,(R Z4568 u96 96),(R (R (R Z6289 u16 16) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1779 u102 102),Z3052,Z4948⟩,⟨(R u90 Z488 90),(R u43 Z2217 43),Z3615,(R Z5175 u78 78)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2394 43) 45),(R (R Z4020 u38 38) u102 102),(R (R (R Z5763 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z1220 24),(R u113 Z2718 113),(R (R Z4636 u38 38) u102 102),Z6783⟩⟩,⟨⟨Z187,Z1882,(R u109 (R u93 Z3147 93) 109),Z5028⟩,⟨(R Z559 u91 91),(R u43 Z2243 43),Z3715,(R (R (R Z5269 u38 38) u96 96) u102 102)⟩,⟨(R u24 Z990 24),(R Z2486 u128 128),(R (R Z4130 u78 78) u86 86),(R (R Z5817 u38 38) u102 102)⟩,⟨(R u90 Z1357 90),Z2815,Z4747,Z6936⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z2049,Z3317,(R (R (R Z5065 u38 38) u78 78) u102 102)⟩,⟨(R u45 Z631 45),(R u107 Z2275 107),Z3799,Z5306⟩,⟨(R Z1036 u88 88),(R u49 Z2532 49),(R (R Z4224 u38 38) u102 102),(R Z5858 u126 126)⟩,⟨(R u90 Z1455 90),Z2872,(R (R (R Z4860 u38 38) u96 96) u102 102),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z7526,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u93 Z1614 93),Z2999,Z4921⟩,⟨Z397,Z2175,Z3464,(R Z5159 u78 78)⟩,⟨Z773,(R u109 Z2326 109),Z3880,(R Z5417 u126 126)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z2659,(R Z4588 u96 96),(R (R Z6448 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),(R u43 Z1789 43),(R Z3078 u64 64),(R Z4961 u86 86)⟩,⟨(R u90 Z501 90),(R u43 Z2224 43),Z3620,(R Z5186 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2420 107) 109),(R Z4052 u78 78),(R (R (R Z5767 u38 38) u96 96) u102 102)⟩,⟨(R u93 (R u90 Z1287 90) 93),Z2749,(R (R Z4646 u38 38) u102 102),Z6801⟩⟩,⟨⟨Z191,(R Z1939 u102 102),(R (R Z3184 u30 30) u64 64),(R (R Z5035 u38 38) u102 102)⟩,⟨(R Z588 u16 16),(R u43 Z2247 43),Z3735,(R Z5274 u96 96)⟩,⟨(R u24 Z995 24),(R u113 Z2510 113),(R (R (R Z4158 u38 38) u78 78) u102 102),(R (R Z5825 u38 38) u102 102)⟩,⟨(R u27 Z1385 27),Z2830,(R (R (R Z4760 u38 38) u78 78) u102 102),Z6967⟩⟩,⟨⟨(R u23 Z310 23),Z2058,Z3412,(R (R Z5078 u78 78) u96 96)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u45 Z2299 45),Z3830,(R Z5310 u126 126)⟩,⟨(R Z1041 u88 88),(R u113 Z2552 113),Z4252,Z5997⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z2892 u88 88) u128 128),(R (R Z4882 u38 38) u102 102),(R (R (R Z7394 u16 16) u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13875 ok13875)
