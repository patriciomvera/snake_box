import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s32421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 1008919579315667022) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1080966172666970158) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 122608297689148) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322675) (lf 9297978751853001097240) (lf 135802505322675) (lf 135802505322675)) (node (lf 696403) (lf 123158993305676) (lf 696403) (lf 696403)) (node (lf 62129856913489) (lf 8781713103371979554824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 10603487262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 9150666026733141884986) (lf 680011) (lf 680011)) (node (lf 16712130791) (lf 882802294994272292) (lf 16712130791) (lf 16712130791))) (node (node (lf 88858040197222780681601030) (lf 15033172003) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 8265060171711282511912) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 9298276022413756923988) (lf 16443613413) (lf 16443613413)) (node (lf 138554573062336) (lf 1098979475960266808) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 61026049810447) (lf 6715326495137909162008) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 1117004865827602478) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792429645) (lf 639585917903945736) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 8265060162915189489688) (lf 66524279136281) (lf 66524279136281)) (node (lf 134154714497220) (lf 136355548954736) (lf 134154714497220) (lf 134154714497220)) (node (lf 132507057856721) (lf 8707628892800135020558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684850667656) (lf 1116999920575774750) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228341791) (lf 7822320294045380313118) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 9150512907644345892928) (lf 8389369941) (lf 8389369941)) (node (lf 16712114393) (lf 8781587017975575740452) (lf 16712114393) (lf 16712114393))) (node (node (lf 57727112241189) (lf 878307492667850806) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1004403881503293454) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 1044949474571255888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685160) (lf 94568200896536) (lf 131954281685160) (lf 131954281685160)) (node (lf 53331750412361) (lf 113261912113206) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 765686707470549000) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113260302033030) (lf 3391869) (lf 113260302033030) (lf 113260302033030)) (node (lf 1116998273120780456) (lf 7527028273677414498334) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2023635) (lf 9298059833138968330294) (lf 2023635) (lf 2023635)) (node (lf 16846315699) (lf 1071934784022216718) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302681) (lf 1597486) (lf 1302681) (lf 1302681)) (node (lf 1441187619047702584) (lf 9150593953745941037086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 8855365006862502707272) (lf 942183) (lf 942183)) (node (lf 16846250171) (lf 8781587019075087368230) (lf 16846250171) (lf 16846250171))) (node (node (lf 97318121824393) (lf 1008913531397734458) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 9150503889449974857772) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 950352991003951142) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293461) (lf 8707800052675719594040) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 1677795335) (lf 1677795335)) (node (lf 31339772796967) (lf 100065759117336) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912858317001) (lf 112163071557696) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449960495) (lf 855758700152324104) (lf 7449960495) (lf 7449960495))) (node (node (lf 1243039678052057092) (lf 10939990040) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 138001528610987) (lf 1008893184392413214) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288921) (lf 7822284280641524072506) (lf 6510288921) (lf 6510288921)) (node (lf 139104933028053) (lf 11811651604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 12482797626) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8855446073854818779212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 210014909153342) (lf 1071950177185005610) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 8560081976655523119240) (lf 1135012670153392192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231115) (lf 14227767342) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 14966718524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309861) (lf 8560226103384309628990) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 548875) (lf 548875)) (node (lf 59927477723173) (lf 1080980471888609364) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432133) (lf 918839882200645678) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 129757338239036) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171595) (lf 3309929) (lf 1171595) (lf 1171595)) (node (lf 7010591510958326464662) (lf 8264979098121896673304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 116562057658446) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 7674584203072756809742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330428896601853558792) (lf 819741997224189982) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592315) (lf 9297978755151535980574) (lf 4362592315) (lf 4362592315)) (node (lf 1007643) (lf 8265042170506912530496) (lf 1007643) (lf 1007643)) (node (lf 1117028513516142774) (lf 1071953479344177188) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 88859811120685952352403462) (lf 16107044899) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 8855364989270316662824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 116010289004552) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 127555160834108) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 61027123585039) (lf 7600770210677578252312) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717199) (lf 1080977167783411758) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 936823494652624904) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154239495) (lf 3178869) (lf 3154239495) (lf 3154239495)) (node (lf 66524279021593) (lf 9150512885654113337368) (lf 66524279021593) (lf 66524279021593)) (node (lf 729111) (lf 7379535399074901999670) (lf 729111) (lf 729111)) (node (lf 16175145169) (lf 855780695753605134) (lf 16175145169) (lf 16175145169))) (node (node (lf 3959644179) (lf 864783498371137576) (lf 3959644179) (lf 3959644179)) (node (lf 4228243487) (lf 9298059819944828796958) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 9150539929242110165056) (lf 1826975) (lf 1826975)) (node (lf 16711884985) (lf 765703200144965670) (lf 16711884985) (lf 16711884985))) (node (node (lf 31338833158153) (lf 927841584031490102) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 116559775957036) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 14161412116) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 1062977067220303976) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 2617368583) (lf 2617368583)) (node (lf 11289920815357227327522) (lf 9297933715856727310360) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510223439) (lf 136351656640566) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368016167084) (lf 828759097586679816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 149538950201352) (lf 3359103) (lf 149538950201352) (lf 149538950201352)) (node (lf 1531963) (lf 8264916051025648255006) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 7822347328837284118582) (lf 1826967) (lf 1826967)) (node (lf 68727329415253) (lf 7674728318260832927758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1581209) (lf 107215269134382) (lf 1581209) (lf 1581209)) (node (lf 106115691389105) (lf 9298275992726942973982) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 9298113886230101524552) (lf 1925349) (lf 1925349)) (node (lf 68727329366077) (lf 828759099868381226) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716705222821) (lf 1135014320964337722) (lf 101716705222821) (lf 101716705222821)) (node (lf 119310502109321) (lf 8265096202707324796972) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 950357389318963242) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490073) (lf 1062953972912341052) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899151881) (lf 3375457) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730989123407855638) (lf 112160387203096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132505178595529) (lf 131954281152576) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 1062924286098374664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910023) (lf 878307490654584856) (lf 1677910023) (lf 1677910023)) (node (lf 137451705688234) (lf 100066161770526) (lf 137451705688234) (lf 137451705688234)) (node (lf 15101272277) (lf 7600959380553625829434) (lf 15101272277) (lf 15101272277)) (node (lf 1135043461982863588) (lf 107756703416340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10773348921001831055364) (lf 12885450816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 116559507521576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 9298276018015710412876) (lf 7047258181) (lf 7047258181)) (node (lf 16980582641) (lf 8707908131370195288106) (lf 16980582641) (lf 16980582641))) (node (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 16912449582) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 122609506582608) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227943) (lf 8707800059272789360708) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 1117015865977405536) (lf 15906218155) (lf 15906218155)) (node (lf 1695823) (lf 1080969471201902638) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 1062965523690389572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 7600923333064909127704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 138552290541646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 747675607495917582) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 878304192522305566) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356146207) (lf 9297996769550045495326) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 7600977398250670227520) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164312) (lf 882795691481989156) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 819747502366670982) (lf 16643981347) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 11543101484) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 950367282642059272) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 936853187909517374) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 106114751766697) (lf 9297870665461944008728) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 1080987063388209198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 7674584199774221926408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 3375481) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288719513) (lf 9298113859841822457880) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 7600923349557583544374) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 1071953477867782158) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1288046537603203086) (lf 11543273516) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 864796144299327646) (lf 8855355976573503766558) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556802136) (lf 9298239982621621616704) (lf 193520556802136) (lf 193520556802136)) (node (lf 8389615675) (lf 1044931881714122790) (lf 8389615675) (lf 8389615675))) (node (node (lf 10920724715757726105608) (lf 1080963977066709046) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485877828) (lf 138550008840236) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 950352990869733412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 1099008063262589036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 133603213598867) (lf 864774695634190360) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448841) (lf 112162668904506) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 936845488643768328) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 10603577374) (lf 33539064487979) (lf 33539064487979)) (node (lf 9076798002143725928598) (lf 9298113876334496874550) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250681444) (lf 9002947934765865107470) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 303139) (lf 136352529055790) (lf 303139) (lf 303139)) (node (lf 12953526449) (lf 864783491727212584) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 9150666034429723279432) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 936845490925469738) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521160357) (lf 954868685058244672) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 9298167914032467279916) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 950367284923760682) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 1044949469739221052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325703) (lf 3490145) (lf 92919001325703) (lf 92919001325703)) (node (lf 101717107957911) (lf 131951596797976) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 113263120072776) (lf 132506252353741) (lf 132506252353741)) (node (lf 131957436268774) (lf 8560145008904202862600) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 10268893331) (lf 954870333587488792) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 112160789856286) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272265) (lf 9298059835337991585850) (lf 15101272265) (lf 15101272265)) (node (lf 1135043461982748884) (lf 1071971067906097172) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 774711505958748292) (lf 13422362691) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9298113889528636407886) (lf 7315693605) (lf 7315693605)) (node (lf 16980517057) (lf 97868346523698) (lf 16980517057) (lf 16980517057))) (node (node (lf 90068884532266470469812234) (lf 1135017070347386952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710789) (lf 954863182198259758) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052578913616040) (lf 129757338796140) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3162411) (lf 9003074071839315427408) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3326269) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 6198817661073102192664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920481182758551566) (lf 1117002666804314158) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722662989) (lf 1071979320820219984) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1417349) (lf 3375473) (lf 1417349) (lf 1417349)) (node (lf 35737953558553) (lf 7822320290746845429784) (lf 35737953558553) (lf 35737953558553)) (node (lf 1098997070630109380) (lf 138552693194836) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16175194321) (lf 792727002435371022) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393353) (lf 918841536971112478) (lf 12416393353) (lf 12416393353)) (node (lf 34638576148511) (lf 7822284265248361283614) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 9298077853035035983936) (lf 6510321749) (lf 6510321749)) (node (lf 16712130793) (lf 7674701308757696561188) (lf 16712130793) (lf 16712130793))) (node (node (lf 1035927981061849222) (lf 16912769148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 1116987273641312300) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 950352989393338382) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 936856486444400708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944616) (lf 7527028270378879615000) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523156041) (lf 102266795671606) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 747672308961034248) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 86871016292486) (lf 3506553) (lf 86871016292486) (lf 86871016292486)) (node (lf 136901614297241) (lf 9298275989428408090648) (lf 136901614297241) (lf 136901614297241)) (node (lf 1777863) (lf 9150449851752004452406) (lf 1777863) (lf 1777863)) (node (lf 16577896691) (lf 855761998687207438) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 1116999921515298860) (lf 10671546511) (lf 10671546511)) (node (lf 105565935550622) (lf 9150512888952648220702) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843409) (lf 8855355999663247949896) (lf 1843409) (lf 1843409)) (node (lf 16980599027) (lf 1062940778772791334) (lf 16980599027) (lf 16980599027))) (node (node (lf 101716168335525) (lf 878307492936286266) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7600959372857044434988) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 1004407181514620964) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178773) (lf 1071957873766400056) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376418857106) (lf 1008889885857529880) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192777) (lf 131953878499386) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211023) (lf 801715504489578504) (lf 7584211023) (lf 7584211023))) (node (node (lf 46730922074131) (lf 878288798956634136) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550665770) (lf 900806791724908574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 9298276005921082507318) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028083) (lf 90163980304404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 1080956277062221864) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8855365009061525962828) (lf 1990891) (lf 1990891)) (node (lf 16980599021) (lf 1098975077511102506) (lf 16980599021) (lf 16980599021))) (node (node (lf 128104984289417) (lf 1008911876090257472) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262138234951729288) (lf 12885426222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1062965521945559082) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 1071984262045827132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261111941) (lf 3195235) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802505339063) (lf 7527091320773662916632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080978823360118984) (lf 136352864600136) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 131407344877774) (lf 8707800026287440527368) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 12282159251) (lf 12282159251)) (node (lf 1423205656265465914) (lf 131951999451166) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16711884953) (lf 9150512904345811009594) (lf 16711884953) (lf 16711884953)) (node (lf 974963) (lf 765702100633337892) (lf 974963) (lf 974963))) (node (node (lf 1026915284114751620) (lf 13825761358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 9298023796645367906344) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 9298239990318203011150) (lf 15906709733) (lf 15906709733)) (node (lf 16175079617) (lf 936849889374634040) (lf 16175079617) (lf 16175079617))) (node (node (lf 1053944578930204834) (lf 1080976073842098252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12249124497688531386436) (lf 864793387331960878) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8255299691) (lf 116010825252920) (lf 8255299691) (lf 8255299691)) (lf 3359023))))) (node (node (node (node (node (lf 90119) (lf 3326259) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 1117005968225271886) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980293) (lf 1116994970222805038) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 116012436029500) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812294652502150) (lf 3211625) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135801968418983) (lf 7379535382582227583000) (lf 135801968418983) (lf 135801968418983)) (node (lf 942163) (lf 131955086458956) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 1071934784021889038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253401) (lf 10940039198) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 7527091324072197799966) (lf 35738356244535) (lf 35738356244535)) (node (lf 679963) (lf 9298276008120105762874) (lf 679963) (lf 679963)) (node (lf 16712130743) (lf 936845490522816548) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120685952419553314) (lf 15033720928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 8855355982071061905448) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 9150666047623862812768) (lf 15906676933) (lf 15906676933)) (node (lf 136355549806784) (lf 104465416306748) (lf 136355549806784) (lf 136355549806784)))) (node (node (node (lf 1597579) (lf 3473729) (lf 1597579) (lf 1597579)) (node (lf 34637770711055) (lf 7084261376612771282968) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 1135019264605519918) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792429613) (lf 7674485120582419595272) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2080497675) (lf 3539313) (lf 2080497675) (lf 2080497675)) (node (lf 35737953443865) (lf 8855355973274968883224) (lf 35737953443865) (lf 35737953443865)) (node (lf 729171) (lf 138554572243056) (lf 729171) (lf 729171)) (node (lf 132507057856689) (lf 801737500225060878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080595987) (lf 1134996726899245086) (lf 2080595987) (lf 2080595987)) (node (lf 34638307647519) (lf 8265042151815214858270) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389369933) (lf 9298086860234290741312) (lf 8389369933) (lf 8389369933)) (node (lf 16712114361) (lf 8781695104366632828964) (lf 16712114361) (lf 16712114361))) (node (node (lf 31338833174537) (lf 918834390481076278) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1004417075643023374) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 1062963873080770640) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 1080969475564863656) (lf 7822194189957278826520) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843434569) (lf 116560447045686) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 7231889363602151653384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1116998273120780440) (lf 94568603549726) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1728663) (lf 8265060179407863906358) (lf 1728663) (lf 1728663)) (node (lf 9224480056519836713138) (lf 7674701296663068655630) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1581215) (lf 107214597963822) (lf 1581215) (lf 1581215)) (node (lf 175926223028284) (lf 9298167906335885885470) (lf 175926223028284) (lf 175926223028284)) (node (lf 942187) (lf 9150512912042392404040) (lf 942187) (lf 942187)) (node (lf 1135045111048913082) (lf 8707908129171172032550) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 128104984289447) (lf 1080971125435793466) (lf 128104984289447) (lf 128104984289447)) (node (lf 119311039013061) (lf 7822347323339725979692) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751488355205487591464) (lf 116009617293350) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375385) (lf 8781587028970692018232) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1677795333) (lf 3359067) (lf 1677795333) (lf 1677795333)) (node (lf 34638441930791) (lf 102264782405656) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085573325) (lf 113262583201856) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 882780298319200264) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678253408260) (lf 10201096216) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 138001260109995) (lf 1080950779504082974) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901705) (lf 8265006138411358617658) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 114361021104148) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10773096719422698307588) (lf 13087752250) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069)) (node (lf 210014909087806) (lf 8560226092389193351210) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214411) (lf 15033172014) (lf 13893214411) (lf 13893214411)) (node (lf 132506789159081) (lf 116011228856382) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326245) (lf 8707800055974254477374) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1135023665269669972) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513101) (lf 927847081589604398) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 950373883335802942) (lf 16040943787) (lf 16040943787))) (node (node (lf 1400971) (lf 3342697) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925158) (lf 9150422813661565763608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171728) (lf 8781388847497343172622) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10330573011789929414664) (lf 819744752982736926) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356211759) (lf 7084387480700872769566) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696388744587329562) (lf 8855337980866691924032) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 2039929) (lf 1098975077108449316) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 16107462768) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 9150512894450206359592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 122607358771208) (lf 15369543845) (lf 15369543845)) (node (lf 3195139) (lf 129754184122428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 8264852997332330070040) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131405532684431) (lf 1117005965339246638) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824868412175078228012) (lf 792723703497785352) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3154370575) (lf 3195253) (lf 3154370575) (lf 3154370575)) (node (lf 11511308769138242404392) (lf 9298086838244058185752) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 679959) (lf 7822257256844736544822) (lf 679959) (lf 679959)) (node (lf 16175145137) (lf 936845489046421518) (lf 16175145137) (lf 16175145137))) (node (node (lf 3959644171) (lf 1008913530189774888) (lf 3959644171) (lf 3959644171)) (node (lf 106115691405495) (lf 7600977379558972555294) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 9298113881832055013440) (lf 1843297) (lf 1843297)) (node (lf 9187586568371679461560) (lf 828759099599945766) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57728185999397) (lf 954863187500105782) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 123156845821996) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 14160461844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162383) (lf 1071984266475061352) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 9597689991) (lf 9597689991)) (node (lf 11289920815357025861650) (lf 10200924184) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7583965263) (lf 138550679928886) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 96766150541320) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18254266382) (lf 3383707) (lf 18254266382) (lf 18254266382)) (node (lf 34638710399027) (lf 8855211861385427648542) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 8265069186607118663734) (lf 2023623) (lf 2023623)) (node (lf 68727597867109) (lf 8560226076996030562318) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1843353) (lf 109964249595950) (lf 1843353) (lf 1843353)) (node (lf 12953575601) (lf 94569274638376) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 8855446071655795523656) (lf 1990885) (lf 1990885)) (node (lf 68727329235005) (lf 96768432242730) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 97318121808009) (lf 900827140743299136) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 9150539918246993887276) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 950360687853895722) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522841) (lf 936856480001851452) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4899282953) (lf 3408225) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353743) (lf 136352327729216) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 1071931485487333384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 900827138058944536) (lf 3691192343) (lf 3691192343)) (node (lf 137451504287914) (lf 102265185058846) (lf 137451504287914) (lf 137451504287914)) (node (lf 14564368585) (lf 7822320309438543102010) (lf 14564368585) (lf 14564368585)) (node (lf 1135043461982863572) (lf 129749620326420) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10773348923200854310916) (lf 13087801408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 123156577386536) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258149) (lf 8265096221399022469198) (lf 7047258149) (lf 7047258149)) (node (lf 16980582625) (lf 8781695107665167712298) (lf 16980582625) (lf 16980582625))) (node (node (lf 32438747504683) (lf 1008916280780783688) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772246155) (lf 837769590141796398) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 127557510234216) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309863) (lf 8781587035567761784900) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 1135030264486920288) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806735) (lf 1116998268757737518) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 1098994320709419076) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3211631) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 8265006119719660945432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 123159530176596) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194349) (lf 7674593210272011567118) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893321) (lf 878307491057238046) (lf 10268893321) (lf 10268893321)) (node (lf 4362592303) (lf 7379562407478526738462) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 8265060184905422045248) (lf 2056403) (lf 2056403)) (node (lf 13872496543863466033208) (lf 936838887815741476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035927981128999074) (lf 16644333688) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217785703672605851654) (lf 837764092583591980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 936823494854443016) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 1044939578966605886) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 132503030833321) (lf 756688303369289752) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125265038) (lf 1117015860944044078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 8781388844198808289288) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723245044522893318) (lf 3408249) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 136902151184567) (lf 8855446045267516456984) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104419557378146326) (lf 7822284278442500816950) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 8255348851) (lf 8781451897892126474254) (lf 8255348851) (lf 8255348851))) (node (node (lf 1288063580369010710) (lf 13087637548) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 105565935583414) (lf 9150503881753393463326) (lf 105565935583414) (lf 105565935583414)) (node (lf 193520556802128) (lf 9298276011418640646208) (lf 193520556802128) (lf 193520556802128)) (node (lf 1007731) (lf 1062946280223637542) (lf 1007731) (lf 1007731))) (node (node (lf 10920940896786378440712) (lf 1080971125167358006) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99135164195684672269221896) (lf 7822239236948668891180) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454227529) (lf 116010289233956) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457297) (lf 855785088431390776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3490127) (lf 10134610055) (lf 10134610055)) (node (lf 837769598262853778) (lf 900803493190025240) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192781) (lf 113262180548666) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1044931879700856840) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232299) (lf 819741997224280094) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777753) (lf 8855446061760190873654) (lf 1777753) (lf 1777753)) (node (lf 13724918087124272316500) (lf 8707908115977032499214) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 319523) (lf 138549404860462) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 918826688060964904) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 9298239987019668127816) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 1044931881982558250) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104447385737) (lf 954870336271843392) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769540) (lf 9298276000423524368428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 950373881993625642) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 1062963868517138492) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110511187370119) (lf 3514795) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802102669491) (lf 136349643374616) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 116561655005256) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796814) (lf 7674728314962298044424) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311917) (lf 113260301500446) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711950553) (lf 9150503897146556252218) (lf 16711950553) (lf 16711950553)) (node (lf 2023543) (lf 792724804888477732) (lf 2023543) (lf 2023543))) (node (node (lf 1026915284316102818) (lf 13423370312) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115941660810297348) (lf 8264961092519480180776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 8855446074954330406990) (lf 7852564549) (lf 7852564549)) (node (lf 16980385985) (lf 855781797546934322) (lf 16980385985) (lf 16980385985))) (node (node (lf 102815948431499) (lf 927853686511222860) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162629) (lf 1008906378532012078) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 130856045117550) (lf 1925227) (lf 1925227)) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 34637770743847) (lf 6346391613663047041048) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920481182758518798) (lf 1135017065582231598) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 68727060930637) (lf 1098994321514725456) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1679493) (lf 3441009) (lf 1679493) (lf 1679493)) (node (lf 66524816023607) (lf 9150485864056349065240) (lf 66524816023607) (lf 66524816023607)) (node (lf 118761551708356) (lf 131956428636256) (lf 118761551708356) (lf 118761551708356)) (node (lf 16175194289) (lf 765690006005432334) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877001) (lf 954870333990141982) (lf 14563877001) (lf 14563877001)) (node (lf 4228341815) (lf 8265006123018195828766) (lf 4228341815) (lf 4228341815)) (node (lf 6510321741) (lf 7822347334334842257472) (lf 6510321741) (lf 6510321741)) (node (lf 16712130745) (lf 7674728330355460833316) (lf 16712130745) (lf 16712130745))) (node (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 1135001672419229740) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 116010289053710) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 1044942877501489220) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 1080969475564863656) (lf 7822176175558769311768) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 53331750412365) (lf 105565330604086) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 7674593206973476683784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394254614662) (lf 3187075) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136902151184537) (lf 92369580261406) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023641) (lf 9298023804341949300790) (lf 2023641) (lf 2023641)) (node (lf 16846332147) (lf 936826793187835918) (lf 16846332147) (lf 16846332147))) (node (node (lf 12819095703) (lf 376867) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192414) (lf 9298086841542593069086) (lf 105015844192414) (lf 105015844192414)) (node (lf 843877) (lf 9150503904843137646664) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 7674728331454972461094) (lf 16980599019) (lf 16980599019))) (node (node (lf 92919941079177) (lf 900827140340645946) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 7822320301741961707564) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 950373881590972452) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195157) (lf 1098979471933276216) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3473749) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 1080947480969199640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223433) (lf 136351925076026) (lf 6510223433) (lf 6510223433)) (node (lf 7584210991) (lf 828737102253850632) (lf 7584210991) (lf 7584210991))) (node (node (lf 46730922074117) (lf 878296495538143256) (lf 46730922074117) (lf 46730922074117)) (node (lf 94905178124558541550600218) (lf 918821190502826014) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 7379562422871689527354) (lf 5973385241) (lf 5973385241)) (node (lf 136905641320661) (lf 91263491948564) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 1116985074618056744) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9150512914241415659596) (lf 1925315) (lf 1925315)) (node (lf 16980549869) (lf 828755793951522858) (lf 16980549869) (lf 16980549869))) (node (node (lf 128105521160329) (lf 1008913531800387648) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 13422362670) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 1071972721200316458) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 1071986461069115452) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261243017) (lf 3228003) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107859607) (lf 7822239225953552613400) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898670284) (lf 138551887888456) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 8781587002582412951560) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 774706000279396382) (lf 10671546503) (lf 10671546503)) (node (lf 11658900736126696767532) (lf 136350046027806) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761931) (lf 9298086856935755857978) (lf 761931) (lf 761931)) (node (lf 974951) (lf 828759099465728036) (lf 974951) (lf 974951))) (node (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7527172394363048755240) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 9298276019115222040654) (lf 16443580645) (lf 16443580645)) (node (lf 138555110064352) (lf 1044936280431722552) (lf 138555110064352) (lf 138555110064352))) (node (node (lf 1053936882281627786) (lf 1117004868713644108) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285802504266) (lf 900822184887795758) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449960523) (lf 950367285863284792) (lf 7449960523) (lf 7449960523)) (lf 3457327))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 59926403964965) (lf 1135020368882270286) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 1135009369000722478) (lf 15906480331) (lf 15906480331)) (node (lf 15906726059) (lf 122609505796156) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812294652502148) (lf 3228009) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105015642742935) (lf 7527109335172172431384) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745107) (lf 136353133035596) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 6125057700878335901710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 31337759301653) (lf 10603749406) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738356244527) (lf 8264961087021922041886) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007691) (lf 7600959383852160712768) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 1044931881579905060) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811084653856798556166) (lf 15033172035) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 9298077839840896450600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 9298276029010826690656) (lf 15906676901) (lf 15906676901)) (node (lf 1135043461647171776) (lf 107763951239228) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 1597587) (lf 3506497) (lf 1597587) (lf 1597587)) (node (lf 61027123585063) (lf 7379409281792660979736) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405532717255) (lf 954876376337989678) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792233005) (lf 8707502788712033533960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239499) (lf 3391859) (lf 3154239499) (lf 3154239499)) (node (lf 66524816023593) (lf 9150503878454858579992) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 138555109113976) (lf 729159) (lf 729159)) (node (lf 16175177937) (lf 828759097989333006) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080595979) (lf 1135014319085289502) (lf 2080595979) (lf 2080595979)) (node (lf 4228309039) (lf 8855337962174994251806) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 8265096213702441074752) (lf 1843423) (lf 1843423)) (node (lf 136905641238713) (lf 8781713118765142343716) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57728185999399) (lf 918841538581725238) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 112161729380396) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1071979316391034894) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 1071971072335528016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 123157516910646) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 7674611221371986198536) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435940873) (lf 3473789) (lf 5435940873) (lf 5435940873)) (node (lf 9150449853405433495704) (lf 6862963501421172195358) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827015) (lf 9150503894947532996662) (lf 1827015) (lf 1827015)) (node (lf 2007157) (lf 8707718964792682594318) (lf 2007157) (lf 2007157))) (node (node (lf 1843359) (lf 102265520603182) (lf 1843359) (lf 1843359)) (node (lf 175926223028280) (lf 9150666011339979096094) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 9298086864632337252424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 8781695105466144456742) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335497) (lf 1116994970222805027) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 8265069181109560524844) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205353373736) (lf 116010289283114) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408153) (lf 9003074058645175894072) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 40133852209157) (lf 40133852209157)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178595533) (lf 116561118134336) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927727) (lf 936823494652952584) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (node (lf 104466155454634) (lf 1116979577059917854) (lf 104466155454634) (lf 104466155454634)) (node (lf 5973286937) (lf 9150449853951027707962) (lf 5973286937) (lf 5973286937)) (node (lf 139104664461525) (lf 129754184122388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348923201055662114) (lf 12885426211) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1663171) (lf 112161460944936) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9298167931624653324364) (lf 7315726437) (lf 7315726437)) (node (lf 210014640652350) (lf 8707800044979138199594) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 8560118009301034123400) (lf 918844288233209928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772262603) (lf 16107044910) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 116011631509572) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 8781587032269226901566) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3227961) (lf 1106053) (lf 1106053)) (node (lf 11879686315) (lf 1135023667417153620) (lf 11879686315) (lf 11879686315)) (node (lf 15906480325) (lf 954868679756480558) (lf 15906480325) (lf 15906480325)) (node (lf 16846250155) (lf 1004417078864248894) (lf 16846250155) (lf 16846250155))) (node (node (lf 1663115) (lf 3178861) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925142) (lf 7379562404179991855128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 131955220676686) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 6272640660667535507470) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10330573028832560988180) (lf 819741998096760862) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356211743) (lf 7379535385880762466334) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 9150485886046581620800) (lf 1827019) (lf 1827019)) (node (lf 66528440295481) (lf 828752495416639524) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875314855) (lf 16107044931) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 8265096200508301541416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 116007604027400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3219847) (lf 130853695766588) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 8855148807692109463576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092566125297862) (lf 1135020364117164078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 6789140484234552836104) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301854223) (lf 3277173) (lf 5301854223) (lf 5301854223)) (node (lf 11511308765289750265880) (lf 8265096191712208519192) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 974919) (lf 9150422830154240180278) (lf 974919) (lf 974919)) (node (lf 132506789224625) (lf 1044931880103510030) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 11543085091) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 7822338308443889827870) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401323098192) (lf 9150593972437638709312) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2056315) (lf 96768163807270) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 954870335600754742) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 131952938975276) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 116011630624788) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 1099005864239333480) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 819738698689396760) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 105565599039546) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 855780695350951944) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 149538950201352) (lf 3408255) (lf 149538950201352) (lf 149538950201352)) (node (lf 34638710399019) (lf 9150359766565317345310) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 9150512902146787754038) (lf 1630359) (lf 1630359)) (node (lf 68727597867093) (lf 8707800029585975410702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843393) (lf 123158389325870) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 11274666024) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 9150593976835685220424) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 855780697632653354) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289445) (lf 918839888039215168) (lf 128104984289445) (lf 128104984289445)) (node (lf 119311039013001) (lf 9298113870836938735660) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915977) (lf 116009885728810) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 1044942872669356092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015777091763) (lf 116558433779736) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 138551351017536) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192058063) (lf 7231979435594699227144) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080563219) (lf 918823944382414872) (lf 2080563219) (lf 2080563219)) (node (lf 35738222026797) (lf 105563719991326) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711885013) (lf 8855337977568157040698) (lf 16711885013) (lf 16711885013)) (node (lf 1117027414004498644) (lf 130849266171924) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 95119098552453) (lf 13422362659) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042086981) (lf 131952670539816) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 8855392031758801862734) (lf 7852630117) (lf 7852630117)) (node (lf 16980582593) (lf 8781713122063677227050) (lf 16980582593) (lf 16980582593))) (node (node (lf 90068884532267570048622626) (lf 1117002671837872200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634004080183119200394) (lf 864791188308672558) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150634525732254580904) (lf 127558315540584) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326247) (lf 8707908152260916215888) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 1117024662070427760) (lf 15906250925) (lf 15906250925)) (node (lf 12322920481182758551622) (lf 1135012667535654958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129722712141) (lf 1062965524495695952) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1417355) (lf 3285391) (lf 1417355) (lf 1417355)) (node (lf 1515577) (lf 9150449835259330035736) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 131955623329876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194345) (lf 8707610878401625505806) (lf 16175194345) (lf 16175194345))) (node (node (lf 12416393367) (lf 900827138461597726) (lf 12416393367) (lf 12416393367)) (node (lf 4362592287) (lf 7527136360068471586846) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 8855355995265201438784) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 1062939679261163556) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1035920284480454790) (lf 16643981379) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 954857684640055340) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 950373879711924232) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 1062953977476120638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 132504104607917) (lf 92369177608216) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 1135030259721961518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 6272640657369000624136) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 3424633) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107875993) (lf 9150593950447406153752) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777875) (lf 8265006136212335362102) (lf 1777875) (lf 1777875)) (node (lf 7852679219) (lf 7674674275065304383502) (lf 7852679219) (lf 7852679219))) (node (node (lf 1288063580369010702) (lf 878301994438541356) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 864796144299327646) (lf 9298077834343338311710) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 193520556769360) (lf 7600977402648716738632) (lf 193520556769360) (lf 193520556769360)) (node (lf 1007723) (lf 1071953479478394918) (lf 1007723) (lf 1007723))) (node (node (lf 10920940896786378424328) (lf 1135007172595253302) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 99135754527527676485877768) (lf 9150404810258172526636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 122607359000612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 882806686598266936) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 11208351879) (lf 11208351879)) (node (lf 1089973376620322978) (lf 918817891967942680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510223437) (lf 116560715481146) (lf 6510223437) (lf 6510223437)) (node (lf 7584211051) (lf 1062946278210371592) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 837756396002197534) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 9150593966940080570422) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 8781695092272004923406) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 352291) (lf 138551552344110) (lf 352291) (lf 352291)) (node (lf 1581241) (lf 927833887449923624) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 9298276015816687157320) (lf 1892547) (lf 1892547)) (node (lf 14020088509751603462204) (lf 1062946280492073002) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101716705222793) (lf 1008911876090232867) (lf 101716705222793) (lf 101716705222793)) (node (lf 7969930299079227113608) (lf 12214255662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 1004417077522071594) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 1071971067906097212) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111943) (lf 3539297) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091751) (lf 138548666662936) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906966728) (lf 123158724870216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 131957436268750) (lf 8781532959386884407304) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 12282175639) (lf 1080971123154092056) (lf 12282175639) (lf 12282175639)) (node (lf 1423172670715281452) (lf 116558836432926) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 16711885001) (lf 9298077849736501100602) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 747687702123823140) (lf 991351) (lf 991351))) (node (node (lf 8412490009117514285188) (lf 13691543628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 9297978760649094119464) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 9150593980134220103758) (lf 7852564517) (lf 7852564517)) (node (lf 16712081633) (lf 101166881407032) (lf 16712081633) (lf 16712081633))) (node (node (lf 129205167038635) (lf 954875284275494988) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947140) (lf 1116992771199516718) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 130856850423918) (lf 7449976939) (lf 7449976939)) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 25841409253391) (lf 711652307095502872) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920480632667160590) (lf 927853678659469358) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727060930605) (lf 1099008065611399276) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (node (lf 31339772715033) (lf 9298059816646293913624) (lf 31339772715033) (lf 31339772715033)) (node (lf 134154915848402) (lf 136354475212896) (lf 134154915848402) (lf 134154915848402)) (node (lf 132507191877809) (lf 7010528438015769264142) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 1008913529518686238) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 9150449838557864919070) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 8265069192104676802624) (lf 8389402717) (lf 8389402717)) (node (lf 136905775456441) (lf 8560226089090658467876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31338833174565) (lf 878304194132918326) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893165191) (lf 100067101294636) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 122607358820366) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1062957276011003972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (node (lf 131953275011240) (lf 8264898033328603856920) (lf 131953275011240) (lf 131953275011240)) (node (lf 62127843434573) (lf 109963377180726) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091597) (lf 8781397851398063046664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113259295359110) (lf 3219847) (lf 113259295359110) (lf 113259295359110)) (node (lf 136901614182553) (lf 7084306415907579953182) (lf 136901614182553) (lf 136901614182553)) (node (lf 1777815) (lf 7822320307239519846454) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 1044913185855340558) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819095695) (lf 1335342) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 9150539910550412492830) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 9298077857433082495048) (lf 876645) (lf 876645)) (node (lf 16980598971) (lf 8560226090190170095654) (lf 16980598971) (lf 16980598971))) (node (node (lf 128104447402149) (lf 918841538850160698) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 1004417077119418404) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227925) (lf 7674701319752812838968) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3490133) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 1116976278525034520) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 138550948364346) (lf 7583965257) (lf 7583965257)) (node (lf 62129856700463) (lf 7674674271766769500168) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243006692703223812) (lf 107212584632344) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 105015911276715) (lf 927828389891784734) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 7527136375461634375738) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 96768432095252) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1400995) (lf 12482723875) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 100066832859176) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9298086866831360507980) (lf 1925283) (lf 1925283)) (node (lf 139105000128748) (lf 936842186350624810) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6789194545579406164104) (lf 1080971125838446656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443753096) (lf 13690830894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1098994318964588586) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227941) (lf 7674728344649111994430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 756688309476966532) (lf 3309923) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 135802102669479) (lf 8264961083723387158552) (lf 135802102669479) (lf 135802102669479)) (node (lf 1080987069898670280) (lf 113263388508236) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 9002947931467330224136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282224791) (lf 774706001822973982) (lf 12282224791) (lf 12282224791)) (node (lf 1423205656064114732) (lf 138549069316126) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1007709) (lf 8855392020763685584954) (lf 1007709) (lf 1007709)) (node (lf 974903) (lf 96768029589540) (lf 974903) (lf 974903))) (node (node (lf 30239724216359) (lf 14228414548) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 7822320299542938452008) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 9150593983432754987092) (lf 15638241477) (lf 15638241477)) (node (lf 138555110064320) (lf 1062950678941237304) (lf 138555110064320) (lf 138555110064320))) (node (node (lf 8633913990596238000266) (lf 1117004870861127756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285802504260) (lf 927843783054671918) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449960491) (lf 950373882933149752) (lf 7449960491) (lf 7449960491)) (lf 3162419))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 1008922877850550356) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323589) (lf 900825483422728238) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 129756532932668) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322663) (lf 7822257240352062128152) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171752) (lf 738668408241160206) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759285257) (lf 13087522846) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738356244511) (lf 9150404802561591132190) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 7822320312737077985344) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 1062946280089419812) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 8265069178910537269288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 950352988990685192) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 114361021104188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 7526983234382605828120) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1008919572671741998) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630956) (lf 8781289765007005958152) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080497671) (lf 3506547) (lf 2080497671) (lf 2080497671)) (node (lf 66524816023577) (lf 9298077831044803428376) (lf 66524816023577) (lf 66524816023577)) (node (lf 974937) (lf 7084387493895012302902) (lf 974937) (lf 974937)) (node (lf 16175177905) (lf 96766553194510) (lf 16175177905) (lf 16175177905))) (node (node (lf 3959676955) (lf 11275624488) (lf 3959676955) (lf 3959676955)) (node (lf 4228309023) (lf 9150485867354883948574) (lf 4228309023) (lf 4228309023)) (node (lf 1827023) (lf 8855392024062220468288) (lf 1827023) (lf 1827023)) (node (lf 16712016057) (lf 792727004045983782) (lf 16712016057) (lf 16712016057))) (node (node (lf 57727112241161) (lf 927841584031383587) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 113261241024556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 116009885581332) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 1098992670099800144) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 2617319431) (lf 2617319431)) (node (lf 11289668611578869858322) (lf 9150359763266782461976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192783) (lf 131953610063926) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 8781415865796572561416) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 18253725704) (lf 3506557) (lf 18253725704) (lf 18253725704)) (node (lf 1116998273120665752) (lf 7822194193255813709854) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2023647) (lf 9298077847537477845046) (lf 2023647) (lf 2023647)) (node (lf 68727597867123) (lf 8781505941087655018510) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12953313433) (lf 107214866432046) (lf 12953313433) (lf 12953313433)) (node (lf 175926223011896) (lf 9298239963929923944478) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 8265096218100487585864) (lf 1892581) (lf 1892581)) (node (lf 68727732084797) (lf 8781713119864653971494) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128104447402121) (lf 1116994970222878778) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455598217) (lf 9150512896649229615148) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803303) (lf 122607359049770) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 936853181466918972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 2751668233) (lf 2751668233)) (node (lf 65424767508519) (lf 109961363914776) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573321) (lf 123158187999296) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449731119) (lf 1044909887320457224) (lf 7449731119) (lf 7449731119))) (node (node (lf 2080579607) (lf 878304192119652376) (lf 2080579607) (lf 2080579607)) (node (lf 137451705688242) (lf 1134993975837835294) (lf 137451705688242) (lf 137451705688242)) (node (lf 8120901657) (lf 9298023806540972556346) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618513108) (lf 101159096746004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88255274378863047984037892) (lf 12886237248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 113260972589096) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 9298239989218691383372) (lf 7852597349) (lf 7852597349)) (node (lf 1720442135784570942) (lf 8781587021274110623786) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 8560118009301034107016) (lf 927851487487967304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15772278987) (lf 16643981358) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579048063176) (lf 116012436815952) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 1080987068958376032) (lf 11611234469) (lf 11611234469)) (node (lf 1062963875027697860) (lf 1008911876090232878) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15772246187) (lf 1062972120357503038) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3195245) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 7527136356769936703512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 136353267253326) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 792724803412082702) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10330573028832560988168) (lf 878301993499017246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 9150422816960100646942) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 9298059838636526469184) (lf 2056415) (lf 2056415)) (node (lf 66528306077753) (lf 9002839860469435924516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 16107724912) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 950363984107126792) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 134152230699068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 9150296712871999160344) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191291231262545068174) (lf 1008922871206674478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 738665109706276872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 106115288719529) (lf 9150539907251877609496) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 7527136373262611120182) (lf 581655) (lf 581655)) (node (lf 16174948529) (lf 1062946278613024782) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696870935) (lf 11544059948) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911309471) (lf 8265060166213724373022) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401323098192) (lf 9150666030031676768320) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1024123) (lf 936845490657034278) (lf 1024123) (lf 1024123))) (node (node (lf 57728185999369) (lf 1008913531129298998) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 136350985551916) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642343) (lf 129756532932628) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 1071986465498316908) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 837753097467314200) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843418185) (lf 109963645616186) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 882802293115224072) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18254266376) (lf 3441023) (lf 18254266376) (lf 18254266376)) (node (lf 34638710399003) (lf 9297933719155262193694) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023575) (lf 9298086854736732602422) (lf 2023575) (lf 2023575)) (node (lf 66528306045013) (lf 8781587005880947834894) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 123158188507288) (lf 131954482479150) (lf 123158188507288) (lf 123158188507288)) (node (lf 1581247) (lf 837761893560336424) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 9298167929425630068808) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 882802295396925482) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101716168319113) (lf 918841539252813888) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 9150593961442522431532) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 950363986388828202) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408159) (lf 1062957271447273532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957927) (lf 123155503644696) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 112163608428616) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 7674701293364533772296) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3691241495) (lf 918841536568459288) (lf 3691241495) (lf 3691241495)) (node (lf 68723839311931) (lf 109961766567966) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368537) (lf 9150485882748046737466) (lf 14564368537) (lf 14564368537)) (node (lf 1135041812513980628) (lf 1062963868517138452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125905692598437) (lf 13423108168) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 136350717116456) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 9150539936938691559502) (lf 7315693637) (lf 7315693637)) (node (lf 16980517089) (lf 828760199782662194) (lf 16980517089) (lf 16980517089))) (node (node (lf 90068884478223274941366282) (lf 1135017068199903304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 927841584031383598) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 129756533489772) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424553) (lf 8781695128555888640080) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1138823) (lf 1138823)) (node (lf 15906218149) (lf 1135039060579942512) (lf 15906218149) (lf 15906218149)) (node (lf 12322785372643846045710) (lf 918844280247222318) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727060930661) (lf 1071972723750453328) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1679499) (lf 3342703) (lf 1679499) (lf 1679499)) (node (lf 35737953558569) (lf 9298023787849274884120) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 136353669906516) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 8781397854696597929998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 918823944785068062) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576148527) (lf 7600923336363444011038) (lf 34638576148527) (lf 34638576148527)) (node (lf 137453853360330) (lf 9150503900445091135552) (lf 137453853360330) (lf 137453853360330)) (node (lf 16712130805) (lf 1071946878650122276) (lf 16712130805) (lf 16712130805))) (node (node (lf 8486322021408760414342) (lf 16644595832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 1008900880973807660) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 1062965519663857672) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 1071961176730878014) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 132504104607913) (lf 7379454317788934766616) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 1135043453861691438) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 792724803009429512) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 136901614297257) (lf 9298167903037351002136) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827033) (lf 8855301946572114755638) (lf 1827033) (lf 1827033)) (node (lf 111830139851395719213236274) (lf 8781478919489890746382) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1288063580368977934) (lf 1008913530458210348) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 105565935583390) (lf 7822347315643144585246) (lf 105565935583390) (lf 105565935583390)) (node (lf 1843417) (lf 8265060189303468556360) (lf 1843417) (lf 1843417)) (node (lf 1007675) (lf 828753594928267302) (lf 1007675) (lf 1007675))) (node (node (lf 97318121824421) (lf 1135014320695902262) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 9150422824656682041388) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 116009483075620) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 1062950674377441336) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177395601554) (lf 927825091356901400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965261) (lf 123157785346106) (lf 7583965261) (lf 7583965261)) (node (lf 7584211047) (lf 1071953477465128968) (lf 7584211047) (lf 7584211047))) (node (node (lf 115460667523219) (lf 13086605347) (lf 115460667523219) (lf 115460667523219)) (node (lf 94902964506261946789871642) (lf 864777994169073694) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 9298167919530025418806) (lf 5973385289) (lf 5973385289)) (node (lf 13724936103172250566740) (lf 8781713106670514438158) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 417827) (lf 12214255651) (lf 417827) (lf 417827)) (node (lf 1581233) (lf 1008898681950552104) (lf 1581233) (lf 1581233)) (node (lf 1892515) (lf 8265069198701746569292) (lf 1892515) (lf 1892515)) (node (lf 16980599029) (lf 1071953479746830378) (lf 16980599029) (lf 16980599029))) (node (node (lf 128105521225897) (lf 1008911880586788928) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560226109437932765320) (lf 12482723886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 1044951123436044330) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522847) (lf 1062977062656868412) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187370117) (lf 3162467) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015777091735) (lf 7084369463003828371480) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008921229322191048) (lf 131954818023496) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 131957436235982) (lf 8560226073697495678984) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10671546515) (lf 1116999920173121560) (lf 10671546515) (lf 10671546515)) (node (lf 11658900736126696767532) (lf 123155906297886) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564270233) (lf 7822347331036307374138) (lf 14564270233) (lf 14564270233)) (node (lf 8121147447) (lf 792727003911766052) (lf 8121147447) (lf 8121147447))) (node (node (lf 1026913085091496068) (lf 13691805772) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 8265006128515753967656) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 9298167932724164952142) (lf 6778560549) (lf 6778560549)) (node (lf 16712081601) (lf 855785096081817656) (lf 16712081601) (lf 16712081601))) (node (node (lf 837764100167843978) (lf 1008918479804039244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249052440094493458500) (lf 1135007169977434158) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315742763) (lf 134154580000884) (lf 7315742763) (lf 7315742763)) (lf 3326251)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 61026049810471) (lf 86871619387416) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 1008918473160097838) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 6272532570977943535624) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112161729888388) (lf 3482023) (lf 112161729888388) (lf 112161729888388)) (node (lf 66524279136297) (lf 7600977376260437671960) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098997070630109380) (lf 138553498501216) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16175177961) (lf 7674611224670521081870) (lf 16175177961) (lf 16175177961))) (node (node (lf 119309428007049) (lf 1080971123556745246) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228341807) (lf 9298023791147809767454) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 8855365002464456196160) (lf 6241820749) (lf 6241820749)) (node (lf 16712114409) (lf 8707800041680603316260) (lf 16712114409) (lf 16712114409))) (node (node (lf 22542605918217) (lf 864791194952532022) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 102266124582956) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 950360685974847502) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 1071964475265761348) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (node (lf 131954281685164) (lf 9150341748868272947224) (lf 131954281685164) (lf 131954281685164)) (node (lf 5436465229) (lf 112162400469046) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091565) (lf 792727002032717832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113260302033034) (lf 3375485) (lf 113260302033034) (lf 113260302033034)) (node (lf 864792845495894168) (lf 7379454321087469649950) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728711) (lf 9150485880549023481910) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 1062927584633257998) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552427150) (lf 548910) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356260921) (lf 9298113863140357341214) (lf 35738356260921) (lf 35738356260921)) (node (lf 876647) (lf 8265069196502723313736) (lf 876647) (lf 876647)) (node (lf 16846315707) (lf 8707800042780114944038) (lf 16846315707) (lf 16846315707))) (node (node (lf 101716705222823) (lf 954870335869190202) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614601) (lf 9150485875051465343020) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 1062965521542905892) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277077) (lf 8560226100085774745656) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 34638441930803) (lf 1134990677302951960) (lf 34638441930803) (lf 34638441930803)) (node (lf 7584096337) (lf 109964048269376) (lf 7584096337) (lf 7584096337)) (node (lf 7449960527) (lf 8560117987306438590472) (lf 7449960527) (lf 7449960527))) (node (node (lf 1243039678253408274) (lf 10200834072) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 138001528610995) (lf 954849988058660894) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120967257) (lf 7600923351756606799930) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028069) (lf 93462515236884) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1466531) (lf 12483584058) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 9150539935839179931724) (lf 1990851) (lf 1990851)) (node (lf 210014909153390) (lf 1062942977796046890) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 8560118009301034123428) (lf 1116999922857476160) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 13825065006) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 14161412156) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260709) (lf 8560172060188781084734) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900803497552822404) (lf 3342691) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015642841239) (lf 9150404799263056248856) (lf 105015642841239) (lf 105015642841239)) (node (lf 1080987069898653896) (lf 116561923440716) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 8781695088973470040072) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 107212987285534) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465900) (lf 6863008537417445982238) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 761883) (lf 9150593969139103825978) (lf 761883) (lf 761883)) (node (lf 16712130803) (lf 855780697230000164) (lf 16712130803) (lf 16712130803))) (node (node (lf 56628540203047) (lf 14228676692) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 9150485872852442087464) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 9150666041026793046100) (lf 15638241445) (lf 15638241445)) (node (lf 138555109933248) (lf 1071957878195994680) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 1053944578863022218) (lf 1135019269370642508) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027432139) (lf 1008908577555300398) (lf 14027432139) (lf 14027432139)) (node (lf 16040960235) (lf 1062965522885083192) (lf 16040960235) (lf 16040960235)) (lf 3195187))))))
set_option maxRecDepth 524288 in
private def p32421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc3ea50c590e221cc45c50c38f9a4306465881ca17f1cbc3a850bd87220eca0b3c03502cd42ee275849aa1730ddc24d50b7854e139c08750b5811619422d4c5a90b4e1342859c60b0ce142c645c87c990e61f22857c5790bd139f6302808b042207f2112c2630b2e08923eece7d0fb942b627a84d0a1571aac11d50a98c02422a84bc59b0d7e0a0438c87088fe717f4110808703dd1f962cf81c310fd14f6024821d02a214f40c2853b0a7e059484b909e8a7b05443f287e7117622f43ec87f302ca14f484f50a78122109c852c0b92147014c2684817912a205a405c7db117a202a850c13d066d427e043821d03dd0d3634d834d04814276385877ca1371c0c84cc4f50bca1caa112c151033a08940c150978fe21f6284ac15f0d7a095a419c8671065424e0eb8240a1231f043ec416b82a205aa847c15f0a96095a846c7dd115e205417e508b880a145a844c39707b5100e2018516a10f0c8457650858b361582841c349048141ee33e907a9c7719f471d50818732009a83fc35b091e0dca83ec15f0032095a83dc5f50c4d41e633d8646a0ef19ec2f4507589d61342070c0e11ca122164578884a0e31fd43c8905ea087156433847878f0e002a3c5c78b00151ef63de8e7d915e20521c6c361081a0e321bac35b0ae6123c1ba4e5d8802145a3fec8bb0ff91f2e08787a38f461f2a71dc5f50b2238ea0bbc15902ed38ee313888d8a8a223445d887682ef15fc0bb4e298b0a36560ac81769b27015c26848ad86c20e32455c05b09a122462cc85e88dab0d6c1ba86d5110f20c444a88ac90ff01540ca47e98b1205ce0ac817284a70564129479d8f3a22423e0c8bb0fc91e7e0ac80410b1605da3c8c7910fd11e562a2879d10fd1e3632387898c02180c28b418f8ac2009c0c78561004e1c1c359c0ff052105e60ac85890d7a05e400882568be31f9c45e87f281c303840db81718426056401e817087bb18140fd43ab81a6091a133c589047909960ac817881c3038473e8589042608f60ac803d02f1038671d821302b2038411e8e77039a41c211ec21320d239741318e6f1cca08f43a48e79069a0f7211ec21320d239740d285950e1e159c714823d0b820e8c2f886d711521e2410990691cba1c3c2b38e29034a165411e85c1074617c436b88ad0f2a20c42de826704ca098c3628d931b2a1e343dd8e7306b600cc1d583a506ea12cc430879f119e12843598ba90c3e39e23ddc3610082162c1c446b390ee19ec2ca856702a6161432585f30a8a1acc3b0478d9c520fbc3c68e7306b600cc1ba478d842641a472e82631cde36541b080410b160e2c24e84ed09d219ec1a687828be312342478e73093f0d84020858b071508f610990691cba1c3c2b38e2902b2220c3c688ab047a1b5a1eec6a7047d0386714821302b2038411ec48f0479038671d821302b2038411ece730082410a070c23d039a39dc2ca821320d2397438785670336054c7148033093e19ec2de888111061e243c687e50f760f7400280e0893f38a4019836706b608f40e68e770b2a084c8348e5d0e1e159c0cd81530f821e243f281830be2202c407878d0f2a20b4455888706e61b5c24f85bc8be33974155833d047d127e10990691cba1c3c3628d950e8a17c473c861d175e2ea4276849e8be3161432485ff0c0a17c23e0c35b0ace20ac44088a906ea16f436b83ef0c361d143e0423d842641a472e90651ce615cc83a8e770e1e08f23e0c64d1cf108f672e81a50b2a08f433d85bd110e1e5440782ab067a08e23ccc7990f8141d6109907382b241c62bf81728fe322ec3f847ff8fce22f43ff506f8e060a3c25e872aa0db13ac24e482f915e20ba835c6bd04b141a601e81c920cf05640b8506582b201042c58174a0c722bc3ee50618c1e024c0fe487b8f2221ec2a246518c1607ea129c25304aa00442a581788c9b19342a48650a0bf0554024821d030941763d680c191961f3205fc0bf002e030282dc6bd0dd94166539806918f1415e02385950309415604985169ceb1bd438a8e45868a22d445b8820907f227c41f4e43803a00342c3838a8be317c410f8e7b074e39d22f8ce45074e390a2f7c5f10a8e17ba829c6af04814146292848509d21342827c52508c60f8c21750298a4e40a2826c60d03f5412e7bd86831ef9412617590478e821cfc2b043dd8b2a061a1ebc3dd09720f5a822c1592087162c0bc503b815640ea820c6090c0e145a81fc3e70a2e181c21a503d89ee048281dca1d015e28a281cc86b0b8b230c42c45c38b8a14ec2e15037918621aa669ccd30c36335a81ac3e107ed40ce1f4843490a705640ad81e28f431e84429503189e2119c1ca902720560f6c1f385990bc619c2817c4b10ec140b6293839507c61184217502b8a4a119c814c3950865409e1ca852508ce10ba812c73d0eb9408e1f1840ea04338dc72481a51ca519de30581fe8ceb19dc2a88674a03f049c39b8135203b1d8480dc7d510e6234a80cc4d10e0e158280bc1fb0c1a183c28b50158b2217f4334501381ee04fa808c6350c861582807c07b07b140364cb89930ac1402e27382a10e2540261868ffea00f1a0433f8fd6a00b135428c8530a007146c22a8532a00329cc635829918913ffe07781329ffb146c22a83f69ff7117c7fcc4e10a693fde28d84550a5b13842964ff5811a145a7f9c15102cd) (ReplayFast.packedGroup 6 0x134245ac381220d22be07c8026914f1d148cd48a58db6432236ac5730da9227e0ae9016912f049c8bf48958dfa457a447c51921a5222e293903e90fb0c8480f41678aee059a43cc56520f50eae0a9909e82af055c1d54873834e415a0c0c153030109260ab82488497055c125424782ae091a0c2c153030906260a981888307054c0c141ef82aa07ba0f8c15503e107b60aa81ec86e30d6c1b8437386b60dca0b2c15102c91256240849489231204248416982a205a20b1c15102c51ed643987b48f1f22bc3c7480d915e203241cc8bd10711e2e45e878a905b22f441647db917a1f6a43bc8bd111d211e44f88468f67227c3d944b3916e12ca3f7c8b70fdd218e45b88b49087230c4314837918620da40dc8c31085142e465850a9023232c40847f991961fe23cdc81b0f35219e40d889690cb206c4454835903620d21c9c86707251ea643387a8901f225440747bf912a1efa2a2c8bb0a891e1e45d87868f5722ec3d546b7914e1ada431c8a50d6d151643b854490c321f42a2483990f21512285c8630a1520de432850a896721842594393906e0e4a3cdc8390725002e3cd800a8f271e4c005478f8f1e002a8d9c6f522b31cdc0939158a36316540c3c153030d42e627590b8a0171bdc80550bb890a42ea1bac03306e91fce0aa87f2a1370adc84d487f82b621fa85ac15d2169416e2c4905aa0d7057c835504d82ba4132819c527206519de0ae8676870b0d841c2438b86c20e2a361c4890d85035e24580d682eb05640ba419782b6065a0ccc15b033107de0ae81f6832b056c0ca419382b6064a0c8c15b0321128624284a08937121424d43ed86ca0fb21c3c361070d0e261b08388885f149c21743a186c60e820ffc15d03fd07e60ae81f883fb05740fe41fb82ba07ea218c527086110b6293842c8867149c21944358a4e10d2718c0e11c6109660af825884b7057c12d425782be095a12ac15f04a946be19791569cfb057473e47e582b61f92830c15d20c1404e2949012a35b13d42ef872a827f14a409f51ab872e13428d4c131234f141c20b51a581d614b6270810f223614b23e5c4e1200a1f2c43a51a3a27a1c4a8d0c03700f9467e075826a893312143728498a33b149c1ca84d0a3371cbc3c087510bbe1b143955199878213428cbc32f01fa0a32463c48f1bed20a641488c6a32b03d4090429f853e1bdc389428b85161d42858c10f21621c528c9c463081d46460738132a2ef11048bb518f8f8e043a8c6d0c10689462e40e8342a3131cec39c8560907b22dc41e518789ca043a8c2c7151162232646588c90ec1460e39b831b0dfa1d8287ad0f5230312a4253914ea2ff137c39b832121e945f637b871489271204249517b8a2213428bcc2a5068945de1c883b4a2eb212c3d6449d89da12728b1c3150dea0a9407387cda2c61f323cbc00b10ce1e5a328c15d0ca145ce033810e90bb0c9c7ff482990e621723dbc8290f6d45c61518a409097232c42543dd8dea45c2088c15d07b9042608884a90211457e192915ea2e3196c346876522df43ac44c516d86262e428b5c805103944363e38820893b121424e50b9890a4432793c4852171227644f889c9d1f3c9c74782211e6945a62db871489330dec24c516786260d1224ec6e10939408679881af2041459632c868ca2c7232c8b0c81d0689457e0be826aa2bb11a481448c191a21fee44f87fa85170a2c460510b8156442c1a1515ba1ae207a8acc321229d1f5619480ab0f9a04dc46587d510d221cc29888d309fa1d828abc52901fa04fa8aac3e30a2d454e05080c8a26b147439791348f9b1f34464813322a314243b0428b918622ca144c289099e0a2a895d12b0e21453e80e8132a29b12043668494a29704cc8a4d0c30689451e21180bea28b43041a1514389be432e28e90caa0db1214836514189020da4248513f806e027a402c8cb100944f687588b090bf232c42f84b2a27743c41a250cf8a124392413c829104d21c643882ef219d44e64688851913e214289bc069021d44961939124a26b1d84899d0ed0a6144c619490f8a25f122428b512d9fea009a895c4ad076944a639790e4a24f01a408551258e5e445e88b8ffea247137422d852ea203207441288cb10e61f3443891010265448687180e7223f21d409987d790521f5a403c8b7100d4476086911b90da1f1e45b87c6a2331c0437f8560a22f406c87250cfa19e0d0288ac81d104a232c43987cd10e204cc889c4ff0a61430686088c8a1ef43dc3e651118faa433c1a1510f890a1272886c3770931442e41290c7026944262bc8648a20f121424c510590e621c286ac0e721a902161cc84d08107020c0068084a2070a641a25101895214c287fc8830b8143f603483b2a1f71cc41778750a1f3196c3b150f7919621a287ac53110d243ce46587cd11924332404c829101143c643890cf90e6209242cd0cf10b143be397900521ca43b643490eb91962322874c6fd061e1d82873c8692009439637e83270ec1438e2708530a1c31d8446488cb103a0d0286fc31521bb147485f90d11182129c46190db90d614c286cc39507b5435e46188c0a1ab0c1c0938132a1a7120426a849520724012868c72f217e1d8446090cf918623323e2c85911861f12866d02f0265432e3a88531206f40dc46050c9890a1b8c82085608db31b6436f8560a18f)) (q (ReplayFast.packedGroup 6 0x49f63668712a4e313d42ef83d2a3bf0ca432d8bcd232145ce12786eea1cb003c03f4bd380ce03325e8c65b0ec92f3e32d868c9797023c0134b9b80ea009a5ccc79500c2002a30bcba1029a185a5cac72f0dea4072421c72f21c9185e30b8ba1172a210a5cbc737063e1d825cac77117592b3e1549172959b022c0fd4ac9a00a2b1e8678868958b11942184a45809e468247ec257003e004404f48fb807622b2421ca450c2e49c45208ba10286210c5e88ac9179e039c37a872f172d210e5d08143172a2b1c56788fb11fa2b3424085190d9a473437a872f200a450c89a886910d621b487585c521ae218c3af84950e9a1c4c388856f0bea0aa4082859124fe217c56283a5059616fc42191de972b039c5cc8b9517952e660738b9917a61bd43ea8b9a9733146424080e7200a21a4435886d0182435c4318b990d9a47348d9927ca4ff0b2493ec6f5217e217c389871105ea0aa42b4859324f92e660739265173149f61d288858b7e221440a519ba3364314802527b80d6033293cc0ad083549c65d086170eee2eb2936c0ab172149a643a87b7019949961948a46a3eb146429746179742053430b4bcda0361d9230bcbab1482185c5e68ba91ff621b43e3883d10c62e8c8fa8bae979b2e843b68bcd17552e5e80e8b96a4c702ac0664bcd94822e840a19265179a2b1c7fd886921d6498a932c1431586401443490eb1762407c5c85261899e04fa8fac45f23e9497e18f90f8976b0c8c523c0ab026d185e5d092610c2e29145d58a4109ea2ed45234b958dea2e525dac14324da2b0a524c2a90b6e019c0d94a47896e12d47fd886901822ed4938873d0656290e28b82e9112f183c04981fa8c2f2eac5d08143148a498427a83a324be290c5248a1b148e146480286cd0e5e225c30b525f948a498427a8baf17523fec436886310d6435c43490eb1742050c28c925f24c9185e30b886aa4cb2b3c3669264976b49a45da5277863a04d292fc45f200a21ac43480c117621b3492f5261a4c22eaa937c8cf10b949869308a4524de290293ac12706421cdc87a52738dea1c4a938cacd21522eda5cac7d5172949be5d0876d175e49b45d08143158549b607386f50faa2e42935c5d10bba1582934d0eb018221745665261a4c22ea2931d01f172949865d88ba1148a0d545208bab1742401422f886910d621bc060889d02862b0c8778b9d24be1b345d7835724c5497e07385210746498409880a1015a497c5d3902d1749499e430883306e1497e40d90d724bd499639786f50e9a1c4433e875ea4c71c0c362909b0e562d2c91580670e92392c1e78f86a4c314240938616a4bf186c927874c959b050c56652258a0e0fea417c0ad0261185e86b85c50a42124424a87510e9a00cc17a861b0c2e20544178370a153049c91243e587ca42a42074bc982ea00340ca4a45948a290c2708bc8948b136c26a8a44917b019c45e525d86e205ac41ac8350fc5496e2c18388a4b30e8426851bb81de46ea91ad2350261495e8828530a4ab1aec374525389960f6a928c3950859493e28283faa49b4414299524b80e203cc91d5249807e0e1a923c587071549160568134a1b7436c24a52138722484a811c46520452236446862aa487093c36152418dfa470a91fc5db0ac148f61f18434a47713e415e8120a473162c456523790a221ba91ac4af082d48ce21d907a9fff0c640938ffea4631bfc12a522f8cb2106c20c84af0a0e04c2916c39508f548ae2d6868ea45343ac425872f0cb21d7c256841aa44f013c0ef51f580d247d2912c3212321488e01f838890531244414874ca403480446852218f8e213a90fc089013d47ae23491eaa43b0e44056884f107a0ed28fdc4e50d8a12841b383b723f60eca2d5c18d0e0e16aa90dc4eb0dc60dec88352198bca176c1c451bb824e46ea90bc04b00fd48560739213815a46a2908c8510fa502160298084a41f462428b520d8816027a905c72f0ebd4826282875ea40f3fd404f50cf818243ac42ed0cf10b948162b0920387ce19ac216487790ee220a900c851083147fe39791fd8dea1d7a80ec0ab0652407409b50e5a1ca44f48054651811e1942427c7d1109e46a28eac32723aa43928fdc4af0e1e043a8fcc4af076547de01b809f002e01fa8fac4e10b6a0edc1da84af095a042c2478710a3e71cdc8f8c6f50ec147be362910ea3db410421483eca2fb0a848be51eb872a10ba8f4c65d015e3b3a8f3c3692399479607582a1021d478e37a9134a3c316f48efc8391105477601d8386a25716d489551db8b0219228ecc3e50a2d22be07f88aea3af1d948eac8d323a7431c09b51d1818221a429851cf8e5e1d328e6c5190d9a401481cd0390921436e2e290daa39712b41d951c9883644e43b147a18f4222828e3c0f7004d471637a91c38e5e1d828e0c61b0d15415e27a85e520ae0f628dfc5ad0e5546f62c383888de30f8c21646eb8de2152c37551bb8e6e0c648a751b98a5e40e424a51b781ee035a8dad06302c51e5e3cb8860a34b15f41c446b383161aca8bfd17f0e21466e366900aa2bf457c0875045808241128afc7c722bd45fe25683b0a2bf21b429a50d3818243264348534a13f1cf4173507b87c2105282bc4cb0e5540fe32d83250ec9407e3979130a02f15f41c248cb8e061caa461c39507a522f614e91a4917700ec24d48b780a2) (ReplayFast.packedGroup 6 0x1d8a9f4c72f062a43d296fc43308620e7496f5075890a41d29f3c51723db02448f643a180a20ef41d053e58a5249129f1c06901994f5e1b0855f0a9a4f5a99ac3e1266948de39b9236a7c3138426d8a0692ff25fc366899aa7bf13b488353dd919a435c3a6519386c20d948c953db89d2441a9ecc3610abe153427793d78dd2441a9eac7430a2d4f4e29393c0a01b15342af855b0aaa40329e8c67108694f3e32c80ad1da9253e32c8667129d4f3628c9282a7970d841b184f707b14f2619090cca78f12c409953c580ce14b29e1d3230431403e27b836106c6178c80753c186ca121c922c73d0a2d27ce190924493cf119493f49e5886e49c493f89e5087611344f349e593e611044f2527f86c20d9493f53bf89de126a9dec365090e145a9ddc84710dd38de71b8e531e0a067c798527186c20d8c93853b9839a41ca9dbc4ed09354a0627c848706c61c0c07a84d0a47f4a04099410d854e04328e0c45723810b6623488c285af0b6428482d68eab173c91f474f8e9e13f43aa4bc58c3a1a2a5dcc5270a4a2ee45e2844517792ee6224845b17714ed627e85092241371e3eb88d50ec536d66f08db50406371a9d9c00d002e027a6f8cde11b6a08246f8438d807e160c1c653b19b7a4ebe6ea82031c09369632c80ad1b494c5629385252629255602f80ce92a7254c4aa85609793167c0db857f17914eb60578b3aa757057c0ae82eaa527022c94953a985e6437a9d3c6110ac121ce0a98872a74b013c03e53a3868a43043b253a18a3649d29c8d39102d107de04581f6a73f0174013539d8b3e064a9cdc6b504954e6619c82e6a72f194c3585395824e46429c9c5e10f0105d62bf81d3007205d29c8c7a90fc14e3e353823aa71b07643568242a717167c857538987c21cbc91b50af8d3e42ba9c3c3cf01014e166da8d8b035a37b29c1c52913720c8448953818642329a9bfc5f703dd4df62948c2906520c7c58550b181ce42c29bac659185930a6189937495c7149c2948ae3015a30a29bdc0ad18154de62fa8628a6ef0c541938beca6eb14a4184831515a940562099014a6e7013c0ca5371809e06429b7c04f26db167c0ca4b558cb619645aa4b5996b2199c5c451bb8dfa46ea9b5d091269d4da628e9274a6cf0c54187830915fd4d9626e8ac6a6c7065400e8560a6c3146493a535f8a522fe41908ad6a6bb0cdc146535b808e4d2a9acc1c1009e16940ca5357808e061a9aac3af0b7d4d4e2938529017d4d468488164a69f0124113934aa69b165c0c3534b8b2e0612998c67b26614d2682f85f10fe547d626a91f4a68f112429a53458b7e21943f653438cf619d2785c1ab1e154d060d68e48a67f00b47f9533d878e1eea99dc53b0a7e18a299cc0ad0892434c09a53378cce1d8a99ac3910882105a6a0cd411a7211046ac533381aa09fc12b445988a6116269ac43d088634da22cc44708b234d26a0c43b089a3502998c5ff0c8d4cbe27686e1220d4cb6336839b08594cae1f184650c720e042075329879615f401d838aa64f137429a4e3b8aca38ea92fc73724bd447e25284af223e14ba91bc4470cb24c943af84a7095a14bc91b8414a64b23444698851220a1054252852ea647022c0ff53218bb61caa98fc03b0afa0f2c1c4530f913a21ba71bd30f035a068471b530fa61e38aa98ecf891e0a080c7a9531b8342059298cc0bf00b94c5e0d08efc8d231a4485746178292185a98ac40b08f53bfe7a68eff04063e0a500ca0f13d6110c50051b989aa46e2989c7b710e94a0626a9280a623041c06750c5a18a1c52987c1a71de54c360e59066a61716140b94aa388aa117c551530989be14c2983c419260b13ec29753038bc64a32980c51b0a5d4bfe28d84530a5d4bf605b80b5004d4796270845b00d214d488d91e4a5f721b47fb439386ba164c1c988890b7d4be6020849aa5ef15542ad8672a5eb02b420b52f381de1bdc26f832725222b1e5638530a5e3116c29a52ef8a3a146c64351ef90c647ba976c32917a94bae0af815d05ca257a280c7d310a21f4405683910966140420b410d89ce04328f7d1ef20154ba62828414a5cf1cbc80e52e58dd2161c24d513d8e5e1c4c89e875ea5c7462492a52e18b52066296fc3e9004d3c9e2758f26a5bb180c1f652db89d60f6a96cc0d7004d4b5e01f849aa53f00f494f52d5811202f2969c14315f94b462df88650fc54b3e39b9282a59b145420744bd897a13341ec52cb8ab21bb2964c6fd2269436e28c90daa58f20d41b852c58f522222961c42308f54b061f08418a38f19643b240fb81f6471a95fc4d909c62a6295ec05f07a94aee1f68516a57302c45f352b78c4a1d4a95ac203040a3e2a959c58904c94ac695892b306520c7c57f52b395a60c845f552b1864a0c6c1938ad4a55f16d41ee4aad89be2ab2956c4fd0a614aae3b290ed0a5d4aa607780eb145d2ab626c84e715594a9e2ce859b09a14a9655784e11af94a8e0b282ff8fba0bfa950c63d0c7e027a941d2830a5d4a7e2c2821704c9447688e8ff6a53b03ac086529b99a20c9c59f529986d2124a94bc72f23461d8294ac713218b4314297504d85ce4134172529384220442948c4ff09fa453a947c1f50ac1202640488d4a51b0e5423483daa517117c299528986fa42ea943c8fb07a54a1631e9022a50723244345281a1ee47d293fc63d081d))) (q (q (ReplayFast.packedGroup 6 0x520aa47c5490ab21b9aa46c7450ef55146a288a6ea8ab077ca2a81e6a9170834a3554898b0e521e01f88aca90b0a0413f84d0a9074f748e25481842a1932a3fc4b70a2d51f62c08583094151ee2a585590c8d51e61f0843b0cce4c943b2547787320f6aa3ac4eb260551ce3828560a8e310ec980546f8b0a0992a35c08b013d519e0f982e8a87f039c43490eb0dea50fc8d9832917ad515e2c48d94a8a30aa45b5526fa0da514285dd01d14b11f463e8926e859f0b3c57b82cf217629baa29c6f510fa02ac52c50bb859e447485d8771193d511607391b318ad50d637a9434a877149c1ca9074a5cb4b9488750bb8e5e1bd4073901d17c532a680e8bf2859f44741678ca9143e42ec8f28aeea17722147fb919b10da518457a4ca9859e137c28d8ac68c43206c1fb42cf8c42287c310911d059e2bbc26f851b089a14bc43a87b71951188688e82cf0c4242ea8f3d1e703cd42ee26f851b14ce1134297886901821bd4a1d8a4a8c43447416784551fee21d43db8621195301a406746219fee21a406084df0a361bd4a1d8bda86df01a465442cf86de287c1b78ae90e160b3c83690bb06f6188426f851b15d6115437a87372506450e18f8ad0859f0e8c16788858ee22bf2167c8850e622bd4366914305e20b3a442caf50d9a3fdc8be836d110929ee457919c86df1c2c53d836f20da42ec1bd8621288a1bd426f851b0a6249d443484550182519aa22cff710d20304a3586c507465112310c32b0ee2514a1b7c62106de137c28d877108aa1bd42978869018250ec52f436f86de29b2310c62128ad51ae854877118b9515e3b88ff710d243ac37a943f06522fa2310cff710d203041d18621288a1b3462a9395063a2f82a22cff710d6435c43480c10a3642a4a2b46219fee21a406084df0a3651141648ff710d6435c1d18620a8af1cbca358884a88b1b3422a86f528762f82442c86b21ae137c28d872f0e9a18944424a7b874629ec530906d21760d9c1bd851b09be14c4435881b10d20304a2290a9187151163b8870b0dd2495435e82e7060246442838ffc94f7515c53d94450ee22a02a22c7452889515ea2b87711895515e28d84df0a6251bca2b8c42a8df51bc3668c42a8df21ac86b862189be146c397874d0c4a1882a36c31f250518863108884a8d718843a652278c6215828f3d22700fd0dbe28d84df0a6221ac86b91cf06de479c1675469864247ca167c51b09be14c443590d710d243ac366917d238a1cbc85f836d07e20b3c4425467a876293aa32c0ab01952216436886310d6435c43490eb0dea1cbc85f87130e221d7c17a82a90b222212912d2252321518e1948c04a39f1b3431291cea88b2a041b7c6cd06dd291e0738a46a45b1154941511da88a050c63449b381d644724d8c9b11366009a3dec3d9245a0f5a1b7c72f09be146c298917d28ae450c435836f0b8a435c1f8914d0e9a048c31282f50f7a0372a30c4eb23dd5116a228c68a8bf0ca4608545d872a4fdaa2dc1c1009e02021f8d0d70b8a148c26c86cd09220fc49f95039889a0da481c852ea8b310c421a839508fd515e29184df0a6212048be86cd10d6435c4348523024e1cc428583f187e21d32a2ac04f0331514e92a86e9049e0b9aa28c7bb094151160a49444a89f1154980544d89de443aa22d44515f1512e08380c8a893139c087871500be16b40f2544783d60b6aa22d44519363fdc43490eb0dea50fc1948be4a88b2acc28d86f509be14c443480c121d6296c194876128871424a20c0ab026950fe9da8760a87b184c362875ca8770ca405592830a1204d2a1cc7d517c950de1538a66a86b039c8ac510b824e0bbc8855433862646348e254318dea196c9d1c313274550be22b865d285e1e848e0542f8cba4b02818c4f12062119c1ca93f7285b003400780b8a85713c423390d8a85314e47e3542781560c448a481369f7b14e47de4e75862a1f342548e74a84b0f8405681312422105a8b5c34522d609a2a11c0e7054e1f327f8c127060e452a7f4c5391f453bbe7f88eef091e3fa2927c4fd249d5086383839b20a11f3637a83150f992e6e93584f108ce0e541e983db00762e6a41cd1f10a12464230cc6190c2a20e2a0fc309231a4faaa0ec5391f0d506e17782ed1761506629c8fd2a82f14e47bc541581961eb4a09c0c121d604d428491f0a823139c1538714a163139c8584f559e0e4ad47aa540f98da1b34632540d86c6121c26852bb803e122c95d540ba77e13bca04d1bd221d501e07880d6a80b1a7c94f81e6a80731dc32c8c70a803057c0ad828ea7ff096414753fd9f0a3e3c2478ee0a7f70e6402e53f9862a0c2457553f787b60f549fac57d1159368602580370101367e6d08d9f09a14fce240851f106d4fc632c937d8eca243e89c92c09217242c4878026a6ef248c4928026a597152496550d18dea0c5486852998a3e4a629b1c15b26c5412e8258f78a27b1bd489e4acf89ce2b3a8f3c4dd23cd475607791d4a2170c44885535f86524dda9a0d37d26bd350622c8d409a6b111c69a531b83564d0281fc6fd207d46e628c91b8a54b15ac98d51cd955a4a925dac0ef176945f626a91cc8d6f139c8be448389061ada3cdc35d0f354fbe39790e88d231664348530d80724c3295fc4e7257d059e0a88166a7db13a424d449989d612629f5c737061247c2974c65925d2) (ReplayFast.packedGroup 6 0x4fc4544870b0e7a1f44362875d0f061a9c5f188b3052a0a945b5807b280953d638391aa8fa34fc437487d1095253cca7b87cc90b702b41f0885aa9e712a4a648b6b054a1f323e8ca890e161e0c37484f727e253cc37a831529ea01ec2f1928d0fa253dc38947d190c622c43e89413015a332aa7bc29b188953d6a7a82a505362dcaa7ac3150dea3912a79d3f10dd25324a79546b841e51aaa79cb6b0dea0c54a78c2a51c8953be1009206a9db02ac1949412917722ec090483f8b060e12271c4e3107d53ae07a82b5024153a685a82e8a9a3324c3668c9ea99303d403d82b52079508602a81e0a7e32a2463352b78a460bcc95b50278a4643ea374ca890dd253227f8c0ab29a11ba67f894210dd20edc1f794ed204e53bc37a831514e2115c9f88a6314ce1cf453594e90b5a53aa460c8c10459409e37a91b310fa12ac05580ad14da147c529902714ad539e271851f06d2124438783b0a9a302b452b4ff19fe21ba4a1083b714d61dbc37a831527e229c27f8c6e929da13a42429421076e1494a738a6711c22394531928909320c54a68873d103a145c1a283e9053629844578ff0a9cf13a42428a6711c2239424c86f510fa46cc8dd80a101ca539c53054eda8420edca7694ef8ede1ba2a76c45114e216d418a94eb87ba292aa74c39508ce13c494383d30b0e53643ae50278dea049c190873710fa47c405088cd204e0f7c41b54e7a04e3fc68ce87051fe1534637a90eb282653443b25149824e0c1c8a48134a7e3115c05693f0a9cb0c5405584512829538e0558a5ea9bf13fc27e813522ff406c8f848b3862a02ac1a294131039216e09b921128e51ba61db86e914e920fe248885b0b8a20fc459917e9c8b391438946e98dd250841db8a6d11c6237c26c83f0a9bb02b41f0831529be23444698851218e51cc2578136a9b70ba4a62c60f07d9527621f90348dd3527437486c520d9434682385168dd30edca108523293a4344385812d07de1ba453150d185de4342a4ed421076e5374a628a6687e31b3429183150e5e536ca6f88cd0b8a0fc4a4e84910246049401980dd07e61ee4a0a94e1814e1e1aa6fc31523895316a6286cd14d9531695f852314da0da4a6254dd87de509aa6dc3152905531618a91c510b21242a49c0ad019551ce21f8416a8430edc532427184e21342915cbe90d9a2f8284ec4e9221d4206256907aa06313c41ca846707a9188631087ae9fe30f9ca10856094f70d8c840489b88a2033a1dbd423076d21263db88488e2b0a8461d43b7876e537438a82a914f6039c1f78b611136115c0968bd920620ca4055805f10721eb40664a7b8e2a0a84a6e83b709e23fc40738525090a4a2453d873d278212649d585171876226c1f483e7072a22bc268942128e5226e92a8c628f9314e47674715a13a53741db84f11fe2039c1f78a7b0e7a115c37a925518c60e54233871511361f24362875d0c2653649159286a7e70d9c1fc47c981ce139c38988b90f92043c02f93f7007e0f5292ac45724a942761db9289090a53747f8852507de1c2c53d873d278212649d58517298a0c0417482e70126183c1f6935f049e093425b8b9b058d29ee33d909c8dd329ec3745255815a536a374d3ed20da0dec92a86e90d7a4e6253dc4f127ae4a24242852527da41b41bd949324aa1ba49d58ff50a2e1ae453d483b8c260fe21dbc4e707de4fcc62f876f18d216d42278069284e31941b483b7107620e41948bd8a9bb4fcc3b78c68a84f13a496b94a2a7e7039c636872f0dea40745ec4ff1a7e63fc415380e7284d3fc67f893f2a9b71964960885510a21f5c46881310a1247f2943c467072a13c4943942aa9b3160c2bc83d28e2b139c43187c70e2a043c2d694d780be50aa7f8c2a701ce3fc2125c24b29ab20841a254b1854e139c37a83152961534e04a88aea84f509c5eb54d18142194c81554cf8bc61ac29f9c0e72366313282ad055113d1ffe37b829b0e2509a61f093f284970a9c43187c7100e1adc805810d216e09a413586b501a6092c3ff8872a99b484496054cb81ce509aa64ca89298f04b40a754c58dea139c41c88b10e261b14a3e875c9073030487588388c6f1b9431b875ca987212c20e54c1807a515a53dca7b07d952fe2a6855f0dd152f62888434832f16a40cb54bb8a9a15542f454978a8e525a9eac55f0ab60d949ea45e78a9a15542f353d18aaa0d8c2ad836527a152e62a785570bd12a260a48a888d3310d434c842ea96f0224a5954b584264c32a59c04b01712a260a68a88a95f01ac51d5239808248e2a22c0d90f2d2a261aa8a88a3af15242a885e895130d5c537833d025a0b3c0738a890dea52bc1508bf3288a02ac32d91d6a95f2a24a2294aea9631c4c45880c121d645448c854af869e3dda544ca89067a04b416783ef0656115c5f1867b0156196c1948ea91f224b0c7cb50b180ce42c2a56c3cf0bdd1a1e8b78686a957022405c547d894241b4a3e9222a953479c03a81e6a94f039c80e54a58322064c02c85a8a94713a488791bd27d952861e388bb0711514e04981fea88b0ca41938bf2896f057c126818e87fb0d849e084b709350fe61fc84fb07f92a26a2294531511527e0558ea8a34b0f148d2549d89b24532a4dc5830c06191aa4cc70b0ef5525e2a88646a92b0e6403a83d8a92715242ac86e8a923012c03e54838e5e)) (q (ReplayFast.packedGroup 6 0x5394434884b018204b4295800b029e19ec1f7870b06ba03bc14f8c6527b23c9c4b38c5f21a2116c9098c6286bb002c61d4347890a100c9df42cf85e60d1a06fc9e11a1e43442208d22801714ac096833d0292002c33d82cf06ba037c0a48a6881bf002c3b8835d0292037c37a84df14c60c8443e913529c504be882853481bf0524005835d074a1f5454080df1562401443494ed14bd037e07684ab05920d7497986f50292137c28e94e50e5e44d4434812f21d6142c3af835f0bf6137ca72886d10c621ac2e291050a3a237c536914d22fa1b3406f80330e22120c06e85910ad22182540c32b2a4a1bd426f8a4b065253b489a886911f214d4868844915551f561ae86f509be1f543cdc14914950e9697986f509be2a0489a832914990d76005814906ba14ac19e812d0cf60b3c07386f509be1f545ee435d86ba1dc4005435d81ce4bcc37a852b02920cf4096800b0cf60b3c26f879b06ba0e945ba94e50e5e44d4434886d0602030442590eb0f8e54943af8acf0ca646a46208b5d0892484c90a8c3d071e48ba8d4c46521a20d8c3784b7581ce4bcc26f852b136a26dc8688ccf089202b429a886910da030442587c7242646a45678cc1071e2dd4917c46f06ee13ac2c9c5e307a50e9607386f509be1f54979867b0b260e945f8459381ce1bd426f859286bb002c3cd80e70dea137c38587d52aaa539443a87b706ba48bc91ac361297e1282917cf27065654948688bdb17be01a424c435d8dea555426f80e7001619ec2958149067a04b416783a506b946ce0508ac587c62b121d2c4df29ca21b4431886b0b8a21a436687110e260aa41d250d1890a149c1f18465265a434214fc4df29ca21b4431886b0b8a21a4366829ea2ab149c8aa515f889202b442580c10a12141491a429f853e0e94388462f8a4e0f8c232932d204618e4317912e89331124064c0ad0191002e0a484df0016126452d80ab065253b443494df0a61126600586f501ce137ca1c42af88b601a48af400b8292002c26f845f0a6a21a4a768a4a845b02b4917418f81560ca432d822c8017002c385852b2919002e00580e709be1bd497987d517a9002e26f80e70016117c7fd886d10c620f43e38499159e1e6c8d986f50faa2f6c0738b4d06560b249758485055e2f744a08be924aa1cf45ef82e70a4e093c126851707d20f9c0c751b389be039c22f8ffb10da218c41e87c709321bd43ea912b9e4e2f6a24cc06923f644aa0c7c4992512063a3cdc6f501ce137c3ea91b317ad002e07384df287e555400586f506bb1f545f0400b81ce3fec43688750f6e20f4431886908be137c24086f50faa217c1ae9557225646e4389871101b60364a2585af015a029c051879b1276002aaabc6c506561cf417492930eb9555607384df0dea1f545f4543fa87e3feaaa9c35703cd164e97987d517ed0e9628e84df090245348be885f006615a42c983a52aa316fc1b8954f905a220a430c79910c144ae034912aaa9b512c085554b8c3a1a3aaa4c2cd1ea13cf60938f3ca60b0f8c2309250882f1f4c060885110d24c1420b532b8a4e4cb489753078892146c29788690182212c98350d1a6564342aa3c46507c64cb42938395240644bc31c8379204544be2b09047225d551627f852ea60f0f840569234a4ef1f4c060885110d24c1a79ec0ab24ed3c7612680d69cef39dc78e819f1e7944b626180f32259550e1cd84d0a8f3146ca3c55418b0622b2a9fca6505522d82a9ec30d28e52e3e1768342917322c45c788b8aa7721a4993553990ce1fb2a04d409093548ce1c8932710d2212c91943a187421342a9bd2571049461637a9184aa6b0a941538a34aa63137ca98553381de0c3409b5531903a20945c7d0eb220a2e3aa97c3f1190154b614d8c3caa574c3c34651a38dea468c9f55529814240b2a93c5b70d1954960af815d05c9548e37a8710aa430e4421c83b2aa3f160c2c091068f4319743d0485590aa1f5c098551d8652301aa8dc5510c9154662ae8648a147015c85151218a3a4482a8bc6ab0f0954560258026a4fb136493e44e38d9a138a5c7d2ad23e12dd65ba92f3171d544e9529091236154462049248aa1f1514454550d81562fdaa85c45b0765200626f94e510ea209c0abc29b061a0d1206fc15701a620043cc80df01ba00cc8be550988b6033a1c0c3810941541e2d481948f731ee406e5505824e27caa81c2f3068554062bb816aa9ff3fd41f654fd80aa02e2888d1110265444e4349113229d53ee26f94e4a9f30ddc9df54f7897e145a9a5c791269543ee29090faa9e743c4a72c51d0a614a5626f92948f431a343d0841aa9bb0c5489a54838c4a493c95b547386222f52271c44f09c5501614d82a714c11ba6180834487e31ba40a583f0a7e30c1c1868c38a7030c9c9c04cd386d2317a665c3691511138e28f83690b6a138a5b9c3e128e52a2626c851f092122cea0f8c568fa34efc01f940a87e30fc49f88c7529ca2f8a1f8c6f507e2315c43e80ab17c51f3603d930287e31ba427b87d107e21b1488794d087e34fc41f883150fa21ba427b87cd054a0a6c66b8b730a46520ca6e807b19a64c0c66547cda7e222cc5f143f18fa21ba427b87cd0d8a443c1f847cda7e21f3415286e929922daa1f8d3f10dd2040c64f94f3192626044c283f08f9b4fc437a83151c8a12a43e647d18dd2) (q (ReplayFast.packedGroup 6 0x2b1c9da84ff229d217642e80710a5604b40a792f10eda29ca978c85d025a14ac0a7877100e21db4650922f21ee3fea453c4f5114d4b9e276910e90bb217403892e714ea29c428e845f0a6621a4875901f14954b9e07392f110d221d4060884b0f6e48bc98c845f24ca4b9c5a68067019d4b9e0739265045a2f7c067805f00d22f6c27a85e525cd4c669328be4a49b493446952f189c23feca728ca280cb019406d810aa5cf0e5423083daa42b0a74087521381ce21d43db886d0f8e5534087485d825a14ac0a7807110ba0caca92812d25ce401490984370892116c90a83e3234e4344aa38c72a5cf21a40608777245d49562c3840ea45f2f9c8408a72a44b138407388750f6e21b43e380672a9a4f1242ec85d10d24894077922f14ea292c37e92e6a45f03bc27090e329ca13f45f486fd203948966258b6714c1217606090eb10ba29845ea92ed148d48566488b6714d5484e29a853309c2147453a520f815a47528e8c329266d46a63a0866b1171469e00e802306c602e421751139096030405690bf826e04d425791a6a1030ca4523500b81ce04da5b3c4e129c922e629383e308ca53dc37848018876420238ac52b029d1c4e38a8a648267146463f407180161c2c295878320160c54a98834509be01c4805880122261c4c85f851b0a6221a4060831521d647c4284813301ca1bd43b28653282602848ae8295054a2d9c03d903c8e270c5445c92f30dea137ca2693bf0d8a0d9c38991a90a3614c4434886b21d6206c8f885051ff922e626f88b8a3530a9461f94c916c945361538a68a227402c03888010fa2444c8a684df0a3614c443a8827062a0d128a6c4df0a3614c4436883d10d6171443490eb08aa0c548f88509223e4534a7394ed17b54536a768be0a2271f4485fcc7f200a21a4a768bdca017002c0388c6109be146c298886929da2f627ffd3b501ce137c37a883922252a26544943d07e917562d0870886bf17541af4cab807a51aa43ec0c110364892418c31d194d18de28d91d11e79172619491c48a1702ac9bd435f8b921582097c311288101c6005870b0a5601c43c140ed88be04bc469407186be32ac03886f509be03b443490050a6a315422d844910fa31cca948c8881db0c5437a84df21d6504c8f893eb0eca0284284865326722b14629407181da0d7c4008cab106218f418a86f509be1c2c39e875d0d8a18dc0388531200a14d427e8761119e218c38982950a16116c63940718e1618f439e875d0c6e1b1418a86f509be04b4434886d21d6504c431876501421c4c32982a5158a2d9c39e93ab1126025c04d8071004d2d9e0568b668a17025c39e93ab01ea224c81e809b0a15390e0568c90995703b440080f506be390c9df8367289a1b1427784df062a3ffc978831519553ffea7c84df1ffe14d422f8c769fff1bd4a7c886921d647c43b2872d2806149c1a34e4381da0d7c4008831289a4efc1b386c529f213bc07a84df0dea0c547ff85310a6a13fc27e84370ec2234c863813508b64efc1b0944d0b0e53e4242896f1c86149c1f1932d241d3ffe18a86f509be21a443680c121d6504c431883d23e21d9405087130a12194c14a8133158a0484257805f2a16390e0568c709957137c37a886910da03048758863107a47c43898509052a04cc09084af00be542a458cd2b08b60ff69df83771a1d0d7e26f835f0a6a4014076800b0a5604b40a783fd0f163c9c22f8d268f17116c22f8d0a87fb1c2c4f0845b07fa32ac45888d3218e1e2a655cf2719b61bd443e80ab180d0ff621b927f013a2e841fe8d0713a2551c5bac4491a35269e2d1867286bf002c1af89a710d12ac670182031ba52a0625a848b1502009a1afc00b0e1614ac3c188310e7a18f43ae86c527560d7c1d1880110da218c076800b09be1c2c0968097013a026c4498ba107fa18dc0138e43204601c4a9185b916c101c607a8a8100e2062c25c93188c6f15342af86ec87fb224c04d809d012e1cf431e93ab09de0ff431b8347004e09946f88239150301c4a7549e18a561dfa4d4c51d217d0d7e434800b06be269e0608c4d1e7a2f623c5c78b19c122c6a348ce086bf20c400588750f6e1c2c29587830e7a4eac1af4893849a501a1afc96b18be551c1af8c6290c30274a7448318e1614ac005877e9003002c29594c68fab025c013478b9e7a30322fdc0732079142e039802689570f8c2184495a0162992241c45f0a690436073810c81db03b4005870b0a561e0a1d2c7bf10610d7628c8490853f0f8ca7b843481db4bcc37a829f06ba04b4295800b029e0e9426f80ed289a3c9c3628483116221a4389853508b654b2241d0eb29da4fac5f540ed813a4fc4a98863d09be120c802886901da43ac36291f10e5a1d72241ccab171e2eca1d2c35d062a0a7c31e873d0eba1b1426f83a501da401462140ed90d203b40539412874b1cf49d58f2707fa434418a8c3d1882116c056941486bf1124a4940ed8dea19ec434886b10da030487594ed2826171443191f10eca028405680a30e22142427e87350ca616443348133112603b45628cc9134e26a4248849500661e2a1aed2f306b90a7e00584df053e31b462580ef05360c3488a8344853f0a7c40084df29ca0a7c43a8827013a2e74179947306850a7e26f94e510d20304005835f053e1bdc61d435f98763ffc626429f89be) (ReplayFast.packedGroup 6 0x11948d4862f0eba161c99544998f16194c064885d029201c43ea8769093a4d7c5dd8869200a126465984ff09fa445a5ddd0eb17de383c3b1876513a3117c28484b1247d1f5639e8cb91766433c8aa8869090a4014694478b81921cf442e8149025a1e2c5dd8bf101ea1c0c15c87d50a4e455414f84bf014232c43788301086e32dc4e847d5893a1da43ea9005062a10446b6899f88be4a2c4cf85348fab21a43ea831517be33060609443280d2fc624e873d0ed204b45e1cbf11786401418a8411199235b437e80ef25224a2a5e1c8691786433c6204bc390d254f488a4bbb8f16032439e885d029214ac5dd8a0b90ba01c4505900510c20c545e14cbba9f2350a505c071191e1f563ea886890ab1cf40968a0b10aa2fc65f8915490ab2154434900510c22f0e2088d4329f235ba208c0ad0892104429a84ff09f6129409a921125e9215688a90cf19991e2e064873d10ba0524038812d17861da424e88550a4e4554982829f098613043c580a117e20ae46588301196e40149938d06996f21a44d5c0c121d626aa658c2e90522309604794fc97e34dec9cc4855893a1da45f88869200a38346938d1b16ea13fc27d86590a6a12a442a4bf1818243ac5f88d1f18160ca4a21913097e3212c0608449222a08b4a2f4befa19e32da5e1c73d0a562ecc5ddc8b90f052ece6908449176640149938bb99a5253e46864bb39a4221a488a83291825215605688550831224e44994f91ae1282e186831117e9032642e814901922816295878093df433c4349005193112666938e0f08be4f621a3d0cf27b1037e0e18240819321740a4852b0efe03241a3885d05721c0c07a940109f2052406f8499140a04845058875200a35c4aa389ef0c5d2b162e9872a941713e407a8703140a0ae4a0081211416551c6484a0b80be1c0c50289ef14152816a0685271409282e3db94010c5e3514616845b24c527be994803b0716161c395449990ba052406f8499200a34ac224831513a314d4299899f8952129c948449990d21f54434885d0292457ca038c1481bf0ae438180f5280213e49df94f906c20d9c09090d100be32444cf80df062a104427f84fd136a1eb424c49b5862a43ca06fcd0f01be4c9a4cfc86910da20f43ea8d0f01be137485e4347868e267c4da8869200a282c5068d712a8e21846a449b5818243ac8678cbb2a1a0c544d5c135026e1424817499f825a267c434900519a24a6ca01499fa19e32ec3eac449062a444a1a3d3bf29f20d841a387d5219e21a4449886113dd224e6a2886188b64c9a3eac9b521a2333a1a3c347062a4454434841109fa02b422491d5264e33021a3ccbb1a1e037c867953a81931f5442e81490a561dfc1a380c910c20c54397809d1126135480294dd10d212c406090eb026e1d8c0508653158a501c5ef4893862a1cbc44994e50952129c26e876111a623548638827278a04dc1f180a11771224e18a872f10d221d406090eb104e40bc3b18bb3026e194c8d947d590ba0524295877f068e032443082b90e0603d4a0084f90faa4014434872f280e2f623eac9d31a36149c1f1846523524cb489785d30c72495439540c98192147418a8411889214cc8898868819321740a4886110ba052428e84111c1a21d43db933905721c0c07a940109f2224c09080c908de49c403980770fa9032602f8c0708b60322430c2b90e0603d4a00944d277e53e43628361013a4344430899f21be0bcc5d3499f8a3a341460591230e5e501c4344861a8724ce486f82f317210d1e42e8149068e1cb428a8861133e274428e8315135643bc56390cf23aa137440e80a1013a2ee65d991eb2a062eea5d9d503178526ae18a89ab09aa4014a6e88690962030487581370ec602843298ac517dd26ae18a89ad13563324aa38cbd09ba4ab4a81809d1765274628e8db917e243bc4e889d32a8e2ee25f8ccb3200a21a4a038bec933f21740a483470e5a2fc4430d44d277e53e4362836110c230944cf851d158e137462f499f933e4344658486190c2309604e90df1c020bcca6e84dd174521869078c3a868f21740a4852b0efe04b41a3833910c22fc45f7c72f184a40148778869280e2fba612ccc9184a4d9605591d497e31cbc9af933917e24d948024bf1a41e2fc2430c86111714d9643491158892444a707d0cf196538368028b750a65380618a84b1094e1bf488a9503173936e668d90ef19612ee665993651a0d0d1e42e8149025a0ce442e93bf06c2513436284f902924ea4a1c8315277e0e0ca7c809d282a0d1c20683811c1a383c6dc8bb91c0150e699c8bd8a7534eac04e90d1174e4ea46314bb984122ee2a0ac409093527be4f789f121a12326464881ca78f030487587630eca14249e352ad862a2074412911521d64414956902ea8270a543955407a1d60304194902f24c9500e056844923aa444c27e93d990d214ca87bcbb521ee14ca5bec06916f9446e88d810a9aff401429a845f1afd0e06959838104c912de12784b68ea71cbc3a953c5a4ca309299cc329267133668a78cd8a76b01a45bf537b8916122412b4297852e0d12974c765095a4ba295cd2b9191d4ce6397933723a6234c254910529c9474e99b88d30162474a44ac29d1129360628e85191b0148560339214a6330ca432d93b50ec6234c978d105218e438c27f9190a29f138407383270dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x480633380af24021d7a94ec65908961cbc8e088992537212c875907b095a1d7a94cc4e122694a461948ffea4ef151c2cf86ef8dde1caa87cc72f21f1478e26f91e2a4cf54dc1a15257894e495a369d50f0da54986256841ca3b347642b0525980b6065292ac3050685493615e9098a2a3137c89993eaa2032074956910121d6129c8a84cb78dea0a9c8704cb1996232da921c315278e462a917c35b24cd41c683883aaa44b121c24485110a264e9a36bc5730dad2df6912806716f94896a578a98a42715f41c5437187e60ea41b85211800e0372443c2010c951b5e247907f110e1b5a907c57d290d48262fb81f0a3ab4fe46265115879644528d9d36b02d1003e00b800f00f9460633f93789dd3460401880351dd1460676c80331e21047e08f83d10105457e2ba803102d107be2b58168830b06740b44003830a000c0f751378a723f9288fc299253944562be85eca227139489b50f390d243ac92f50ef80964b52869c31517864582862d04d0f7a11fa85ec023002a027a859c5872445413627a84f308fd383e1f384349c1b006400f80bc9c0308643ae90250e7607fa6dcc4df218935fe3cf8d950afe0f626bcc455200635c698980ca9adf15942ca83af0d0616fa6b6c56910e60dc441687e69aa7075408c807c9aa31f6c0b44d45811e07fa695c44917e134a69f392609a4f12a425783b49a3f18340fe4d1b8a524ef2682cd051a1f43b49f54d0789622322682c4df0a6933f642590eb177133e636694b0900343ac425866710021d7a67bc42d08620e7405c4ce9807205da672c5a924b1336e19e94052001230e23088c299a340b4252c0a10195105644c88a110964414299853509f6129420a4ccd890a3332667d19d2876333624486ee99930c4c5e84cc188ba4f8a65dc45b27c532e6185834497df0d541614bb988361064256920896eb1d9489c841c9487199c9d14767826e04d425784b10a0e142420e91390ecd26d61d6837093570b7433b48b1a49a40fa449c30f228a4fba42ac73d1485104604b809d20990e8618a89aa826301c4208813110aa05240648861200a224c4e892750a3a0e8424e876917dd0e8680288b10741224e66d94f919c121560a48861200a2ee2208c869018210440988f3d02922f621fec0f50e060ff2208c0c902620524626438396ea401406489b502620e0c224845b08be104442a81270f16224c24e87691ad92156224885529f2401467b4b7596ea32c64e8886896eb03241c1844918a510460a480c919be3414a7c936116e90ff615c9400874347d429988610a3a0ff46954383826205240648383074210448fa8cb1196f049c39b91810a6932c667b94f910c233a2208c86913a203241c18c5287430c8418a8cde87070e841c1832108210e0e1d091f5026205244da80c9196210441c1831519c132c60a480c919621042505c137026a12a4aa243a190d20304a8280c9026205244349113062a2f0c5fc438385721c0c18080f505220a3427c8485277e5134a7c83830db6096409080190102063450583a099634fc49c04c018fa649dc42884a508352fc628e8532936b04c40a480c900e232c45f88071026205240648cb10642049c690873721ea26d428c88691ade218465d4bf186422fc46004cb199ca33e4614c315089230468898c0190d210425f8c0c12a092ece0818130969f006c01080b8916b1b8c27688b4955f434c9ca435d89aa0d72543c70524851006200949a949f135c94c4a0b98524d024f9c60f28a52176225868c8f1714749f44501888a140220bc321024e02b422489f3223e105a35ec4ad0ecd04c63c58aaf02621af493a87370642274428e851910d2104442e8f2714d921769788ffb11a61d8c32993051ada35e437090b88d7b04c4557878b025a14ac0a7927513a2147443488610d7a1db454e46bd93a221a443092750a3a3fec3b68d5282632abc3c5885d01923c9c0988a87200a293c434422d8d7a1bba098cf27019204c422f8cfd200a21a45e18c0082631384064853510d22f0c11688690182039c81680a1026213fc230839509c213d4909922500be0f6c2f28b4e845b0324270853510d203044258bc3180208b45fe485d81922abc5d9885d10d2282c527ca4f17870ca46604a0b81ce03245578bb310ba282c4344bbb814653825d9c45f08b633b2557c78b025a14ac3bb814e941703049328bd690bb218429a84e115052156224845b19d11e2e096852b029e01c43c5885510ba21a480291cd0ee235fa42ac07110aa217443488611e4e35447fd8a9a90bb21744e8c12721d6030439b93c890bb01c406480c11516039c9328c0290ab04b4295814f0ee21e2e06480710f16360442a8869200a438c5574855a4ea340c397940718051e2e06480711e4e1e2c060886910c235549b48cee8f1701c491744999fca3f8c33e8fe081931e2c32980c90e7a217442a80f509321da424e870305722eec18093c710d240144cf8c94893321740a480c9093214ac505852727821f543c148558932032439e885d029201c409688550ed212745e147d587c61cf49d587d489331e2c32980c90e7a21740a48071093203d45d98769093a1c0c15c8bbb060227445f7c7ad10d240146938c0d08be51924e8d0eb19821d8c3b28c0d13a230425ddc2e9052216948594bb38e7a4eac29589df17660f8c3c187d58c7a) (ReplayFast.packedGroup 6 0xc2439885030cbe039c09391d32242253232fc73106122474270865f29c9140e1ac897b11ae1dd4a6a891f0cb2140a46bc55f0592156c1ac87a38e8a198a1acc2c90ab6157cad28359124a198e3a18d1a86b356941ac89068cbf21a4875933711fd0d661b0932f06121cdc4bd814527c20d6446a8875266e460cad4865f0cc626bc4f584f52b31198e1b0932f200a569c29a465f86c24cbc0a293e112f6197c22085348cbf05144a643598f4625ec1b0932f06121cdcad595ad06b227a4802886921d64cdc4a5435986c24cbc4bd814527c20c2439b870b06b2110429a886910da43ac41e8763266e1d84ad4902f0cc6197c37c88d700d20e442209177021e0ecc2b482a323c156b60a28986ab570d84997814527c213d4acc898706c24cbc184897b0ed256ac4699105200a14d42238a08ab57460cad48c46ab4b25ec18390d50fae2354ad295a98e6e19643b155a5a1aa030443495a32b4a4f844c390050a6a2834ad3c9e5141156964bd90d50fae235418387370ec619643b58775142d568e1b0932f133556861b08a13265e281aa64c0e7060e5322acfc36106ca103a9dec52527795036381940cab3b1cf468d527f88e249fa86dc4df21b5503629284f3281933a60e98ce8ab370c9496455998e0614a407e940cab2f1d6c32355958a26143c268517789ba45daac9cd710a5d56469898cba99cb039c67252278c76489aac7c8670fed56363818782ab171e2488455898ace0eb483f422d8b1208b2ac3c13d296556160e79456ab071cdc8f890ed26115606a7284a7238555fe27092c8aafb054c2cb8794aaf70a6465c55798cb24a6aabbc0eb00d2139414c9415a82a043a125c2a101d61bdc1879565283e092aabac2a7299555ce1538baeaae306747bd556f8a2e0ffc9034acb959655aaab6d01b288555ae0a58a40a55f11749574acb97222ec40a295692ad60a9cab2876f21a62b2aab5cbb10ed62ebaab4c14d1741559e29c8f90a55f0c4c9575565854e50c2ab1c05f0f7955861878296a87b1bf4a1e50e7a78e439aaafc7c3222543f61b490fca60701e427a9302a2c30c3c867829922c1462e4e8918a9773112c5dc488d8d161ccc39a888ca5d343ac425865908964ba2910c0a1235d2ee618a882f8cb22ee405687668a071cbc17783090a0345143b144b38a0212cc281882ea24f1394893521d815a11141c880e72442444a672c4e500d2487247dc58711f522ae4558ce4aabb0f3c23f555b811233daaacd251012252ca44ac0eb1129555e12c828c936b00bc4da517580d20e440578445019a45d420d5555833207928c3d3391c7101b60369186aa9f3cb4753821d1e9548560759214aa9b11a492845ed8aa617b245ec4551179506ea0d8b9eaa8b33dc05f51a588124692a9ec107005601ba23bc387237a4274a04847f08ee12e434e8434aa77134413e8196aa5b16442df88810f82087c4394403807e100c903552982aa021c0228786aa1b0804a8655218592096a9a2c4ef220d35b60d38595075a00bc2b78d6d10e6187c9a2551b90ca16fa833c03d1113080483345bb911216ea83fc03320fd543e1009044aa1b15fc11e550b840200e4833550984024c321d2c3750066123c1d24117809a045c03e54f7878e42fc03f539b81a64e6aa79c5250f0553b601f838920da22b2a74c03b24b54b162e092c500dd0e961d280e28dab0e8c03f46b5891e00cc35a86d4a9cf0a9c1a24d2780d20a9c22e85b5068a208441e87c71a4e444aa23c2ed288d4f1e18a93c6a17f502c1c34bb98fae23543e98851015a19645dc484da886406c89847cf909a1f3c85f54e38aee0dcc41a8166a9c3129c0874b9980aa02f2031c0631731537e153941ea9bb03ec26847b188ba498c05587ad0f62030441e8d27026d4f2618a93c8a9ab0c544e882ef2315532609382ef222152fe5e187ad24c552be2778120a9370e44222841aa393199c8e454938e6e1d8a915d22b17cd49862829260a4f74c4c93d548f8a32147464c548d89be1bd428284fb2505521e14d9473aa620d12a35c51922a151a617794f306854a5e26c86cd0dea4a5a6fbcddf0e9237daa2fc703051d436e36690daa8a7512c21a510da21a0422a25c6530ec5510e0558135865204d22f5d2a70bd551066b88532825f04bc82e9464a87f0da4a90543d862651e2a1cc0692a110fb630483eca82b1f1ca6a505f89ea46724dac569136915062a081868007165c2fe821f00050eae3e087f120be14fc1d55407a80e3b2aa07c6f50ec9501e71183ad1d91500e03883f0a80315e432353f186ee103a14fc527053d4fa61779254a7c74e4c39553c98e5e0bcc8a291f0a78b0c145c753a985de32929d3c01b004202f29d1cafd05de2baa9cccaef06d22bd29cac48904b10ec61fa867d07611e8605787a097f32fe457e5381812202f29bcc30306162b529b5c0f3116d4d5e2a3951aa3b7523c8ed5341a81e31aa5fcc6cd15e90c665fc8ad706322fb2896c4d1134f41044d350b181e244b2856c6af047d16de2db82a92161371e6e3813697270c4c1848b92a00f17ac2f4870321593f667ec90071fa219f47e94fd99faa3f643418fdaa56b3bf495a8f4aa67306a40d18ef4a4bb00d492e5327a8ce009a97ac66b24a14bc609e80bea55b00ac2b383ad091e0dccaa785c0823b047408a84d0a12300b49ab90911fe5)) (q (ReplayFast.packedGroup 6 0x2b448c891f0cc60ec48fa88011229164e220852b08f6007401180bb12f611240a3855b0aaa368c2c9866f0cb23b3a2c9d3c113851106502852b08f6007401180bb12f6156c2aa876d0cde164c0568919123e110449245938892253c76743598286265c20a883706b214a42c993c113c5164e4cb8415106e14a49e08997082a20dc1ac897b0ab6157c2aa854d13fe164c4db943d12a5235e2b491e0906f051c1ac89c90ed225ec224852b028e0d841b1847b1386235c46c89bb100321bc27a83d3113a16b48b24359828625ec28e84490a6621a440089cf0e5e0d62400c97b028e050c41b851d089214cc434859321d6200447548f589ea0f62400c4490a3a14cc43490eb0e5e20049f7894291d74fbc4d248378a5226f44dc883710d221b4875883d10ba26fc26a93ef133a566494084f511ce26ec034943e90bb0d849db44438162199c1948c010ecd110628d9388882b265c4178441019205044bd8443123e19644bd84490a56247c20a8361277e1a34345891b0b5a184c8fa959f10ea11f43db89552795110e42e891509ba112422188ff0cce526c425886923ea539433148dd89ba4b22221c0ad08851106472899706c223ac9db88dd105e00740118973088225ec1c8882f11ba218443a882706ca121c9f284e1013a050c47a89b7126a2684a818313128523d643687c710d203ac88988f5053212044e948f581d61bf442f48eb932e20bc46e885d06ca121c9f2852b02861e0246ec8dd002a007403f882f12f6112429580c9029e2454034877712f6156c2aa866f08fa247c32c8e7a91bb20bc270897b08922174064891f09061964434844319f923661b091f5137e4cbc5f889c891af14ac4bd8449074611f40a389c312f6008c00e8947017a4bdc8f4483788920d84695883690bb11bc9384837a3ea272499789be905f051c4b14135816204d23e7c3252afd179e33383251d8d164e011801d088302f48d74147828e110220bc6f509be1cdca364147882e051c4c3441780e2105a0a3c14d028d110e05788fe882f241c0a18147888225ac4bd8443082e179c2788593088225ac0a3897b06c20d8c0a2814b123e236422582a70a720f4c1ea94bb03b60764a0b45e78bce11044b5891d02821cc6a6f88f28bcf11044b585e712f5164e4bd896b0882164c2f3c4491a09164e20b85930882105c4b5814b201e24ac152941e8b27261c20cc361002a0d8c00e84f1083211cc2c94441828e403220dc91d07e227da20bc41708810ec622391f510da20f4435881b0a3213741c883e106d20ec49194417828a105c4b5814712f6106c48f8a1508874fac46990c72a09106e4b5814712f6106c4f689210722110c32f865911a2214493c441b92d625ec2f3891527d61964468889d0835179e4b5855b082e155433781470bce1cc42da897b0046007405d93ce8e634fac46990c72152052c475441792d611044b985250592121c20b927f27a9105e0a38417029614ac47788f707e2051446c4417828e25ec0a28731054e1f3c21c84168f9f487448c44178722105c4834731872227f44908439082d11064b98987088225ec4b5814709ba51c4434884b266a1cc405789508e6313746879470888325dc4c3897b088213744b5809d0e62051c29a8875104e4f1468289508e6325ec22081470e611e8e35786a72b3d1cc668289388d7b0c14a23459380fa0f52281c6cd13a5128e27493d6883716d442e441986c20d8c27884730b25105e09380e728490e0e057841886b320044a4431b89aa40e20a3c3590a06051c4c3851d24ea0c6a1a4c14312d5051e2818987133625ec0a3835906c24cbc1a488e911e2135428c8417028623621a4c4e106c24cbc4bd84490e6e0d641a489d30286246c09383212a0a039c056930708360e0a1a4c4e10a32105c18dc96b0286241a15dc5230a3e56820ffcec703fe0d2475841ff9d663adc1308e96828f05240a3850306b225ec1b089db08921cdc37e831b277e274c26a93cc828f13e42818359059225ec0a389db13424a04acc938312261cdc2518131139d051e27c8503059225ec2ad80230aaa007435e82bb028e4a04acc8777017607fc33c87a308fa1cc42248a008f4701ec2f293ca8e6338646d18dd50cb208845714147860225ec00a8025004600744d784491822051a15dc97b0a060b2415d89af089200540128023003a1e8a15dc2bb0abe009407a87032aad1af63bb86bc8947146c1f08449024e02b43e79307094620da35ec4f90a0625ec35e8a0f135e112cacc8731123a0c0441746bd859225ec00a80250046007435e8731188e112c3d1c7a3028f051c48547a386423042398c2bb0ab6157c2aa854d01ea1c0c9b182908d7b0aec4bd855f004a155400e8301028e1af400a802500460074623890b0896304235ec0f50e0606549ff466386c200540128023003a246c99793768a070d640a6896a88371f5c46a87d310a2196419086bd08350d661ac88e50296261c3318503120d197e18495a88a070c1c4bd86630e6232c493a84470cbe146428147318e6214744838307024e43d2331c2c90ab6157c3d182c90ab6157c331835912f60d84997814111e21cdc18488d723ea21a4875933711b9235e4bd844711ea197e4bd8441086e279493889f08a070d84504932f142d0e0e1b0932f070627e44fa89e5247d0d664bd835911ae) (ReplayFast.packedGroup 6 0x9040eb81d9098604840a78215013a121406e85ad0602179c2e785db0bca486491291470ed645cc2f883f317ba2bc46378c8314d201a43d843f3890a17dc3df8e1d07e6386a3dfc4b50986048424287491b5e365c6ff8e15091e041c1d48a988bef32641b48c7a8be312d426181211c2236b46fd8e131b221d240838a748bcf1224242877d204a15ec37643dd86960f743c1834b048204f40a7924b295510a669d8d5f08b61464a2043dd8a6e04f404480b900a6015c00e801b029614ac1a58241047e16b497885270602134495389a1066e02741068339290a1c1417590490e5a145439e85dd134a4b9421b84290be2179c5ee83dd190517c65f3905918f232843d88afa8bcf052c95f9403230a0a9c576442994d2287c1f88a7281bb037416481ed8696428206ec9af069609040ec819b047e08043f280dd03da370c6e685f11b1907b606e865303da26bc4ce834b048207340eb81d9047e08043f292f10a4e04f404480b919ee003400d801d0086014c28b91a503363ba419b82df0e820ce412e828f12f6058c2b187d90fbe1f043f887bf08524d3471c442988523ca42fe89bc8853165c84840dd869609040ec80dd1b1a39ac09e914703da4bc404489a481bb07b41a5823f25e204f4044821501ba381c2148fda81bb2674016834b0482066c11f82010bce1f7c3df87d90fe204f404481ed135e075c97880dd000e48246e68f610853451c4d240dd805a10a48a389a51bf203746d54429805a3ee477680dd820e03720f6c9af133a0d2c12081d703b2066c11f82010fca4bc409e842107d210a405c8043136615c44db82c903da3d847358fb91dda17dc016933f020e1f643ef87f10f7e48440f841ed8bea270c71c8e4103da087c9a587f4938717d42b8802d267e1f643ef87e10fc61f043f887bf0f521e744de80031eb63d7476f918108a21dca4dec02d1e523cdc76d81f1020e48424dbc34b066d26ce1a5824103b2066c11f89b305920cda4d9c201042a3d7c79c8e691fb617c62fe821f03da17c49ad49b18fb600b40b141ed843e07b24d7c34b041a08fa4cec34b0482073411f82151e2a083477c813d25e2149c3f28ef503b238bc4ce8089135e3c4c0eb8f0d1b6e052c04e8ed9134a041c4958f17043e19fc52d49af827a0d2c9788527047e09040e687e51dea0764717899d011202e4029800d1e2636dc0eb814f041a085404e8ef91e2a40f485f89a51e2224ac1f983a91e2e087c60b49a58a4e33dc2cc90410ce126761a586ad04824bc44ce85e508ce1e0a4cec34b0d5a08fc29c899c93431c0c19c499d813a11fa4cdc2e10a2d25fe3c187810e3e1d724bdc7052109254e57e8069297e2fa24a8c6cd1995253e050813e929b4f4c0054373875a0dca17fc2ff02d5252e15582f704ba548243cc08908462e6243bc5650b2221e443b85be92930c5488046d780661b5a18cd3670631251e1838cb0855f13941574679806a19e24a1c08f2b0d22f628d88bc8adf00d4a7143718ade0dc249cc30d26f10c6e28d831a8833052c20c42bb8a360aea49bc3e725e9047e0ed811e8ae715cc83f48ef86ca23ba49ad3d1001524ae28891ec924b00e4ac2491f84264ee248cc2172615024e04994c4922b464c00548a78a3e2a223ffc777114d12563ff84949217121c54047d593ce1f5247fc523239d23e627089b291ef0034a5448f3815e50ba032c4db00c923be8d3800a91d754d4a9f48db8ebe44e4a4d48d98f5a1ecc060886f141520de93d9122905f441494548018e7e2a1a3d1d2d102c51dce083806e8cf315dc96381668c53114422e86288cc700fc1c6840d25b6496a2f3c5711fe506960d290211e5606960d28e49034e3dea0d2c1a50346394a2c9c5e70b263bec0d28f048bcf3bcc79581ab1e61164e0d0957089472a8c559845715410d667998faf044e3aba0a3c31321f1009619491d28017128c1ac8147004a05340a4800b142623cc07386f50e5e40744a644a386b2051c09680250e1625ec2af80230a9a00742c985e713c6276c25186e713a61b341f880bb139e02b43be847102963b4420c84451395179e2c989870b26051c01283f10296051c012870b06b2128c2f38359028e009433194232792236a331d42311f1179e4bf809d296223ba1acc82f0e7a4ef41ac882f028e00942c980150a9a4f041f889f7013a1e8c31e893704ca37c21acc359105e009438594f32781164e0a3807100490d662ad8555105e19bc0a3812d004a25ec011801d0ee64f040058a0f017636920a3c359028e261a221c6cd22790d660a28906828f241c0a18907028e258c012870b2b3a2782061c66706261d92012c0250886241a012c02512d605341ac4025932e0d642928147018600944b187752782285a012c72f062a0d644cb8025281a03944bd80ad026e1f5c46a87630eea253a061cbb912f500964cb835912f600540128023003a030c3ba8bb91361030e4a0897b01620cf400e85550046110c061897b0ab619e419c85e686b30d644c3444386b256b2220c4e12af643c497f441599fa4f621d8c1ab1c550d6620a899712f60d641d884410892156c2af85550a9a164c492844312a5164e22485931822110c18a87771291164e3978449123214bc33388fe8a5f146c1f0932525361d7c43484a70a5d11063b483b192f61124295836106c611ec22087450b26))) (q (q (ReplayFast.packedGroup 6 0x376c34d8674859719ec120425f8b7e1abc1d78dd284b7194c6e680011b82144c244848b06ae097c6e782e9067e061412d825d0c520b2c29d8dd7181606ac2c8865916a207042f846298002370428884bf086a10b43f286af1bae42b42b581ab040205943ef880f05561c2c29c878284bf194c28884bf04be00046e082cb1bae06ac2c8853b17be19642f881c1169917c60d585418ad612142a0453b8596375c2c881ab0ad600046e084850cce198432d853b038215066c3802d03de1f8c43285bd0b7e1c3c1d183ad1bba374401f92468a7706ac2b58dcd17121abc3538dd3069a37640b287e30f3a219431485be859700046e0859f03861aac9b98d8703522d545ac425f812210d20c2cdcf067e0a5426084c31b920a34165825f194d05861d183ad075e3744a888dd2800b07049b74001890a061400085411b8a05840ce80050a76374401a8d992366376c0008dcd069617c410088b9136e375a0b0c19d000a14ec6e880351b3246cc6ed800102f60a540b085131b0e03146e98dc506961a7411f8241042a26740f149bd827a52da4dbc34b0d2e26860ec8240933b14e44bf45418122371229dc7e310ca1f843d4819d090a00fc2a08dd30a76375c99492131b0e0e8c016804712a71dcc6d34541807e12148d284091bae52241c385951bba0e8c38785c08a7712141c68dd9007e165434185bf0b7a0e8c38792471bb900160028485030900062428001030b15dc2b88dd1071a3762000c0010fce1f6c002c1850062369a000cdcf04c6067424280050ffa1f6400091b1030e375c29d8185006a00b46e893291b0d00060ce84850002011c0c281ef1b0e15dc6eb93291ba100166e68dcf04c6130414a84c302f60a440ce85130912122c174825b1b920b2c1238249000a150245cc35702f60a5428984890916130426188b901220ba41488dcf04b60cfc1318dc90596329a45cc8b91b4d242e01b848709160224a8a48b9806206740b187d90f8212242458d99009246c412e826104ae37222f8c239047e07646eb856b033a46cc34d8dda8b7309844ac442b869a36fc1038db0869b08241018dd8856b12d4a3f42a58b2e4d3c136d5390cd107b62c8802d035a0ebc3d140dd8cb64702048d2f10696024406e93050d3609b206ed2f10122037409e834b03da053c13fd4b7285507b69788091072a037409e942d0a4e0d2c0a584f703da1abc82982b500f60f6413f90752b2a22b4aa08587249a1d743c2427f93421e0a0f6c4f7135e0d344db4091827a4bc41a581ed012214ac0a7827f134213e415282b5085216e4aca842b2ab516e60f680910a5610a409e834b25e2149c0a7827f134213e4152942d066e0ce44f6834d2756242a214c6af08fd0ad607a8338854b149c142c511214d09fe09e942d03da0d2c048852b029e502c978830101420cdc3c1877f0d5e1a9c34d873d13da1d741f486c504fe01c426f809f04660a14802886d10ea218c41382a52a4626f42dc8abc854b0d141528aba850b35e4596427f9af210a20f6c13d25e20d2c0f6827f066e1e0c3ea877e84ff4bc41f1834b027a118c136869b2ab507b61a581ed0eea09b20f6c13d06960cdc09e834b029e26840f682b907fa03d44ce813d0696053c97883e3285a149c13f890b069909fe1a592f1117209b604e823e83db04f41a5833881230d2c09e833903da0ad4048813d285a052c90b80dd069609fc14282410efa1cf4a168089291653f413682ea850b07b415a8091027a50b43b7828529461baa2f3c2a316dd0a1615a869b0d4e09fc0f685370a72037409e942d25e20a14a518386850b20044e485270b1a556c28883e907ce109c05c801b00a6406213fc2b50a7204f41a592f104fe1a6c14285152ab50a1615a92f1069604f4a16827f0d3614e429387b1085a1444109920684ff084c11f4091827a50b40a592170a6e14e44e480dd06964bc418080a10eea26843b58241056e214c39586c50bce0394266828504fe22bc0f1808f01220bac216872d0ca617c463d8c6f18ee2f6c57791c1178622622f8c5f113e227d4228895293eb371c51849f1954e359c22e89528be327c46418a6908ba17c24f8c5230ec6233446990d7218e1d3409b861b15f117c603480e08bcf4bc429385e70f6217c42688ccd13d7151c2a486708bcf04f44ce42b5827a0d2c0a782b50efe13e415c85e68be34bc409e87b113e217c414745e781ea04f42f342b5827a50b41a5814f217e502c0f6825d01ba4bc4180873d0f620ad435786a70d361da481289f1085a1b141f494b32916027c10982eb040208cc12785f10dda134c2b189eb1ac6344c5c086f529e127ae4f5845113ea0da45c68d7d0b7239da4face731fce3fac79d8f1b00d6164484849eb93d6353215ac13d0696053c07a82410f060ad427c85e693e353f404889ed8f6210b24f5d4031645279e22d845f1a7109b613681e293cb121428b49c9803a008c05c44d789ae45024e1c27704f256524decd091a1a01c458949b7a4a243644d9c3e9296526be27b807b21b1242e044890b0a2d269622b845f1a6d267616f828f0f7f0224a7e47b18a4e12fc21385168be3149ca4285110859179ea5b81208bb70d14860876281bb1aac06e43f38032007c05c43dd8a7211fa06ec34b027a0cdc09e834b06720f74289834b047e0834175813d285a022405c801b096a) (ReplayFast.packedGroup 6 0x40ca339c553208518ae5e1865b11321a2a313d3dd203d17ee22f8455170516f63eb88d5207d16d639b884c831f07a40c7457d8d4a565a2b9c0f30bf515067bd81a91e0914fe05791c88a7721a4801428b8a421cbc15386f50d9a0a2c93e44a38686207441290eb220a560224fc30b22d511ce1898323a28a471218cd367062f0c64239831706462c2a239c83116010dd62608d2886e30c4c18a8ad886a715ac0d68ff2869b13b4268427784ee13421a0d1cd155a135426d8ab485ab398472082d51cb10a765258b4d053a2f5211dc23b0bdd0bde08384a2831b0634148427580aa4b82130cf2d044e3e3212fc30b180907462459394830f1cdc184834121c2495c41241858232020a0bcc3c723b905ae24284bf096a550441f803b07b5058670a87491c35038e0e88176800337140008db1042600046d881610fd2038c6c380011b6205846d3802b033606dc0e481cd1b82372c6eb80470b2a05ac6e883ad0ee61e943e0818704ba09840bc8dc882d700048228db082c337740008db102c241a46e5416181c6361c6d3802b000236c424284c3096a0a54083812102c2066c0db81cd1b82375c02385950ace1c3c9568dd1093e0e8c962416181c6361c08380011b6212148328dd1091e28ec0d181af1b822f246eb40e3800236c49868001042636c2000cda702d600c40718dd70ad605840008dcb023237140ea835101060e8c12f8dc1034216540c287e310ca0b2c2df425f82c200046e5811903aa020c1a880e3097e130c25a93a500760f4c120847326e2053c13a813e82d705ac6e280011b96058408c804b01c612d40ea8351001e020c05e82d9048105ae0008dcb02c2012c01d837482d300ecaa040e382c205a410080011b9612140ed93291ba200d42bb8da70a7e3774247816b0fc220cc3cc85730746020c08180e284870e8c04141619b0e090c6e98161018a36620b0cd8702c237143f28dc1033e150401681850fc61e743f088330486374c0008dcb03ae05a410085130a2212242438485097e090435186971bb2376c21686110ae20dc48c093a706be37441f79016848737140008dcb06a205846e286ad0002424c6e541619b0e375c0b08dd71b0e00b40d681850fc621942b58dc5048600046e582f71ba6097c6ed85910b7e170433d870b06a61e0a17bcd87005a06b40c287e310ca15ac6e281690002372c0628d99042a37643418d6f0b7e37042c781bf10fd097e6eb8d87005a06b40c287e10f52371412181690002372c2438485091612fc26184b50d3a0bdc6cc804500de040c12f8351029e11fc09f8099012a0f6484188ad037e153c9cf42f79b8a1a746eb8d87035a090c961825f82d2080412f42438486371212fc3ef081219e46e842439b0e00b40b480011b96090c1a882410336075c0df81851bae37043f188650a72374c6b782151bb1090e016867b0d4e37642b886ab1bae06b40c287e310ca1a6c3578ddb1ba616449aa418582d208040008dcb1fe615d42b58ddd0a7e375a0b4c5411b8a061411f81691b8a1a9c3ba834d05ed08ee2be83d4830b05a43b785bc82c312140b041698a8214ec2ba8dc50002372c0c285b51b0e00b412181d71bae08ec0b487e310ca097c2decdc50a8208fa121c1850b6a361c01685410a7615d46e280011b9605a43f188652156375c11d824304bf19ec12f45b58a8237140008dcb03aa08e20c2c1850a8214ec3628dc50a26066c9c7875c86eb354c6e241858a7606146ec837517621d246e64375830a0d3217bc53b05ee2ec20c2c0011b9637142a085b51bae1a9c3c2864d0e16189c1f781851ba214ec1ba88330fc2457c6d3437586ea369a0c2cdc50d4e189c32681850002372c2a0823b0a7615d42c184070c92374c2ff8ddb0d0216f46a88882847716542c88dc11bb606fc34d823a8c4f15046e2819b047516d639395168a83371400083511b9514ee29d8dc50d4e37740008dcb0a761214391875b23b514ee29d834d869a373229fc489090a15ec39286ec8a7737746e280011b960d4c3918dd90ae2122424286eb0dda1d142bd85871596375c29d8dd1006a375c6e280011b960d4c5d084bf096a2d2c7f981d5037e1f643f087e31b0e0f646e087c110661ea443283ad0b2a21cc0239091136a2ef403784410b7d14ee0008dcb033606b416381191b0d0bde2428baf0d9a2ea2000c0011b89096e01b804f038e4e1a0c2c485006a0e346e8400186ae14ec0008dc104b6376c9ac8d87035200b42d28dcd0a26144424284bf030a0cfc6e780910d3610bc33890ad0a7217cc2ff80df04021e043c18dd902c61d143ae85710fc61e7431583ef291243120c2c0011b82096c6ed93591b0e16940ad82950912121c25f84c1096a06142ff85610af216042c18dd71bba1cac6e883d90e1e0eb468641858002370412d8ddb26b2361c0d4802d1b9a0d346ec81630fbe1f8440788170f521a6c06f8dd70ce614fc3418dd310f2366402281850b6a254a0c2c2f70592122424582ab1296097419981848a7f00046e0825b1bb64d646c3802d0352058c3f1879d0ae2150429f86268ce712fc6e6834d0002370412d8ddb26b2361c0d4869b01be375c01681630fc61e743f088331bb2121425a87491bba19cc2a0933b07de52246e883d9075a342a339c4850d06186c6e989b51ba218a620494888be317fc339453b84b6)) (q (ReplayFast.packedGroup 6 0x3cda717ce2f033e4ce47864e2f9c5e067472d4d958b1601046ca823304c92dee5bd80691471398e7338fcd075e398a733c3a70752399a789cf131fa53cae7218ae6810b021496a434d890a0d32789cf5d040a3c4a78bd0411dd93c461d686d69e0f067c7254f05818a3a9a77bc11b0226134277ac52929b93bce07d813e9ddb53fc28b4d319a62079a170c6bb05c218326c9c03927492e2604e9072817702ec6c980530175250e09e814e80071fc40014081809e00dc040471d92863f221c4c3a3071109b62cb826d26b5047e08f871c86a3075c1a88240970f182c41a4acd9712117c5c34835841a2b3238ec3cf1dd252b4041871d26d51f6e3ed81ee879b1a84aae427da2be20d4ac4411784fa1342040c11701020efc1e6953a9dd300dc9c349e788aa279a0cac54703293b7e0e5879e9db7082c76cc08f113d3b461d587d902cd3b1e100946e9d67160c9114e77828a02fa735cdaf15f53986a8e8b129cbb50dc63c4e5994de0a646224e3b89ae31d271ccc1f07e230ca69fc48f16f934d6100809e9a3300dca48444f9a6a34fc2278d56944b196c68c4831906228940358a189063019c418450b8a162c5c0578ad69b33039c0938d989c5329541f88a5c9c3b148c3a94e1b962a186c58f4e19954228ac1f88ab48f63152c2ac86488c1b18343a142698e6e09a446687b09bbb01a4272883d0f8e3772709c201204a1d7468f89528c97160c72e864a9c23080411f4d31806e479a68cc659184d2f3619481350cce2f325bac32901622dd268acd150c3a187c68c4d159a62189468a4cd399a63182325c7890c9538361aa8e0c9c1f086c7a54e0d869e3eca6ffc327222d37ee8dd8c5c971b19645c64df98cb61964605489587c64fc2404c809112914be823852e9bbb47e48934ddb9bb62f9432c8bde9bb7196c3338c8c849f1c1412791969b5711a46d5943a9bb310942684dd78cce10fc057937c96eb199c5ba418d8e0e06326eac8af2875364618a8d909ba7418c95248b98466374c71d88b91f25374e119863f1f29374631f90249b9f1c3c7c44a3b8cb228ea3f6d57d0fd9373629c8fe09b9713a41b089150eb6441a297d28f05d110ee21d852e906f116c41b48778cfa21da5fccbf915f537264ce92de9b8f0cf42f343738ad20dca6d8c6811b610d4e01683529b8b00fc8d2493788d224da495c50d1255370e2a992769b83069ca964dbf8626521a264c4c921610ede08183b69b63088480a4ce5888a33926d7c2a7143d36b653d83da9b57132c3829204854b104c11382a49b4f55946024da5a5722b940578b38999b02bc33383131a0a3334280881d095a1414a61466b8cd607d45ac4da38a4e1c1caa148b98bae22e2544c36306ca2a226ccc3072221365e22a8346958b13b43718ac49b230c4c5684d8d86222f92504c30f1411361e70690129ae34c3c5e74b838a522e0a6b7c3130945357e36290dc9aa7019c151810e97071c0c5c148b5890a22d46a8d04723b134ee38184ed056e4f8a117c7f9045d34e6242951f0f1934de217800a84d7186c1354d298f121922687c2a300ce44348b347cd8ca6490a2e3c4f70f9905de15c83fd0e0613e4400872b0ba6171c355869f0ac207d40bb4d0b862a462a608c31318212fce189830f17e534266f184d09a0b0c4c1a14ccda28a030a665c2a322cd32de2ef84f505b12e661898b9899630c4c33380c324c24cda653c6c52825305e1138e8e97072e0c8d7422b83d208aa608c33d061e4d7c56944799c1e11e2600d39915e12ffe23186f0979313442d49258977b46fc3474b9986122ffa402c313061e2932401c6c521351e5e32d83130e5e1402394c6670626176a130c2611d4d05de0bb821886d70dac3cb45b98b723a8a24fc5a30b4a1344394829084d7114c345417f89ce0a9c18580eb0dee55dc1a2849f1c8a2074410880510c61f1c1359411223e48540bf856710064e6a487c667087e243a401d51b1005243e48791fe96030ca45804b8d887a4b025c1c05709a11e861c887a096b30f9c3084b55814235e2596d45908f52c8e28a82e68b93510c80d85c8960355b45e84ae38d023e22369c4df0da52af622f90f69567274443484830952129c8ac45f586120bbc2fa4aad863e560a54cd0ed17e116262bf85890e552a2621a800a950f1e3c3fa9208950311bca674a5b88be22c251dc44719f9285e37b82a1289128568798ffa942713f4a9b46d3a276120a2fac72f196e147427090dd29ca44d4434886b0df21bec87590d70ec61d4c2b685f50da5283e33388da94172f0c434958129ca234c25490c724c9282687482992319281615180670686438441084b1094e463a500c093133527fe19480b123911ec619095a88b27196c9ba405780ae12fc28b87b1270106962c981a5007238a23e7ca6518ce2f6463687cf187505de01e817691d723ac80045e791d629cc2f38c6a93f33d4478182031f0d27de35c87088bdb152c2f649f584063d3a4f8ce4b040638fa4dbc73d05d526761b18365085a002a4a9d2b512a63c1c1038ef692a74ad41048f54929710b43288897085d22e62e5856089af147c26b484d9eea3d241018efa907f113c1b483f8851b130c260828c906301a455f47e988be49a47fd479d88be35c47fd4799a03649923b9c45f0d1d1c9633a89eb250d1bb6876903e8b6b049c2da46a3816a) (q (ReplayFast.packedGroup 6 0x1c2c4ff86cb0d8e4504480890515a247fc05786650cc208a4579887b1976205457782f508d23e1a4ffc4df29ca21d43db886d10c621ac86b886921d61474385914115a21cbc37a91ff015e1d34388865304522bcc30985ad0d6232ec87a44d9828613621c8c391088a27fa545c53110d249d487c4a4da23a3582150c14d05410c960568b8c8543050c150426b8cb609aa150c3250542335c58488d717ee331a46bc33d02610a8619282a11889210e9f993b685430c941508a4d10861ddc62343b5876a235c1d9484390862f523c7c0db01b21e3a421c51d09c214c4437889d0cb6210c8e0809d160529363bb8c4702922884526884388be1cbc54c9130864b0c9464f81431085037664080dd1935210e421832517c61cbc37e94a715ed210e0a1872f064a052452c936514550c960a18843064a2bf2421c843064a13840a1959b15a1210e19282a10eee14740a4814321990c968a782a1064a1ddc6fd851d025a49d48ac4747829229d2192c1490192292c29d8a688543050c1508149108605241508cd90a3a0c943a384e119591d1e517936915150c9628e832509c21d1c27094e510d2444c270851d158d210e66a92a91b0a1cbc37e91328e8f445c5834325945e032488842a18286437437a81491952437457b8ab701d60a8486e8d81064a359479390cf2abe353a192cab721ba052407582a10dea0c94706884317c61d1c80e4ab7a1ba1bd40a48ab7145603bc39790baa1bb457c6c090dd00e2456c8f28b2909d63c9c8f792fb1669437626f814922524bcc86e515f80e22ba28adc4df23ca5394436946115dd13660a484d8a2672d0480e8c329953335c5828a7d0e5e039c6545117a29e445a894d133146136060a181490682360464e81490682050c6c094d11087327c6228a6f10862bda6c0d15b1b0214c443490eb194a2bec8948c48a2b701c457e8a1f15ea466c5744cd999b22d225fbc53b17ed456662c8abd97ae2af457546378c6e2fa2377c5530b9e1c0437751478d063e228a2c07528ed201e1b183650016272434c4713a482233c43187c7100e1c4a8a0d1e315f544fe1928c44a27b117c06647c58f8a449a860c4f52181439697690e4a237020c9449490864b0c941938ae0a19b446c50e45eba19a17aa099c51b02652cc688e8b30a2732bdca978c9ca14f15240b790a6a0fb01c45754d6596860fc46b244d980e2287a221c3291455064e26c84428323064c0c8855320f944ce9798ab88a772f0c29d512184e62c8a88dca2d14b6288288bd59b15c9444e5e18bf4a22329fc6cb8aa499b3336455c4935939224d2785cf811e163eb22d8c7030b614436a929326a20f1384073911b21c54406949840ea1f32f0c60250f790d243ac8784cad8a6221a487b89d1219e32b287bcb0f20fe2c1a878d0f115d543d62348aeea1cb439457c50f3aa5614c2878d25f15a143965748a5b15a143865168a21207e287286eca212b3628721b6c36d0d9e0d72858d2270cd642c220ac32f2a4902be0578414a19b1c648cc50c38cfa3e92860c7012355285e1aa95528e27285c0bd8712a16305bc2b04bc980ce1fa2446c46907ad10562248667082916c65e482908b5f2f3c32d85b10b5e22348fe50ab872a47ac27a917aa14f18ec9e1503988aa40e2852d313287142461ab8f76942f03ac50b5087887a55e2040c1c50101405e01d94f699b752840bc47138542405a227ccdb0e2510e62278438a10b122c28b466b8e8219aa6c9c1bb1b253ace2068eb2970703f45c147ff8eea1ffa24fc701093d0dd629483749b871c046e147a188ba1e82487c0af121d015e2628056834b066c0d2508388be1a342d6895503cd41a618a906892930c544a4507fa266460a83ac309210d230633388c1266d41a61a18949903a252406090eb09fe13f4866505d855245a2822c4ff09fa1af2821cee51f3a123c7d8503d82ba2f2c09f4bc9890a13b45e450398a36564a81bd003206e400c22a886b1036520a810c45d2a95407e0a58a7099cb033482e900a9093187c065884907f1226e9fc8342909f01a444d470d8cba45d2259c391088a139c07380ad243a3394427870d09650146028904ea00f401c55c46258c3a189459842db8e6e0b6a80cd43317210136026805120a14006914889884d3049c13447138e2640027e6cfcd18d516262c4823ca02f1bdc8cf501585724652807c45d00d208fc728500d8cb2112c5e24e1d8c36387213bc27904ed097e181825ea00f2a9c1f88a309b570dec6d54fe788e22454349899c9fa34adc8ad95029f9b2bb41f88c6082af055c861953296eb2dd45484fb9978620746824e358442089c71a4fb3962e199c56b4a9b80ce01ac54d4a3fa76a28fa731ce631f650ac604a92d884f70ac403e411784f6045a7b0c40b08fd0dce01783729a8308447b044399a82352c6b084391ae53ece7e88e65075a3f2a22cd1890d864042227c459089d34de1b183651a6d3e4e00b90e49ec3022c89f4f55842e02249064f079e0e3cb202cc1bd0afe01649ce4f0580aa04f4a554a45823229122cfcefd1c9606b47c4405b9e0a392a02cc59f26da016c02c4f3bab1e36c20fdc20103f53c167828f869e6f086c7984f33874611fa798c0911f9122de02688b69e0f3c1c77e405980b2401a786c29914d1181e30386709ccf3bd485249a588ba2692717ce2f230e) (ReplayFast.packedGroup 6 0x1edc9f785b70d8a1b8c865941b126624bc5ce832f235e03f40508685056e06348238b828d0b24bc499822b17521b1c5a586851792112422a8bad174e43445d245b784564b9c5d4418797421b1c270810304562ea429582c90e6e0c245d784ed0ff22ec4a0d851d226a432c0c386f30d8a0a548b885b68ff308ac24e8ba8888727fc520422b8d8e08ac0a084428c2f20ec812422b948208ac363861717422e7426a85190a620ece43a882706d70c3c881422b84560daa06cc4d501b10dae52086c709aa146429888750f6e209c43687c7107a21ac86b886921d6185c5d08931125a2e7c39b93eb06121d8c5d7902f0ec212b437d86f90ff22e4450a8661175a20e45d180d9997601a422d8065224e029405483b301b20daa41cd09b0d8a43ec3b48bb08ff32d2c8b8834484571b1c26a85190a6221d441388690ff2185c41c832f01fa46bc0508a21148228ac1ca8ba117220c4c1a282952ae61c0c27a82912b2a05ec11582e8945746bc05086c709aa146429888750f6e32ec5d14a21974e46bc05086c709aa1464298886921d6212c30b8ba119622e4241cc6c70a56053c30bc48d067a185a221c4d50a3214c422188688d8f2eacab486c7175e2eacab58bab0eea2eb441c8bab15960c54510900b0fae23540a38b90944349b441c4a1b8e5e282241cc83917551b1e3638baa93ff05045614839828a2b0a086c8390f8604324f3c7d30fae214446a8cb0934b0b2419d490d8d8a1d245de4909a3a222ee80d8766912b0a9c2ed47fb8892138467e90c88a7f112418980af09fa13ec29f84ad24011bb6a5886c521391b1e0a58145029a2e843638acb14360a9c80c46c7aad2052c5c8957514811a165e98b4a8b6f1cac9c98b4a8b6b0ef41e484d08b5f057494744ef89de3e847d4867f1f5513be27786830d023eba277d0c31f4510a629c842889b3252457d44b7962a01c468b444395862f0c5c8443d89de22ea135c1f712a508c657d8c49229e29ca0f9c1f3136d07d621e90870cb22264342418f8db620020b6d17b086903b6289850f254e462206ec0dd0eda05340a1816d03ea30cc0b681f51682052406e80ed031e16d43b88d82831f037455a80e724ca1f4c3fd873d06561dc4174818f1b0507d60b68afb02da07d45d986c683eb0cf409884d882db05b40a480dd067a1dc404e8e19149a2bdc37a940304d6307a0b6c0dd0ee201c4076816d065607d20b6c07102da07d657c84df21ee120a0b6c0dd01da24d4038844304620d5419e873d28ce0b9c17481f502da12dc04e8b30896f137c241887510de1edc44e8ad10cb6420a0b6c16f02da12da221c34f0b5e2bdc06e83550ee20524a28844318620ca48484443a8a21bd42218a3d04d62d5a221c6f506aa16dc52c8443212116be0a4807101ba1dc457c8ad1143e225455d40ef89de1e7c97c9457268903b60a680ed01de16bc0a18b068b5f050c07680ef029203745108b050dea2424486874504022b4c3b88c471ff6117c434886f21d622745e885af0a364392076c14d01de037407681430ee21bb45a28b4115ca138411a46ed828603bc57b80dd01de050c3b88af901de03b40a184e715a208d6376848281db03bc0a480dd028628bc51584df0ee228b407690e081df03bc4d28149046a053466a4235829a29f437a80e7046903be4f389a50292053406e80ef156a30cc37e901d0ee214248ef8d8293cf269437b80ef029a08d606e83f10ee202746b08c1f046a40724d2c14900e2269453f8bb3198a400c43480c121022fd24d2c071067a04c48a784d8920b13f46ff490189ce417244acffb10de227443687ef08be549c5e482271491210e23088948b6b16d467f45bd8b7a2ed2150c9e7108509aea5382358a122c0206ec14d01ba050c57e826b0eee08d2135c26b0286037457b426b8542037404e826b11af050c57c426b82862b44270851d0a6221bc44e814304d62bc2150c0dd02860a840a48a2a8543037404e8143029228b45138a1d0cb609ac44c88a121d6441490584a725fd08d611a814315f6037606e82a1193d210e4d28d4b08a23582406c09928111e4e04c94d28d974a246ea40dd8d961ddc150809d17c62f0c44c80dc8d970a8411a8c9c854308d415086cb09c220344218bb30f262a2c559851b0eee359a43dc32128c5210e3bb80c9108614ec5f448439ace4c64611480d901a340c93a851b013a35a2406c0c91ad214ec61b46cb85421b2c46b880d24ea1e4a406c51b02922a9a3c9ccf50a763012365c0c90292297c29d8aa685431b2c28e823510f6438c43482a124ea2f0c5eb42a18a3a438c43482a10eee2f0c5f2851d21c621a45e1835501920b24435881b0e060974100833d08be1e4c5f08bdd0c36210a3c9c51d21c621a45e1872f10d6435c073893b127e2f7430d8e1d0e9a0bd43628815102e20343c98b4d055642641578bda8f27019c5e49107014e028c06d80d90f2521ee28e833d10f649d40988bd70a76052454248d98156117c46c913c90f71b2c3bb814901922a8c5f888691786292a365c8d7046a1b1e5f3853b190913660a48a5d0a762a9211ac235193e08d40a1807115f908d611a8143013a2bdc0a1870b0dea1cbc0a48e19294e38e211ac071046a1c2c0a1914122862baa11ac071013a050c100833d293208d426c8af108aa0b2426f94e510ea1edc43490eb0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28465d8c770942328415391668943002c1ca852717ca0d94634898b0e0613d426884890ac20c4c1a28de3052a0634120441b80162f941b28c69200a21d4413814114e255ec62387b710da1f1c41e886921d626344c4898b060a49541a282ef052a0a9c1518ca319422db43818737172e1d8c81784ad0df61be4329866101b231dc1ca90990bca16ac36c436380162f941b28c6913d60c4c1b18af9028229c42a5900510ea1edc413852b131655ec1a28c47052a0a9c1518ca116da1c0c3aa841b18b246bc8cb80a1049a32ec97e8c7706fe01e41ca930509ea43141e9441b97ca0d94634836315f20504538900510ea209cabd8c4706260d141538ca10e060a8c5b6829509aa146493387b710da1f1c41e886921d626344c48737172e0bbc3b1902f095a1bec37c8ca30cc2036436f909918ed106657c83411e7a31621b2c8d706430d0462c832118d249d44a3851b0a32320c64a8f2708b631da190c34118b20c841b28ca11ffe052453843658eda0d0462c936919450d06064834119050d8e802886906c32f0c5f2434982822be424e807119410d0629d8be48267002c0ae8bca803b050457b401598fa323c1f88af280171b1c1a48133003a00540058341130e372c48383f112ed0d06ad68133803a25344b1801502661b1442e82a709be468a099c00b06c2128204fc2a728650076005801d2469005600e89968017005419e8133003a002c3be40158266027c00a89e2813f027c00ac00b002a03742ad854d0266192448a90bc813f027c00e850313bd002e00a800b08d60514477409f802a027c1a08fe7002a1de44e74341813e0d041b289ce86830054005855b06c615543388bfe813f153409983ef0ab6027c32380150abe0074373800b06c20d944ee83410c3640c494394bb03b23ec21a0c01d13be274c4e584e313b9027e00a801d001611ac4ce8653013e1de44ef89d3139647fc42c8950813f106400ac01d02661dfc09980151259008e3878fb0802b037400a8023013e002c2328d3702862722099c341001604cc20d846b11dd106e1a0893482671a644a68341003a04cc490891312362444a35891c82671a644a6813313a626e49b089da826725341a08731026602740c3841b1382201e1768d0a883725344a3896282670d04099841a8e6310dc477413382661a644a69275137226fc29990e710d2194c47283a08d330d04403836489070d5c4a9436581ba42f21a0c483013a051424180dd003a002c1b2836312821cc40a083410f061a645088b5513f91cc668d872d129a00744ef89b913b6273c37a831f09be04cc9164341803a0d0468d872d129a1cc4099853110d243ac3fcc31323e11cc639889c0890742f40a2814306c2002c942801d0f05106e00e841b14210aee39b944a803b007415d898688530c4c4a18e4c85771dd415d401d90e225ac00e82bb11d2217427094e510d243ac43a87b70e5e250418984830ec5007615d800b003a11944ce86932b3d0076ad18977057600743b48a0c803b115442e87f9002a007415d88e900fe0d84478806906d239cc2148e4e91e30aec4b988e980160d8465b48e581422a2215dc2bb10bb1fe447242bb8576051449a4487874e39c215dc2bb131d120e3298a89014232ec4b942bb890e02744c382bb09b6120c43a87b708be033c4c3845f0576136c28c885d0ca643cc2d6848310ea1edc1b0805f218a129469b485d930e0aec26d848310ea1edc22f84a515110aee4c38487013a21c447484e1090621a442e82bb12ed217687580c106c24cbc4a689d3137e435448d95991a3626b439690e885770aecad18a0c85770aec270848310de227443a87b710d6435c22f88e906c2186c47887730d1616b43298a8901420334ab1885c91e3002c293836106ca4f7c362874d0e5a2792474c98f09ea25cc27684f510ba1fe400a801d00fe121c1b0806908ba02748268e7306d225da42ec9e91262281a243c55b0a9a2174324800b0a4e0d9424388e78eb2145a42ec85d10e2061c3fc800b217a2454acf8461125e253447888e905da239c4e089bb137e429480248e991d227744ed89cb126342947fd48f1802a007400590bd2b3e118403f852706c20d9424385170eae08fc72593fd13d201a4478492fa17a2454496c78110e3037400a8023013e050c403483b85e6224a299c1330a6520e610782e4900f002c49a846511dd1fe60a086c7900e24d202bc4eb0a5203f424294f5235e1c0c1a6921b208e015a325c87129c90e06413957a845700f4133838124dd061e0c3822b1585110e270806908b621844368863107a1f1c8fd92728457061c1158ba9090a1b1c295807108862ec43fc864b1742053c61493bf178e149c3428bb724ea251c28d845b17823c9c5df46858e7a100a325c6c700e2110c5d887f9067a04c4342444388861b1c098864b17491a165e0864b8a762e42221c6c70e8a061c1158ba90a560cf43c5814f0a0e4efca2683670d8a437ca0d80c9174a400c9dd8ffc830f061c0968442830f050c0c345b78c7a210a0c3cba1030e0a9c2db8ba10d8e2e4ca3945b78b6e2ec45d08187054e14a41158ba9090a1b1c42a830128e516de5d081870d8e45b48f14187830e2ebc1158ba90b6e2ec45cf86e1265e14a424290250e7a1da432545b784562ea42768ba10d8e138424287450e5e5394434887521d6) (ReplayFast.packedGroup 6 0x37440c34921840234a20bbc177030d04461008110923b08044a542678402099a48dc201221107de10081f6922b0804ac5455f8abe061a489c2012add100e1008402847b080411e4911840242b2483c2011a3d240e7008186912f080444b48558402215247ec201256523c6100905482eb08040ba48ef84024e32474c20120e51946100865091cb080447e48e1840247da46bc2012169231e10090649173080483042538402094a1b0c361030d18d631a8186842f085c0c3426584020992107c20f030d084e1098186842b08540c342118422061a04cc099030d082e1058186841b08340c34095812a061a0b9c20102e508e610082388c6318c40c342338466061a326c2010c99193e100864e83fb08040fe46438c86061a0b7c16f030d18ee31d81868c930804324489f8402227a322c645030d22d68bf9442915f08040fb8f4a914b168c1a5409d813a061a438c0011bbe080c6d9485d87ae11bc3c1485996d62dbc0388aba8f27081c7a6470f8f263ea2011c0230e1e081c7c78dcf1ee91c3e7ac8f490e1e3d4a3c9c2071ea51d561038f5680071f040014713820e06a49c8806e8d9713745334327864e1c4a005c00b0d9503b600580ec8b5f002c2d7473180161e4a373c00b21611b6600592fc8d8f002c8864699801640f2325c00b1b550ac600582b088b3002c22c46478016399a31fc00b1de918be0058ef28c4b002c45c452f801614ba2e7c00b1aa105de00581768b73002c88c4561801625ea2afc00b244d03ee00580fa8993002c264435f80160d7a2aec00b0c5d156e00595468ab3002c897455580164caa2a6c00b21a1140e0058b9a89c7002c45744a180161d5220dc00b25c51066005926a882b002c8c443fd80161b621c0c00b11490dc6005904686cb002c8244361801640421a5c00b0ac1009e005802680473ea40118f7c8683153ca8c432d840e3d3a195c4f90e550c866f288c71b510c761b88e6082fb18940be428d89da4edca0483bd069909ee6dd8dbd0a2d05f65a3861f1669057e0be815f087e11246b0417d8896115c22f8d5682bf35cc22a8d58821b18fc0c34021821a259c010817d12be057c481812724ea1e2c28c899912fa1274038899282bf05f44af83090042050447084e102be192c13d899882bf0504470815f054e264a13dc02102fa257c1848345104a54c48828993200a12744be417d804205f448180c912ea008429d893c847f2524a81417d82fa2664010814111c21cbc27094e510d243ac874841512b1057e0a088e102b6057c14a829912b203f4a2f41ff82fa257a010c10d12ce260c0a289030042264ca1181fe80430514481855d0042155c3ba8057047e0ff4470827b0ed626645dc94c912f2257c9d585150ce233da13dc3fd11c21dd402b8437177225e4233896f00d252fc49e423f92b20514481916103fd086610c8953030d07fe0a588e082fb1cf49d5410d927a050c08680dd030e0574010801b120602e405581ff069605f474c81eb12bd07fe0ae92eb03d60c7474e417d8602015c2ae815b0aae057c195867112b2196c0ff410d8ee2266406e81870042057c00d893d021a257c975832b065a256448180b9015608fc0be892706aa08dc2dc8ea4847f05740ac815b1d1a3a441018e84821b03740c3893d02ba0564009815b00360bc40f58f291df23d2c11b892702fa06740cf89591eb609ec720405780ae08fc57c405780ae326c80f828d18d20c84081810d00ae326c0a58a7117ca532c5e180ab020e1eb4063410d860229c4634805719360d04651876b021a32821a0c74514e231a43be83410e5e2f94073912718ee009468794a7191a2db425385e507010d061b087c28643015c64d814b14e20d0465194d518b20c54190872f01ce0cf43be83650e3e0d145f28bc301560094a5387ad0f8632342538381020e031a1c0c0571936449c08594d718ed0d9602b8c9b0a6e0d0419e877d062a328c1909503030e1cbc0a58a7100160c844c5834514120a541518c4716da1c0c40093210e56173c297434180ae326c0a58a710ed6508c650432180ae326c190828d18d205146c68af88643207406080571936051457c832114e2402c0558be48643015c0a58c9a851b015c0a68c9a847f015c0a28c9a80af0d946348be50626015c1c0834480af0d04538836518d226344c4823f00ae31642fa8ca3192a0a9c24e8ca080af002c1908af906ca31a45f2834114e20d8c62380fd06260a346468527047e32544c5832f07020d1414a82a70546093c6508b6d09da4edc02b818d221e22d4859438197ca0d946348313047e325440e88252a6243ac8828ca12b021274651436389c255ec5098a0886930e0443a4341847e32545f2836518d2050457c834118b2442c1a48ca2851b2f941b2853f18d108fe20d800b06ca31a420c814114e2401443a87b717ca209cabd8c47051a46bc0508cbb18ee0e5419780fd0a520d8c2ac85510a92262c1898345054e14bc650823f0e0613d4684428d97ca0d946348419028229c48028875104e55ec623836307ce14a42ac886921d631641829255068a0bbc14a8ca30e76421428b8259097e0a3439b813d28a510668028869018210645f2436386c6106e6468be50a3202ba1b1d00510d203045f28419200a0d8c43a87b7104e2f941b28c69028229c4abd8c4701fa106c62c832f235e)) (q (ReplayFast.packedGroup 6 0x9243bc8279040a0a2c05f872f0dea0c74179809f088a3aec7c3840f0d4e01a478981cb01c1027e514809f15b90c762858fb311b62c5a145c3a30e5e1bd49e4850b0966529c2014205872212bc9e484af084e0e443bc8205063a0c8a102c4af084e09e41c8814b049202fc2f1820508e6103c1458f2715bd12be21382790722052c1248779017e142c25784c1162512be13c814b04921de425784c18bc60812257c6f50e5e12cca538c06884f1de4179839102962bb45ec872f0dea172480e94a70a0e12bc5ba439188e2052c1248779017e1dd46d28391013a09e426085e3040a0bcc6908a95163a109c60942058cf63a6c75e8ea70d361a9c7608ebf0c46081474381cb036e140c6e08e908a0738841038e1e87230e44281854385e60272281cda5017e3aec2228c2b1f722ce21c8cd21163a304c39783908983343460c8b2705e63ee2259ca5115222a3439786f5141d109e39780e70049100e2018ad6884b390c9d6440fa0763fc450e405d80ba009a201cc0b0966301a124c53704910e2e0d09512849302748338249013a025c0a6876f0a4a0e2c24293ed213a100c759840f0e821302207c6bb0c1a140a1c5c249010602740a2814d0eea1dbc1c58639084e150c2f3840f084a396c7dd8b7d0d9a41622a1c7750ede1baa281c2390431109e0a68775058d0e2e124809d013605140a687750ede0e2c1638426898308e40fd8218884f1bac2f3840f084e0bcc2128b6126821a9c34f8f0a884f020c7da8e5b1f7634fc7734249813a11c40a68525049110963758424881f31b457e8b7114ea458c65242499e4e13042078503047214942388427118e0922281c52508e23c9c260809d0d562e24124c249043110ae6d982099bbe08246f7440f813a14942388f270982144420788c70a0610ac0008e07040a36da281c09d029a08e412444c1871a1a7c1e984bf084f0f5c1e991a1099622da212c2f3084a4d0478744258e8a0bcc10493411f8909e6238815d0a4a225c880808b007e07ec2a4889f029a12d42458485004e0e2c12486ab228a08e2124c525011611c444b9101007e092444f84b5028a02fc0fd85490eea12141c584bf0982130c0a6814b0aa2235c94986b1150244545c485ab0bce0b1c4a88d9e83bb225c48e8431097e25020c9c6952609023e29b846b0a4a064c0478249013a057428185110c1e109c0a289f3296650b405c80531256175c94986b10cee10942d68cab184a1dbc3ba814b067a4a9c0ee85af0a8615ec0a582c7106223aa0eec5ed04f2077233bc46b09e24fdc8ce835f0d7242722ebc1930a4a11ac04782490419140e2358193011e0514aa2869b0a4a11ac0c9808f049202740a294b71956309467b809d0eea11ac34a942b03c238dc274c2dd084b13a440642dd8a5650ac0a587f1249239442eb8e53074e393a124c897113e12fc48e419388d6064c44b88d70861064e1069293032611ac04e877507360e54265876f02ba109434a84310a2a183c4f982490132150c6e494a304a21bac361424983261094235869508620e740a589f30eea13340a2815d0132372415882dd049a3644124442588d60e7425f84cd0d62109429285170a06022c33b450382ba026417182b083271dbc235904f085e10cc329866d0a6e1a6c34a814b028a1dd40c9833d0626140c2f389b88a0711ac0a5877513e60fa4901833d02ba09e447b8503195634c497294550d72002a281c0990a0523de04c87750dd611ac0a5877513e60fa4901833d02ba09e4281c15d195651548f388f70e622004281824d056109e6288852505861cc42688279224126e68699167103a43aca0787630e5e2d220c9c52b029626b40c98be70dda2b420c9c52b135a2f9c19e82a703260edc6118cf918fd064e573819315bd26b67148a1c8ffb1ff47d14951818a505a475ca3516de2d941db8aba9063066c2f380831f0239245fc93411cea2a6a2d5ce550b5638aa3fec2091e051fc64188b7b07e228fa2ebcabf16fe508c51b45cb87c618e42aa45ab8412392a160c39b0581150e2af834b0bae1ac2160c5cb0b55092606e82c111d63dda123c58512a107c606e8c14800f1fc43fe82470492001c2a181f0933b022402a8026933337ac6f68516883f073ca85432b8e060caa1f6c41f07d924be1d1810308c624bc028c051132f00dc03f4051809601424c9cf7b0cfa3dfa4c7d4b3017e0fa4aa68f92931b0af4195498b8a8206b477d464f8f12160c327498989da0e04887498788964004806498389c22aba1c1c4490cce0e0a4bed591224525ee5e1886892f30cac530497781ae009a4bac309094525ce050903892df13542708a6c92d72dc41518a7492cf1cf417441fd8c1607f24b1c5850c911e4e7c187931f29257e7d88fa70d063eb24acc5b9069925462bf86b0929b543c207494b8ad20e9c2c89550928f13b469c46ff8dfe1c0441cc41506c21d72100c4f90656232c91841f9840207e2342c2010d090d0610083408457080411541879072061a0f9c1f3030d25061008ed884d7080413545af8b5e061a398c731030d20364068186927b429c0c346e78dce061a49ad467030d1b1e363818681bb03740c349338402487a2c4c2010b1124c61009356925f080480742b18562061a22cc459030d24b610093b28f6308043d8466b8cd6061a312c625030d14be2978186924f) (ReplayFast.packedGroup 6 0xa7c2d688cb0972413421941898a5604b419e86e117c2401428c887524ea1edc5eb80c9029e2f7407a84f9057211544aa812082a301c45f3410986922d9a074c637190d02ce18a899e80db24dc24284eb2876368c382864b06be0b62004c103067a066c1518345103a208441290eb0f8e441403684a9096203ac3b084fd0a6200240598d19029e46bc62240b38e6e315a004c2a3068a207487588210f8e01b42588863001224042134009884e0a8c1a2881d21d620843f7805f0f8e042440f881b00da12a425880eb01d21d8427e842507461ccc3b285f92386208c3d985c50336040c8e38bd10cae106c06d846b092206c43688151115200243e087ab031202cc0d98681019906c62ba8567036905463688459115206c40a8854488d717e41ad846b0d0219f42b4845903620544927922e88d70d6c0da81b30aee11663f68188884b066c081808280db017c151819b216e043c03684a70eca470c22c8425084f001c02b442589c2136c081805708d6194c23884270cce1092238d15d2922446c01d8cb71af911ae6a68d4f093a351a22cc4a70eca470c26d8103238e2f4420d84e109b61092213cd6b1aee12746ba4425986630bc24e8c348837194c041841b01060514213876b167a109459c442781062cfc59d8425a5125244814441b878e119c9f68145166d103e0738315068a452c40e88210a1243ac3e394e10ec1100e340894a87e708cc49e439d8a4e42aa1c8d32304310c8e010841a863b00d4a8042dd82b62672168c6310cd50b0e01e8f54838b071452242c18e8a1892158ce13120509fe22b8848848f026415841378c86116204fd5250a5d023e05886671211009633682c0800f001c0478775063a14ac04f83f1191e1dd4295831d013e0fc45f38775028a001c047852b063a027c1f88da5062a009439781e91181027e1618025000e023c0a2831d15e6243c5684025800e023c3ba876f028a0c74028852b0296401c0128b4916762b9c37a83131bad009618a83f101ce390c6bd8c3710b612b413c40078eea051404f8afb013e1dd43b78ca5026e027c3ba8323000e0ba4180831d0e5e02ac0a58a7301ce009464782d118f241642288ce4826f027c3ba8be6813f051418e852b07e22b440a5852b063a0fc43ba876f028a39aca198afc800f1dd43b78323028a0c74028852b0e5a14543a0873f0722001c04f846b04fe4cb40a58d9123e223544139179026e2d3ca1692170aaa091c7e8855f043215fc37384e8848f539c803413780a21dd43b7831d064605143968007013e11ac0a5852b1b2247c446a882722f2233486b8515265a09fc1c8873f086210bc32986930d2a0e7410c8997284e04dc95b8895200d04de0ac846b028a014437382dc813f1dbc0a2852b063a001c1f8814b1b222b4409b809f167504de37a8dd70639001e0a585390a6e1dd43b78323028a0c746c88391048e1cb405f8da507e61cfc3a082c9067a19ec7558ea91d32114421f82df067204dc5018aa91a863a8c12e8ea506be001c1518ead1102170a1f9cfd11d5610fc6bd42478eea1dbc19181450a56014418e8d9107221cfc3a085150e5a09fc99683f30862194c349876304322334468815921ae1ecc2aa8247256e401c4278d5487e74cb45a7942d0aaa24cc123c33d0abe08640b782470ca6179c2ed4391828a364429b814b0e5a1dd43b78145063a0144295839107e247c446a882722f20d14153900714323f4411943918d5e052c34d86a70eea051418e839107e6145467b808908610fce05f8da51d863ae47628e9d087e081c5548c2b07e62ce21c8c6af02961a6c28a872d0eea1dbc0a2831d012210c409b8da5072235ec5548c2b16723f441f9d4cb04660a8c5c543918d5e052c34d86a70eea051418e80510a5610fc75d8eb51d9a3a7c76782070cce08cc4d682a316b504de19e83390e5a0a544e18345071e2074060884b21d61d842588da5026e2dcc59c4323828a052c18e87750646316c1c887750ede0c740a583232752342a1c8c31d02960b0c191c52b07e2287c153941f0a560fc4575431d82960514028832318fe1dbc3ba839116662cd451382a7252e0c4c18e439180a20c8c63f876f0eea0c54642914d252e321a191c77500a205140a58af1190a1bb4534431d8a5626b46108c2315b633e43768c7e85a30144096808f04fe0fa418e942b2966457434d84f10ca6017c2958775062a0e540a582d1278e26b43e180e7216e2f9a168c12d067a434c1688337293d0c7613f8511072a24dc02886ab0d3e1a5410c915d295652dc0ac803d00a619da13fc39508d610bc216869504fd0b4628a85110a4a0bac1749485089d0b0e3ba814515f50a2e4f88e2a849300046ef82071bdd064e16682d11ee501460a280508187093416140518186052c02840e18d3633da028c47107c60144218869b0d26408c04e88d72a1e254a028c08908e2038402883e32a8a50b45a783f30d361a4c34a899d2046092404e950f03c1038623884f1205a0e540c994b707b5030e061876f01c20a2c3bc8c148517030c3b780e1040a1dd40a68b1f1a66348c37a82798652199c45d876481871dbc3ba80e1040a052c0618ab9169230dc6bd80e713ce4992061c20504f22fa437a83130cce030c52188d3054e431c3b38a3084f330b459d9575155508162128f2a81c302741c884710296))) (q (q (ReplayFast.packedGroup 6 0x171c3628e3a831b001c13c8c9f0e5e002457b83150146023c645809d19022f0c42b881d2216315c0bf8129188a1c0c5b58ccb14de13e40bb80f50d8a135c63a812b8bbe333c2c382d88253028c003800915ee05fc5da87d711aa4fbc3b48c9e80c70c54867881d052d002600380a306260504537817f004209e464f872f1412311407e870300c646bc197800916d60adc127818d232e1acc126809f1fa20bcc6408ccd1916026c36c409f813e05bc0d9400982fe001c0a08a6f0e5e2824622870301fa0c4c096833d0546281403380090e520bcc2148d8f013a322c3578c8120be39bc2288c7480c7001c13c8c9f0e5e028c189814114de315c1778d050a02281440e881f0cc2199487590d723861be4031817f000e2dac2f082ef0e1626144c0867b013a08cc6408f89204e159c8f04063800e09e464f80a30626315c1778d05103a43ac8e186f9028229bc3978a09188a05fc5028b6b056e207c86b88110a0219943308653199a322c3818529130a260419e8fd103d641140fb86bd19020b5c3a887530ffe2444094812b095609142b681dd00c6250c0d882d484f31da40bfc007193a1bd413c814114de0a9c0518a4302fe322a13cc007193a1bd457b82ed191602b413c80a282ff001c176814102fe29ba176c007193a2bdc89c809d2792201c64f87d518ad05fe0038c9d054e22cc00382ed15ee327427382a70dea19ec16480a3062605fca198e45188a327c36291af065e409449380b50222259a176c103067a531a104c2191be20822159c09325ba086211fcccb014507de17681eb115d06d65348a6b287a29820d8c04b132d054617982ed18b9031e27084df14e502ce18280a2814f0a6489d40a380ca03745ec80a317c6029c04e8bdd0166008404c80950206053c07d8ff710ea209c27084550a36564c050813f235e0c048818bd4814f008403280dd013202540518be3013a2f740598103029e03ec7fb88750f6e209c43687c709c2115428d8bd917ae213cac980cf17b60284033813f169a0c040d88345223e0a9c5ea8be710060542051c0a3014e2f7403280dd0a56051456883f117ce2f643ba916117aa1c0c3b58be900ae2ee45ef84570c36148c6c884f3004202643988539018e213c0678bdb00be50eca2e40c78f5a21f43d740a7813a01960538ad1028a0192053c0a717b2053403240a780ca029c5eb80c705e62fa439e833d0a5607dc00380571c222ee45ef818922aa08fc5ee418990e24a7c12440c7867a0194003924300ae38443298ddb283a115c22e8bdd260a2f6a053c2ed1b32028e0a58a4a80cb2f8c0328bd901462b440c4880717ad028e5f180a30282292c0538bdd036a031c5f086c521722f6c14fd0a510c1029e0328141149613845ec80a317ae0bb428d926706020c0c0538bd4847f1dac1f88be683ef07dc14f8be3047e028c0648ad0853f08fc0a680511c221494104d293011607ec44f8549041208f46d9423f97ba07dc0518ad103122f8c292823f00ae187c0a68e112526022c6f7889e847f07dc0518ad103122f8c11f814d17b108fe0fb80a315a206240038be2831301940c440a3814605145f140a380ca0504525823f17ba400c6bc88750142209c8d780a317a908fe0a08a4b00ca138411f8057053e2f7c224853510ea209c3db80a317aa12948d7429f80ca2f64010855d0faa156c23291a92a1e2fa45ed85cb05e6116c04b81fb1e2508fe032845f1ff621a443a88270f6e028c5ea91af014232ec51d8bdb19a22f7a0d9c2330abe086404c869881670194525814117b22b4480180b3074221a20a8c0c717ba3fdc43590d710d243ac060851b00ca2f6481390d517d22b4407e815117c2223c0d8830116aa04fa0d8c0651fee21d44138bd90f6e1154988834482a303f40328bd9090a4544184873717ce1d8c381876920be376a063c151018e2f6a0a8c06508b62184034886910ea030441387b7013a06c406680a315a202845ea8151235e2f5a063c09d018e3c9c5f040c780ca401443588750b8a209c04b835d01460d9c5ea809b00424014434887501821edc0d88ad1036a46bc19781b3082202845f3824d0196031c27a8a7b086e4af20dad00510ea209c5eb809d02a301945ec8309171d02ce52581510166141c801886b1036115428d81b506ce0fda0dac12717ae141c801886b0b8a206c22a851b015a2f7c9df8be12372293c5ed83fb0d8a184c8128be92456186c65b805682a3400c435881b127e24ec0598507024606d40198ffc816701945ec900310d2030428d900917aa49d43c58bd717d202cc0a841b597761ee20d9c06517b20a9c27081b317ba06d4436886324e506d6802886122562f820d9c06517b20a9c28d84550dea4a520d8c06517b2062486a8bd6814f138407e8973027d028e1b58bd880cb01940a18ad080cb01943bb815080cb015c0388be701ba06c45ea82b300ca1db45f440658e06117c49f893b0a3a18743978bf110d621b443790d70f8e22743a68753178a1a3c362890d0cae19542d68567065613b427a8a4b17c22f6c07386c912fa449c03280a3014e51120d8d14f0f3506265ec807117ce06245ea830d0362540c5f4849d15922f820d8c94917b106260598315047e2fa2059c73d031230a45ef8949062a1d743b4861300ae117c059834510d221bc14a83a1278e227405086530d1e) (ReplayFast.packedGroup 6 0x50496b93b7128604a4147954f20d608cc6ca8019003e34d40f18f27132d04a6242900301fa050429488ab02523c9c2708a6884f314fc64882ef18a5091629f8c88847f0a5407e813f0d664b520eec109016a06c4003814112d61c0c14a80fd0a52028c0ee8a351ade2d9c177887516be1edc19791af052216c4050887f1976370c27a8b6283bb028c0a0896b0a3a1c0c14a80fd0a520a8c6b782ef14c60cbc8d782910b62028443f88371b8613d453341b5867e3e4205ac769016a06c40a0800705aa08fc64740b5836a06c414a81410212001c33d802101460c4c122886910da21d4875883d0f6e07741d184dd08b61da46e3819b004a0abc160875d05b202d413c873727d62e5c3b189951322416425686f90df619841da4279828209e416740b585a202d216cc1b102821da46e3824510ea1edc0038109052a14a40108b8f059e0a9c531832f016a215424292ca859f29cc62d922119750b06051831300421cb439e84150ff20fcc5c78c5a855f06c40a08dc702120a54010810d0c5a2e3c05a8c5b04f30a9c53141dd8ed204240a080a306260a540108e5d1b8e178c234893703ba02d462d8737278a1d8c0868233272d02d601280fd065e46bc84f8967049e02dc05a824d03f6027a0eec1090282028c18982950a5200843fc82a727d6503c39988e311be298c329832f12ce093c0ee82c0848b06c408480fd0282001c0108861200a1da472e806d192e0a9c53641b58362042407e8141000e008440e882521d6441443090050ed2031c72e853109fa06d403680a30ff2325a0dac0c70a6a11240da823f854e29aa0dac0c7268e323a0d9c769190906c600381b1014606cc0da8313068a2094a989105200621848028c8503ef31e42db8c96836b001c0d9833d13c106ce00381090362028c07e80210ed20c4c1a2881d104a43ac8828861200a560463d806d193106c60a08007014606c4535831309c20d144129531220a323ca728769192106c6051853f000d05fe19e89e1000d04a643090050a6a112463e8c891e4e31c2084c17f021204a4624833d000e54c41a2844f0282457a094c129000e04240d8830f036654c426c41b3867a20ec1878345171e0a6c2278c5b15f632945648c29192e323c24293bf0a4e1a120d8c33d000e04240a0844f018e063e187818e8253028c0038109025231241899531068a0274a028c3f028214ec574412981460cf40038109061604a40a0844f018e063e1a2881d104a43ac882853109fa43a2094c0071b7e2bec29d809d190904260d880070ed20424094818f187e115462581b31886401443a882710da20f443490eb09aa07dc05183131786470c5748345095a050414a8a6121fa332c61e8b5d09ea177c16c82330dde48e4a2a41b1800e04a4176418f800e1da408481291886401443a8827189609e404e4129800e0424094818f028206c426e84d515ea31cc61480630bbe11bc64489af16d106c60038769021208fa0c7c129000e1da4084948f12de14c443a8827013a063c0d8830f2a0504a600387690212523c0da896f025106d60a080070ed20b3c1a4830c82131da40038305048a0abc79392ef25ce1b6c295833d251212140fb8021029e14a41af81b3012a03ec860834b126e028c08481b486bf29d42708128855f001c3b484ed060a091424681f712ae256c6258a610a3a2d9c2fa886b1872206c003802109363c9c1b38c3f293a3ff462083df08d224dc2aa4245848a30f414f8a60848b091463d8a75053203ac15743058ed20c140a08007061a0c544a483491896540c04e87d0869346ec86788692006218463780c9189d0c365748afd15de0c3c46e4305828207dc0038769004253e418282cf15d230a462043058bbe13b4293839508d2436449b811312b10b3e00392ef02820b3c6438d9715f90b3e187800727de234c46a9105104e34ac801829718fa171c5b241f783ee1b8c9734245861e1bf496492990d9507de003876903ee12a425384d512de32640a0872f15ea407405141f78ed2001ca47853110d621d486b8827048a07dc36282cf0252001c621809d187e0c6c61e8cb705db310416ac53f01450b3e0c781b105e626a2122c769000e523c2988875104e0b3c1b38769000e523c2988875104e21ac2e2881b05aa310c625824506b90b5e5e180a2848b02740038c3f08aa0d9c1fc874904890b56003823fa91e04a62988875104e21a48758129158e4fbc0a08afc83ef1da4003948f0a6207dc43a882710da1f1c43490eb0ba6163416a816f047e312cab08b70847f4fbc5ae872f047e2ba418a91c3205e0d143798d53052a25e211fcb5d028208fc53042d58ed221d44138007059f063c0d8827985e6091668280a28363312c0d8829915fa050453a41f790d6206c43490eb000e184c31c863b0366312c64390e908aa493a0d9d03705e6224c61f41b193de312a0c7c2cf068a0c3c625418d811607ea0bfc313014504a618792c9220629d2004c6e32899001e003812900122bdc0bf8769193e0bcc7dc80a28253001c0048af7062a05fc01080a3025231143818279193e1cbc88590d31786023c62b8295103a322c168818d090a13b40c78ac5069600946d18b6b01ea332c537418d800e09e464f872f00122bdc18a80a3011e322c04e8c811786215c8698295025231140bf833d192606340a785e10656)) (q (ReplayFast.packedGroup 6 0x9406e8105043104261ab8024802322240b98011211d041683380e10292001e012806d016a0b943b8801f01ba001c174873f11c903861a7802481b3383c7c140c7a63606bc71540b5804a0d3c05a929f018e018400f92b0818f02d4036802501ba1a9c77f40b5804a037403680b5003e018495883570f2502d6030801f067501465b58abb16ba4bcc5b7400780c2007c0128777000e2ba457b8a1f15f62bf4028919b15de3c9c57a4007804a0d5400f8007026231145378c9d064e327a036c02501ba4a4c04581fb0a9208f41ab820880c3050c012401f804a050c04f80d900da018400f80e114de039c0518c9d172a327a00fc0250292028c06c80c700da018400f897b29c901b6036809f15ed01b605a806d1576038450f80d905522bea070c149004902d601280e100da2aec01280d915f6221427094e510da1f1c05a8ace80db009404f8af700da03860a48a1e813f0534012406d89c203640368afb15ea028c01288850dea008428e94fb23c62ab4057886915d62bcc875854d24162bc4114903880db028c012823701b22bec802886d0f8e218c43590d710d243ac28c848d0dea13840cd80dd01c202bc579806d013e042c3b8829f01b6123c57e86eb15de1c4490588ff08d2100c7d340e1804a45f4442409f804a037402f806900ce2bbc55d85e3111a08dc1aa950f03cd01b60728af30042027c0368af4813f2bec04f810521b6018457e40d98eee009205ac0e701ca00940a1802115f6027c57a80b515e601b614f806d15dd02d601280e7028602d428d844315e23c9c577409f81ce027a05ac0af0145027e28c848d004a050c57d84e1261221b4431927317f201863b8802480a3040c8f28230804b001c05a8aed0a5201840288c67004a028c010876918da1f3c28e870301fa02bc631809f18be13d42ef846921b232dc2da839d0076122c36c409f800e01446338061013e21d43db943914c9027e003805118ce018453284e1013e009205ac00700a2319c0308a6509c2009405180e724ca0304434809fa9ca1da46364061800e0504576806118c201440988c6680c3001c0a08aed000e0144633853b014501463ba8025800e00946338145000e009463380511f9900960038025187631ac295877f000e01c457680fd013e0c0409f80a109be018481c8c60813f1bd4003807115da14a426f80a312d225948f18c6d00c2318422a851b200651e420b948d25064aac4358c63189a1cb439987350cca206c2e2832f235e0ba484f80b7049a04cc04f8c6506da229c3ca8cd3103211a417c8fc6813f121442a809880c31bd4003807115da028c31e8061189a2ab45cb84fb0a3223444698c6510a244141c1886118c6210c62f4061800e050453280a30faa46bc63180a10cce1fea012c00718d600949798aec804b001c63586f704ba137c33d814114ca113c07591e518be009463084550a36400c45e88f91b724a54296886910d6159c3628061103641b46328481091e217c81a8392804b001c53291e518be03ac37b84df014619ec7938c650902146480287cb10d221b4033806110be218c24a86b7015e1b3c1c9401f95fa29d49488ca4800f007c0128007062a30a4051853b178621a443090050ed2027c0d981f7191d027e5e18869261213fc27e88b4803f027c00f8025000e028c29f8af3016a18f494283e308ca543c04b80e1041102d600f8025016a1da457d40b5800e007c5788455200621d43db80cf00be36444138345052a21ac40d80a30a7e2bcc0849179291a36bc55d8ffd01ea52bc2e38c00813f007c0128007021a028c6c8853f15e60274578900310d221d48758827068a1da457d8e6b0ff245e43968abb0eba171c06c4025803e009457e809f15e2028c00385431add027e00f802515fa1cbc003810902fe1c0c19e852b200640dc434887521d6209c04f80b5014636443b1865302521784095814f131a036636280d88257178427a928d22ba171c4c7412982121c0c0038abb1996287c27c80f502ee1b1409580d987de2bbc3e8831b15e902d69d1889a813f001c00f802505aa2bca012c007004a027c8018861200a321c63d8f271931027e16b8868804b0c540038a0b0145007e19e80070a5602d43bf80b503620a5408480fd0282001c010870303ba028c00f802501b20cbc8d79197049e093435980a1013e1b6498181290f5a1ecc875886f10c231ec1899580825304a41798d6e825329d465d8c7a81b304240ee80a30bc21c0c05a81b1052a050419e80070a5604a48d688cb1a76134ca47823f0a6221a4436887521d620f43e388270f6e036453a8c5d18f609e40348b9708b6472a06cd3e912c2298c4ae8c4f062644d439784b1095a1be437d87630cc20362094c01f014602d40a080070d8a04a44b7948f0a6221ac43a85c5104e08fc1ae8367196e09e4189824484f331742fb93c5013a321a122c00728d2540c627809d0636314211fcc99047e3152094c109003e028c05a80fd0282001c010848d00da04a426e886110ea1edca1c8a7514c608fe1899468825331ec533897112da17d4627401f821207740518703016a06c4294833d000e14ac11f8301065e09e41a18825220a401412284851a76007c4f982e10a2d007e003852b016a0cf40ee8109014606c4381823f06020cbc13c8343104a441480282451a7613b42f0829501fa) (q (ReplayFast.packedGroup 6 0xd5c11c8edb1dd607247af802b1f6e041c101415d823e5424001411f8006084c7c540819f16000c04082c30415020601a80031ebe0fcc0e481cb039a06dc7db8e691fae3ce4023821f01024d6c3f587a9023e3f3c1d6953d1dd5047ea8780028103084c00140358336000c0b88f8a800b08e410940039e2a001408f8003010239a4025819b1c0e38247748fd7034206ac01a8f38810306b40cf815c80073e2c0c28e69023e001478a82c301ba020410687d90fc63d7c43280031e721f947eb856b0b22414c11981ed0b821c2c3c18437283107b61d183ad1f9e102401f8387294611fa0c2c11f0d5e047c1ab81ed030a3f5a0f6c6ad134106167088f150ad600140c28fb706ae05943ec87c10482070479c8003044a1c747af418586ae07541658f151dd600c41ab82df023e06141d183cf1fae15ac2c887a282bb3e2c7eb87e51e71047e0ae8fd7023e39a400384031f1505767e9868105a1047e0028f1500be00b47c5811f03da1f940ae8f391f6e38bc0b18f15000a1f643e082251e6107b67e986531fae3f642b581ec82bb3e2c3558350823f3f4c7c5815d023e38240028e071281047e78a80050fca3ce40cf802d1ebe080c08f8fb703ae09ea101c21f26b61fac3d485fd008e01bc222845d04d9057678a802d1fa6194c7eb8fd90ad616440d683af0b7e1f6c4414005800a3e2a08fc1071dd502061a981671fae37147e7403581023eda002cebf1e2a381c70484171cd200dc0ae820d1ebe1fcc3fa90630f2200147e986af0406047c79c825b28b602047eb83c71f6e15ac7e781ab006a3fca101c19b0382080a08fce071c124d3c0ce81a11f6e047c7eb400582ba3afc1068f5f0fe61fdc43382210bfa105c73484131b623f5c152867b0cd200142cb8f38854b105c734815d041a3d7c75f87f30fee219c6d884031fad057632984171cd20d5c75f82390832066c0e081d91fa63f6479c82a50be617f40ae4419882e39a475f8f1511de08e47eb819b038215ac79c841b125a405c20c441b83363afc79c8f15081210667e780352365105e02f8ebf1e2a39a40628fd3082e08347af87f30fea418c1a98fd71b8a0c747e744179cd23afc1ab80c512223f4a208c2c920d5100e0ec83fb86ae09021fcc19b07e70d5c82942c386ae24420c2c1d5030909ee1ab823884074d3c79c415d906a3d7a095c48910e20574302834a802b21c428b4001800218cc09586350c0a18b498a8789002a38444384015897e17fc161813108f1000694f82030002051430085ff0c060fe43b5852b0c66005422582d08407080c31a40018c66180c31a85ff0c5a15240009251047a057c101c6030c0a180413d8ab1275e1e22000d29f07f618cc31686010c06152431a860507e60a84082827b040600021fdc6330c5a180430185490c6a18141f982a11c06145a1fcc9ed08610fce292852708ea10e411e93b087d71a7412042f993160be20d8c037011206c21dacf3b0fe50ec61ff83ec870313142d1838087433e1c5718f8c873f50546838344873b14e47974393a29a32121c8c14d029614ac1548345103a0e4c4e8839087272beca0f8aea8723298ca118c5a870712ec929436d81223b3a1b5c6050c910d7e277805686bb31341788c6c86930d247378fdd075a3f821a4c3491cda0ebc7ef43498752121a1a3c08b113d0cfe36e86e506950cf67a882071f0d0cee1038edc86572bec5598c5a8047086401e88fd2a1a008a05dc08901750c9e8a38f86832b3e3c7d882071eb105ce0ca817286432b342258056825304a494983570432022c06e831f885637c444f403980723b1a186c2b720dd0c16341867d1f850be672f931b1c590bb615c832a85c32e64607831f19c50b7e0ea823885b30d1c27f890485ab376428b42d1800e015a167c08b1172241c28b426f8cde13ba008c26f03720042160c3eb13c90abe01086db0dc625641cf834a85534fe47e6429f82b2057410c428fa9b6145a140c7fd1f0d023e194808e84f300f4499424f8e7a241a122c7570e8508fe25b8d12846f115406787b310de400a118c2ef189d08a60ee839083ef214420e41dd8c1617fc10c41b3a856556481441b18096009a0d7c1b7048106961ad803306e654a44154191890a0e32098c1310313121491c950f013905fe242838d049105de0de88e8826702540134131897e12d4098891f042654241ec4131a53e00f409881590a26144424484bf096a04cc1ec83d51afe178c2bf8419037a08f4107861102ee4b0c2118e7682ef025400f4133826212d4674813302b24a7c01e848b012a009ca4a94c10642144c3ae84851bde37dc64c413399560622098c159091612d404e803d20ce08f42bf949500c104ae94f92930253050c032410d9d8e2532085c1af0761031e340810c80cb03741ab806d000e0d540a6810b263a21344388db5069e0414063864d081627e40328efe821b3d5c0708f8c80cb015c22f8af706520192063c35701ba1db43ac864129de00dc50b80c710b104163c481051241042e4388db5021315e43c48915020b221c3ac908a81c3080c78440b585021c2204fc2df211501b61ab821880c3025c013405d8a9208f2028c5fb00ae115c5c04025916e01f200fc4c3097e122c02e4007813e018400f806d01c202d401282e5021204140a487770d3e0d54003805103220692082c10900da) (ReplayFast.packedGroup 6 0x543410c41a3834604d61eb80c88163018418c83350f2501ee03d80c8811f023c28480b1011e04d45e685050fa612b40fb422d87c608ae92880c8844b1a94731420b80c2304a101c09501321e740fcc0a10c5d029e0538ff883db0c4452341a7860e260a0a7c061029d063e223865f21da3fe20c0c061066505ee1518067081d0326051817b040607b40bd81810192299a0bdc1ed062606040d3818f028a31d4270836305a2196c0fc8295187a0cbc8d780fd0e063fec14880a110d205ec11741f9868a284c2ed418f85a207b418981a70cb6063c0a387631992142427e84a703f221d4298820a83f31f5c8c88aee831f234c863908115dd06060fc814518ea0604051818f03d72854168418197f607e40a08a8303d607b40a28c750626001c676845f03023fec32d886910de43ac44e87630d161cb4309875c83d707b40fc814518ea0504112822b06120d0c251881d104a2a74408910509c214c480184ff1a7a0b6c60d81eb013908ae11281ed03f2051463a8cf11ade2fea112cc4f03da0bbc63d41f9834e07b411281f9093a313ca6a8c7a83f307b40fc814b18ea0894834822b046233c49b08d488457052c63a81a70ed2015c1158ab319d508ae0d3876900ae07b40a58c7526c2439c32d8bfa844b07e40a58c75161a08ac5909005044a21a459290eb24be2b62115c1ed161a0c240a58c75034e1274a2693a31abe2ca2112c1ed0612052c63a81a709aa51a43b48b2883f32bbc0fc8c4e84371e640a341f983da53540d381f9041731d43b58c7a83f3018438a41a785a231e40d3814b03f22bbc0f68e5d03da50c4a118a5283f305140fc40df897e144470580df1bcd080e0a58a66830306040c7c14114cd0606101814518ea117c0f684e11ff621b443a87c7104e1edc10d81810416033c0838345031e0c241b74181828a31d47fd88750f6e209c22f81ed0d8a0604447879d019e028408386e922ad060610d8203028a31d40c08cef0dc233aa10dc14518ea086c8d780a10f39086e101814518ea3fec43a87b7104e21b43e3845f0416033c3ce8107014207b41a28301213e404c84a420b89c207b4362888f223e32fc3708cbc840705140d341fb815a499433394cc83db018462f40c998ea03240f6900510d243ac168814717b507b60f68c7a8193050463a8c730fa2032457741ed83da07e424e8c7283f3069c63c41ed98ea0504802886905ae2bba0d3c0610e16069a0eac31328e5073628a875c8267026409941bf80c238420dbc0610f0906be03081a7800e1e0a002c0051e59068e4fc931d075e0a2a0cfc1f9043106360308c66830b018461d41838626196c1a285db104a13f4417414d80c20afa0a4c1071dc1050e2468ee127fa034c7b8905b045a001c3b590c48253086401e80031e96021c0aa8e4b008a02840378ee127fa1e3ca9e87f51eea515c0dc88fd2a9e4dfa074c0610661037e048842e81bb001c3bd40618252018483380dc80c30d3c0304071823e3a9a032c08b00bb01740fd406180c20534032406181ba08f42a48061031a0b92030c00701ba099c94f90250292050c11e854b0a92151ca86950f029a00f41aa835702b21dec03082d100e24dec12b88e5003203a42c484c703060b8c96689eb253e099c3c9858909964094a86950f033e230c91e80a1227e032406f8184833f4a7c1338793204a543c23e905700be033c3d9886f227e06167fc80c917e228c20c1d155122609ba074c4f500fe555206fc8750f6e2bbc6608a1e80e3093438188cb21361acc25c94ab0ce2037c0134061829a40943bd835701ba10dc030937b11ca4b348aa866f06bd01861aa824d0e06232c35980610eee13d4150406580ca0374038818301d20d5ca87826704564ff4649418380e20524537814300e21db464e8c57286a2bda074cc5705e2327a038c143029203a43b682d1065601c45758a1f0303285405140e981ba03a41ab80652a1e4a7c133822b05a2187400182f120863152032c14306ae03740328e7d04d503a63a392d318ba13845d980e882bb057477041719caa081c71f415d86763b9208fceaf040e3a6206fc4ef206611f206cc40b0431005600a809d000e384404e8219080a1d6443880819b6a145a00ac09d09061d6400a406d88be0b4200ac06d002a14a4032401586ae101400a809c806b0c041728318805703647964005a62e3e22001cf8b06ae02047348005005600d479c8fb70346011c0018fdb170e3d7c1098f1501be3f5c08f8ebf01223f2410d8263030226c43f3411f9da203147e78dc51fa500160018fdb000a1a5c8494005810239a40028f1500063f6c5c38f5f006a3ce47eb802b01bf069c1a987d90f820eac4398f371d7d00160e480048103000c7ed869b00063f6c5c38f5f006a3ce470882131e2a020412081d903aa3f5c2ca856b01be3f24048853d1d7d037e7db8f150436098c9a881828103000c7ed819b0342090434b8fd6806b0d5c01a808100063f6c9ac8e690d3a06bc43c8ebf008a3c5406f8fd706a61f843d483eb037e3edc0cd8095013a02641d88eeb2a7a0e8c1d684771f9d020601a80031fb64d6473485a51fa6031475f87bf10fe06fc1198fb7013a05040a282f71dd500d61ab802b80063f6c34d8e108007000c08f802b1f1606dc13d402b9e723e2c0ae8e69023e02047e980350006381c70480c51d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x3acc1c680458eb641b2017c3d9019100ae9498014802300441ae800f0af200ac0078de11bbe0412015c69f001d004600780111f0a1a94007802b1f123bf4725859f0816193400088870b023e3c13e8ee08057102c2bc86a1004b221c000864c80234a7c007c05b041237846ef802b02ee020c00780c9004a004465582cf07fe11bc2369245063100961048de11bbe00ac0bb8083001e03247c280031f121594725805b04f221e41f7846d1f1a00944da84870b2220cc38585ba80233d2c0aa8e4b01063e14017835b041237846ef802b02ee003c0648f89007a016c14f8ea7008a021c00883ef08da26d4415878701a2025c2438a7b11e900467a58ea7010e392c0228155010608246f08ddf005605dc02d892d02ba046c008819b02e5004672580451e96020c7c2802f06b608246f08ddf005605dc0078f89025201bc0d280bb01a600447b8411b9c963e14017835b1f121e943d38787105a050c1b94083aa1e0822015c3470412020ca878f891e5a000c725820900b63e140078d6d0192553c015827908c24bc2041d50d0411016e02d8089010610ac6f8811a81075434041410d8a1a043208dc89f043102ee0a48f74810b093c18c4083aa1e0d72028c46f0191009626c8f8c801f392c2648f88801b2d7414e82d106c62d9451a844116d50016002869f0af2003c0068025020a15e434f84e71232027404a82110f1a1d6c3b582b329da1a442f79031036240aa012c4e71bbd0036002869f001e15e42738919001a102c7b08dc5079a0e8c0d48ddf1dfa3e14082878d0ade1d6c9fe400d800a1a7c007857909ce377c7c38105013a014415081a907a20f04006400f89ce3782002c4e71bc200142738007001e00940418ddf21161d6418c408389ce35047a54025801e001c00284e703520894012815b09ea0c1a012c4e700b60d74044840d007e34d402882111eb9003e00384e7028a14dc29c8025044a016c1c1942b001e02ea012c14b2342020c1cc800f0936536420681e8801f12fc242838d07a500160428037000a14dc08d800f010613d418392a101b9001627380051d66009406486a509b9009604280050106052c75980c909ce3d8426e4005810a139c002840b0d4a14e41df93151bbe003601b819706321d6c3ac802129de190c37f8306800b139c48c800d000a001c0f78025072a53641e9840d02d607a6a76875b0f1900962738919001a001400381ef010a00dc0f482ad081a02741e9887113f2132c190814b00490ab62738919001a001400381ef010a07a4156814b2342003c1cc849b29b205ac159878c855b139c0af8f8683df149429383211c09065e77b802482b71a9498a8196810b08942738de11bbe056c112819700b60e0c86c8084832f102c35285390f7a0f741c6400d89ce37846ef8f890f12065c11281ef001a133425e83db081a0e342c186a52b2e51f20f7c22502b714dc27a84eb071a0d743528306801b08943c4815b2a0e003400b8019073236b41ec84d10d4a14e42c185b9060d065e48c84e71dfa3b840188ddf1bc207140278f75234206ac081811b0282044c0a581ef032e1f7c12e880f055a1c2c42c43dd9a721d6ca3e422581923acc112835d08160f720d8c69f006e06c4a4844e99f0e19fc7c641a992323c1c2cf938b0e4e3dd472581a91df90d461aa861b06a113261d68f848363368427b9353006e052c2bc81b1036e42bca5c875909924a9a0d8cda109ee4d4c2f5802101e206c2273c27b042913767c38f89074e3e12112c69f0449136633e8f88865b3e141968f9c86bb0f5c73180c882a305441ae44d789de0b4226ac14b089e0e4218ed08d06390ace10c82b311cd0e4629583910929130e126896689831cf447844bb9be2086421588f086374014435881b06351136ab280a28637113418d83690d8a185a25bd42b019112ce03a80c889631cbc30d8627014512be0a382d0895b001c18c44aba2763fe2254c3950191129682f80c8845f187411744a389e2032224dc4f107a5096e0ed825a80c327dca76403580c200d2170c06105c10d76030835c85530184154449580c23f3211fc061047d1246030892e81870184061448d80c2179a243c06110b9120e0309074890301848ea431780c20c5a227c061089d11fe0308df888fb018470d447980c2345223bc06126b911d603090a088e701844bf447180c25632235c06129e50ede03083b688d301845bb446580c2276222cc06113a911260308928888f01844eb444580c23442221c06118c110e60308b148863018468b442980c232ba213c0611a25109603089cc88470184631441d80c2302a20dc061152110660308cde882f018458b441380c234721f5c06119c10f3e0308cb287630184692436f80c2348a1b1c06116c10d5e0308b7886ab0184547435180c22a5a1a7c06115250cee0308a7686730184626433780c23372163c061058d0cd60308c6c86670184632433180c22992195c0610ef90c660308780860f01843c142f780c20cda178c06118290b960308c0885c701845a842df80c2303216dc061181d0b5e0308bec8597018452842c580c22c72161c06116350afe0308b18854b0184585429180c22b5a145c061163d09be0308aec84db0184511425b80c20b12126c061067109060308d2e847b0184696423980c2339a118c061196908be179800283ef) (ReplayFast.packedGroup 6 0x57e1e080c882bb0f4406441318bb2032208fc3cb019104561e180c880e701cc064407780ee0322089c4eb019103e61cc80c881e30e5c06440ef89ea0322071d0f105a100c6018871281af0bcc00740b5a24a433c283884107ed024e28a809305d102c607c8f1c811f19ec0db408d897e52f203fc5e50191015e333808e808b11b40644015a472127400a4039802220e200ac015035d008e1938002802b002c91c87bb0082008c00a80e30f3e072401c8011042e50ac3b7852517de13ac0c481590e6213441dc89a706bd00e629c8382802b002c0ac87bb008a00543cf85e3037a174400892390dba0d842c5834b0dc20c8c107802300720eec03f84eb031211ac268808d1fea41045ac80b1016a096412a847100ae14ac6c382a9032e559a05ac28913ed02c691c87bb09d60eec0c4846b09a201040ac80b501ae009c23a93fa811b26dc84b82e880ff162c191820f00fe0ba499982ea80ff06242358ff500820564271844f01f603a49588f76808b056491c87bb09d600e40c4800b002a1d6c0229089067e13ac1ed84c52082135a022c00b007200543cf923902b2162c02087bb004606241dc804502b214e42758011012a18fc0a7404583ca13ac022407593263df2022c5a7067e131c2678757008a0b044fb818b050625da022c0110dc21bfc39540398022084a011c00b24721eec27581590022008c0908573004b03c40994023801648e43dd80ef093a008c0a58141060e51d405f4023822a03bc0dc926f09d653ac9fd81590022083c36e8141048e130c12a400b80160464005803b217e01cc01081130022091c0a5931f00460094a449025000e08041834025801612740a581ae8017008c01d800b115a161c3ae8513204a0e1c1de83c90a9605e4010931f002202540128075004e00e40a791b70c7e09540038470807300443ae80950a1e144c812854b0a561dac3b7814500720954a4282d1092a0e446c883930e4a115c24c4039828a008406b84e309a90096011803b001622b42c3875d0a2a0e1c1de85490a8e05e498f9491085e001c168866f07f613ba005c02300164c7c01d80390b0e46f4370849719b60ef401282c7091a001c02b83fb209500963708011012a12140108075004e0064022876f028a1d5c28b802501ae138c5f7844f00ae0e44825820d05d500963ab81450ede0e8c37086dd090a035426880251e3a27dc2ea855103664aea012c19b0dc21b74242802104aa1c1ca42833f0c120f9c068815f0049011601080270dc212140a791b70c7e00443ab830704661ac410c89ab06e900e624e909d035d00d61398270804b00443a28fe31b9a21dc7f24023a9d201140b4400b8022085c76f87bb077a162c99e923903124c7c00a879f00ea1d5c00c86e10dba2494008820f02b23fd409981af0ede05141af90411e2e0d2c2d09051001603542278035049a3dda00cc5290a4a053a00ad26f2471004602d80150412008c3b580150ed2016c012817500721d74812801100320bb40a080b08033016c00a802300721dac3b4875d0022065438580250e8a0064a8788e10746057436b832c807300e40124019802a099c3ae9067004a005402d8023093a0a7c3b5814f053a00dc04b80fb07de1d1439c8757032a073c0ae8d9302ea00dc14f950f011a01fc00c8259061a0cb424786b5074a310c19982991edd023603a909b04a625da011c0230116016c00a831f044a008a01cc03711f9008e003801500b60864012841f060e005402d8219053a008c01c853902d61174133801500b6057410c8745032a1b5ca87832c807309046808807028a2d12011c01500b6008a015c70f1f1100569498025005600e400a406f82ea04c406485131bca379c1d389988057009401b8d3500b607bc01c802580b6001c037808d023e00ac01285790b0614e413e402b823e01bc015411f80de016c10c808b08560234292889e811b01bc003805b023e00ac94980250b0615e4046411f80de016c10c8df108561304037805b023e1cec3ac819e823f01bc003805b04d639f408f80150af2009208fc06f000e016c73e8db5002a21c4a77803f011b068c862830680df016c007824f195609e400382a102e2047c01e8d35011a0564a878539165a0c1c862857f00dd047e0b580c5023d0a862c28024849f089494f950d2a1e099c3ae92cd0a72016c0ca800f0e1e05c40038745060e1c2c0ae8f1106590896045824f253e089214ec03d11fa409213ed2930345020e1eb80c904fa0a740418e50853b0e9c1d78e4e84fb0f5c0648fa11ca60ea47cd422584ce1d720f7cdb510e21d647fa41e993f24c741d384dd13ea3c020d8cc3f1e1a110a0d4c4091159069622e82d082bf057c0a58057032f115c2258d5b153e2caca11844482d70cf47d1415b88ce03220aac4e50f8a124a0a4c4130cba0b6a0a1c4f7019104ae1b889e522e5020610c86010c0615442a4812b010104a610c85510a92027420680d9025636d41f2411b9e923a947bd8f7f076a3de2085c2f90216150472941058b3a166421940d3869204d2068c483090102ee47a80c8810f0c6418386e12049021623f82d081073e641d68fa080df166420a875d0e3e14e4183405b800e06fa008c08b0109003e00381bf001e00441c684850b061034012805b00de020c34f866281071a94007406f898a193a02dc00f0022)) (q (ReplayFast.packedGroup 6 0x3ab41be8ed280f70b4476a86831d620df476b4059886e0b4422e825f08ae01ec02c80e11bea135c6f98fab252604647cf811f12323c240638679034206ac79a81c50235047e7cf82d11be637d421b819b023e099c06383e50539047e10b86791e1104662c1840d00161e32070c2d107f606fca5a81c106fa066c10680e10d063c8c7a2853d1ed503867928f470a7a3db202cc40305a21174225845701c2047c21b8059011604640ba8110823337cc08f8f9f1bea057c0ae820f1e1219e40cd936f06e63cd4111819d1f2e3dfc13b81190e4e096a02ccdf31bea3d5c10c805903a63cd410e837281c3047c949837d1f3e3d5c07082171e1215dc92e40e19f1a05d4070407b886e0b4422e825f08ae112c33f868106d64a4c094807b06fa09040e3807f03b6074c60b8c2b083a307452b82a7109a02721bec1bf0429090694983a11ea6088420e8c1d048202741798c2c82534a4c12f83fb123204a498e8f530442080e04e8c1c82532464949825f26de305c60e809d0252080a1b5c25f06d60fec26b811f06e64dbc1ac4373983a4b345c484bb01390dae12f807b06d6135c0e3807f03b60d646158f7d083a0a9c52b436b833606fc0e081d9041a3d0c7b48597269109ee0ec827a81e719fc712402581e600920abc05b04660b4422e81a300fe05e422b845f042a02741b5814f084e307c5978d63028602ac0ab94eb19850dae04c809d05a2117401085250296128c168845d0656065c20a875d09520bb419fc9e507ce0cfa1aed24b004a48ea00bc0370daa005c69a434981e203221a1c67b037d0ce619c82f308450ce60088c90866f117c64042a5800e0fea11cc00704cd080e34f827c828f114c1684005800a051c101806716bd080e0a38b5f000a0ce4081820318ae0b4422f80e5029d080e0028339054605142078aea81cb13841518ff9095621b443a83010f8e1edc6a98bd301ca253a0eac2430952524403e842f0a2222da0a3c14718a20274003801106320b440ea8203056e00440a3800509e60d0c11c83370e5e187415284190922118c03f84a903de232c1b381b70d8a0fac26d835c854b004411c8987015a051415243438022051c1a48cf502a200441b582d1000a0d0c40e92e919f6124423184a9028a1bc43e68b1086d721ec1be434983aa13cc168820305e6051444d861d056e207c41190d7113a1d3c36288cb0b5a408403f41478672051c1a482d1000a315c270944f10de227443a882710d243ac22a8005014625744b083608407080c61c4349828e0fbc168845706e6186c0ea876b0eea051417b834901a2056c1b5437383aa1dd41688457028e01fc3b58c05028a07540778b11069252fc0ad84a906e5051e0a3838286f3001c3a28318828f0ce41bf82d106f216b40ea84f3070a0adc46586c50c36148c397874d117e43ac0a3814509622b521c2c451000a01a41018beb297e051457f437f88a2001403481d506fe0e0e0028c5700d208da1bcc00500d20de411b8c5686f30de4228800500d207541bfc76b180a52fc1bec14516210de6168861b08a2001434788a10f6a213a1bbc61b05a1080e101800522c20ce21bac099012a07e4a2042038672080c0a28aea83ab0ce41ba81d518ae0de40a289c5138e00141688377161e09e4679845718062f0c0f680ab103a1eb444c87d7198223541b04379800a0b44ab2942306f22b521bdc1ef001603221bcc1d5028a315a1bbc2d1000a369c68141d598b6001415381d517ad0dd6168833906ea1134002437586ee0dd45874377800a051462b8ffb10d243ac0a38c0286eb0014073821b18050dce02f80c886d73f8ca408f9086c3196c189876319961cccab28cc90d1a1a2c37d85650c3243fa1afc3e3059d013601d9329023e1b5438c804c86bb1484414433d80760802002ca63000a052c62b427b8d560fea135c5ad00fe116c4308d7105a10016531833d06ba017c002827b04d500161ae805f000a09ae04e823718a100168338151000a09aa1aec07b10c2116c43a87b712a90cf6531833d14c60d042958339040630e21a4c2d101a20bdc33a91370cb2196c5fe43478f1e20521a0c4f92029080e1a0820318ae0cf60a0833c86830d1c1a0849d18b90d061a08aeb18ae2b2462a43478406315c28e82d102822af21a0c1410407080c531433da0fa316a193c823019f1ecc0674323873e0d1425388c8864312a40f743038b5a07ba12fc4a90865080e62b80d789c20a6407582d108be3fec053886d0f8e043c02f82030022035c12f420385a2117c053893905a2117c053830306160c044a28202863f0044101430d80fe0be607784a901910bb606493f503c90b3e254842e83f710fc0fd411182220c7a160c4c5134d0acea038134855b0e4c2214137802204da0b8c171001d091635d824482fb00440be42a9800e376a0d4c03f03510a86008836a853b00444b14289802211e213ec011123509e6008809c84e300441b0415180220542133c0110c990966008834083e700440f94253802224c2127c0110f6109060088644844b0044321420987460e12100c3a3070d03261ed80c883df0f4c06441e587aa03220e7c37d0191072623080c8837b0f1406441b9878e03220dbc377019106ce1dc80c880f301e406441a38ba203220cfc37b019106561bc80c883170dfc06441798bba03220b4c5cd0191) (ReplayFast.packedGroup 6 0x37a444f4245894607ba007c00f0139090603f80f9005d08ee33d85f0818b19ec06240418cf601020cec67b033908ce33d8f3281af19ec23d40938592035a018c67b006100160498004810f19ec043800484530c6c002422785920e42111c5cf000904ae0958004844319ec303409f813e001210fc2c905c1087633d82a082a30b240a84213851e0012103c67b2259080e33d82c084030b9c00240c381860012058c0b1000907f633d894683e719ec14e41e3859207f20f0c67b04cd076e4b3800483af19ec4f5417d8cf605f20e9c67b04b1074633d91d6839f07cc00240e38592038a0e4c9350009071e3638004838b19ec12941c385920c5a0dec67b049d06ee33d828883732c8c00241b7940200120d9c67b112106b633d867283570b2423b41a98cf609f20d0c2c903a1066633d823a83170b246a24189900200120c3c67b08e5042633d8108830319eca004173a04a00120b8c5590009047633d9496822f19ec2004115a35e0012088c3710009042e39e800481b3094400240718cf619c2032c2e900090176164825480a319ec195404b8cf60c62022c2c905ed00ae164818080370cbc00240138036004c36a400f80b600ac007803d005703640458110801f0194763804b001e00440b88409065a011401582f305a20144103810b08c619d42c98f5680a3012c0b88409065a00ac16880110216118c33a85931f5d0116204804b02e20cb4022802b80a20eb4354802a808b1024196804b02e20b44085814b008a118c03483ad05961e8420d404b812e0444038804b00ba026c1328007800e27aa025c09b21de012ca5b81c902821b52038c1bb009e05ca02ec05d0816028c1308e8f06b201c4113875480bb025c02e811182220362089c0070217004418c40f7830a063416c826e81c3128c0f240c58b72166c2f440ad916e1b5203acfd909320b347b28f630cfa3d9a029c48500a60abc85192a70ac227da02ac539001900d61028035015602b420e4035852210e44798416801b01540c480c5021606e4010800d028251340c9872310b100360108055031203140db81cf090a061c08581bd03660454068800705a211ec1fd85270432025401a80e1001a01d41f692c30452053c4cd862e81c30084398847109a100d6010814d058e044c01a82770e061cc4149405581c2015404a80d1018a04540dc81b3037a06240e781b7023a12140a7801917de03f401a82770042001c4bb81ab027d03860c4802100aa025406880c5022a06e40d981bd033e073c0db848501c203dc293888b022d03de003847a81c30254070847b017a08cca1040e1812a008403085270e360d32030c0fb01c1015604a8189018a06dc0e78485030e06f40d981b9022a03440f181e710a60834119847b0a4e01840d085511116410402a82dd16b202e40cc80f7031656520d0c095031203140e7819f090a06cc08a811792b216e408b4061818a06240db81b901a206f40f3823308f6149c0f18095039e12140d9811500c2108402a82dd0a2e02e407b91b72b2a0a0c13a4061818a06240db81b901a206f40f3823308f6149c42981e3012a04540d9819f039e0474242814f01f618bc31f85a9050e018208ec11d0042064e01294ae823b0af408e8233060d0476010802529d60af4a26848503c2001c23d8527023a16a44fb41898c52062404a818701a2001c1fd82b10631062600381a90a9e062406281b9029e0d741834189800e0624204847a8317062c0f18283236d062e13991b6831303142948187037a06cc0dc811501a206a42a7858703160c1c0c48193034218fc07d871b13d60c640e682b1086a0fec13a81e2834327ac35141938a9e122c28886d913d610d20c4c47101fa56543ae8318830f061c29385830352121420387890afa53b20c3c4070d4a11ea08bc63f004a053a085c0c5037a06e4068819b022e0fe406880c5037206f49c2810b033606cc08a81131bd636cc0d68d88822f0fcc71b4113822e5292062c0070a72031479940e9807e027410040d1800e010600a8041063101de096814e8083162c020809d071206243cf81a124720b440e181c50a72149404a8213041e085c089819b02b2135c011814524de41044c48723070225642c783490b4a412c398807701a209140c389bd0362115c7f4839d1ea23aac30a907081a30bac074800501a2064c7a641c5802a0caa0e1c041013a00543cf9219065506fe22b8336835702dc23d41a1800e052c00a8318833b16e4195401584f200520afd2450009057685180b882530d94002411f828a12b208dce590319046622e81e481e7001ca3d40e180a602e2062c279063101de01080d509c64252013c077004d01ee274800280b3128c25482ec804f01cc01340478cf60fea018c43705a21174225845704be03841fd81bf06fa0834109820300b201ec20181c303ae03140798ed71d2e3a2c75b80470ae200c474140f38cfe3a8410f8e94818b03cc713405985a2112c22b843708ba097c07081bf0406084c106837d07f6031402c8119023619fc34082211ed1046e74086831cfd04660cd81c31c6a391c719853d1c790386168844b086e117412f84570232031402c8e571b12362c33f86811caa394c94980e1044238fa08cc2d1089610dc22e825f08ae01ec7588d9d1b3619fc757865b01c33074084809c80f70b4403d867f0d02))) (q (q (ReplayFast.packedGroup 6 0x20cab28c1e81070b4415386d3060201e6010806280e3003c16880011ac635a44fd84e10a6a21a406080711666018c6108a15003501c600781ed1841018e18f82d0808f003c1688cc71346330c66282a70da60c0418f401f85a2003c00f8001008e018c6b4814516662ee46ad8071297e2f0c0348899094612a45e785ad06f501c60078c2100c70b44ab29423028a003c56d4047835e007e00f84b909a613cc077806105a2003c0348103029e011c031870d0082355a031c00f05a2307c60e87e9031e020a023c00f05a20004081814f008e307c29a87e910d20284875811508660c2415d4047801e040c0a78c8100830b4450a80830fd1007e00f80a305a2040c000876b029e006432d80610e0603f40208021008e379c7d284d103ae06b482088a480c3003c61f404185a20c4c08180010ed6053c00c870301fa0adc02088cb0eae01849a180df05a9018600782d10cb60c4c7f2801b142a3202020c00f0ed609ac640401f85a2003c020801f1669010600782d10002040c096814f0ed62ee40bd8d5d170a0104a5f8c228083017c034830c80030b440078457000200440208c8700a3003c16881e1045d010600782d108ae110a018c00f08850006168800f037e0b4400780010042112c22b814500a200c422284390082018438182d1001e117425484a30296149421b807080c3003c168845700c1010600782d108ba112c22b8031088a12a40008145087210dc25180510a4a008403f82f903de01e40208061885216f4172403185a2003c000843708ba128c028814b028a1494010844b08ae00c454f8a270952018451c806314f21c0c038c0990e62075482882ec80c30b44007845d08ae112c54f84a9086e01fc17c81ef00f2010453c85bd14a901060078703056e0184465403185a2003c000843708ba128c02881450a4a0084225845700622cd45958a1b09522c0c3818041158201fc15b82f903de232c03c806181161cc4146404185a2003c22b872f0546019c191831315b500c6168800f0002115c073817b00622e1410d8b5280630b44000805100420b4422e807f086e128c0a585250896115c04c8095012e01042a88071001e0b4422e843703de22b4a76848513121c5c26880610061025e007807f0946052c03881ef0192161c02f840f052a232c0d84071801e12a463e4041801e026402084cd097e12a407880f9048e3bb4360834a8083003c0f780c9115a017c4ac840f0e6206c2000c00f05a2117422b8097028a052c3b5809b0952000421288ed122e508c4fd4001812e051400094b7001e0b4422e8437012e128c1bd809d034605140a5876b01360b3c1f3809f04bd0006168800f086e117404b84a306f602740d1814502961dac04d8001059e097c1f3807080030b44007845d086e025c070804109460dec04e81a3028a052c3b5809b000208ac04f815703b9027e03882d080030b44007845d086e025c251837b013a05e40d1814502961dac04d85250a220f9c1f4834b0172428c35c8000813b003c168843708ba128c1bd814502961dac04d852503a202740cc90770366031408282850455027604c82d108ba10dc0ea9491018a0b3c2bd85790399026e007819705a1000600782d1086e117404b84a306f616b43b584570296051422580010136027c184809d01420b3c12f81cd0ca6184c3439492813f003c1aa8439286a10c204ec00f055a003ca0f91491665026e0078c7c8003003c168843708ba128c1bd876b029605142928173044a000401c859901361444115819681370b442cc859b02164a9c04d80d52666095c0e480ff017200c204dc2d1039e0574018400182e6000411281450a4a154c244818902e2026c35f824d0371026e168800f02e6089422e84a3029605142928437026e134406a8101116e53b4070409785a2003c0df408f816204ca045c00f11f5022616b88bd05c5003607784b301f2090400680c88107028408a404f83ce077c02786d4802f003c00b406f80de0b0a02bca311556015c52f406f801e109c1f8823c80970b1411e800f025a4e8411f401f828a012a007c09d00b60b4400f800f00de135c041845d11ae05aa041c00f003e01bc26b88d7001e007c03784d7010600fc124829f043204349a1803f032a09e4007835f09520224820804b033a128c3234083801e007c0378023011605ac225808309520ce2045c06f001e007c46b84d680df4a4c007801f081a071403781e913f24c740638083095208ea041c01f04f2003c12281ef01de023a037c00f003e10340418037080a07cc086806f07c902060229428803f007c04e407b80a20b4200fc05b05a201ec04e81d3043a022c04b808110e2026c0ba8177003d020613c82d10212020403d408b84f20b44084807b013a08740e9809f01150426292804a813f003c25a84bf02fe379c4858118811701ec16880818212027203dc09d05a2020400780970116078c0a8807a81170b4413c800f043205ac474845d00fe0142040c2d1013a022c22e844b001e020410e8343013e235c03d409f801e027c328835f0671027e007822d06710206040805b03ed020602d857903a6071408881a9080a103422e800f013604a40328081056a043404f8175097e0792045c00f013a0d0c6f48de7011627e40b581590afe06f40e28222843b15e410e408b8116027400783431bce) (ReplayFast.packedGroup 6 0x4e00f80ff22a604fa007c4ad000714e401d807b0206005c00f807b020600ec121800f0a4a01d40c184f3002600c403e80ff028a000c01b8023015a013c38b870301a2084c026818527b609bc199874b06d202d2001c01f0336060c385807b01fe05140e081cb009a0ddc0018fc11e7e3c7c7f692a50fbe203c40b82ab05ea098c0228fe28063007c03d805f00ea03fc0a28e150376073c1bb803103e1004e00f80ff0e321c7c01b80ad1c06058419a400f803e01ec081803b0486004c0c1807501fe051429280f30102128430085ff0c06145c00794b7011902060d8801f00fa0134309807b020600ec009818309e6017c03a8525006202040f6808b108206e4199408ba19e0b5a040c01f0e5e148c08e861311961b1408685810e9a180c30288bf13a204ac094407d80ea067419a403b803e060c279807501fe051401d807d00fe14e40408321001d01f603d805f028a01f40ad808b018a105c018841c818b062400f408b818a007a03ec01f00ea03fc0a2803b0306020403e813102d60604301822b001d020600f80ff022e003a03ec18309e600ec04081e900f607bc265807c810312fc0c881ee807700ec026c07500f6017c0a2828b00620bc201dc01f0a72060c03d80ff02060ddc01d871f009a4f6c77783328077007c07f853900ea0514007801f0362039c07f83770a723fb40c184f30e1601ec02f8145020612a419083670076022c32980810a0e0f7c892842f014252440e9819b033a03447e08f1f055615ac40581648103007c397852306ee0fd40408845108e1d7c3e388c50de6129c0878ca70e99022e254842d1366097a03dc1b100f601a4045407b8a7201ea062c1b101ce01d41b781fb05e101ee00f807501fe01ec06280c7096e01fc1ab80670211031e00f807501fe051400740c5803e01d403d80ff028a0ddc007801f094603fc25484b703ca01fc08b8e7900ce0d8a03ac1450ed601d2045c0310145020600f88cd11a2206c44e83f501f20d9c18140758a5607d2028c1eb0036018a018c00101560ca4672401f8062014400f40618286088a028c08b018e01d4062805100c20204018851d0766055a040c141020101460458075010200c402880010042031c062801b0a3a0dd2045c00100ea03140518bf110ea1edca3240758296040403a803101ce086405140818002022c0a28080811708fc045803105de06fa11fc03105de25d211ec02102650206018830905de02020fcc5ad02b906763a2819c83cf30440a08804833b12b40a2819d0296079c0ba810083cf067414a81e7018e05d60ba80a283cf532c051419d833a12b20dac069034a52fa007c0bf001e021409b8ece833b06740d8c14504dd0676018837701fe06f405141838a5605140fa417b8e4601ea05dc22f017504362c0810c80fb052c29288b7013201f20bac11902e901660ad805882eb05d48b784ae822f160c08b816b04550376251815b01b904261528e5081cb3de40da8f868177035c02a84a901750376254822681ab12a406b40a78002026404a81f90195025e0478097014e051461940a7828a05040ce8a58812f025c0538299028229ca053ccb9103a43ac0b84097853605ea041d2eb00220dd200fc083003e025c00082d9018d025e000830f014e050412e80970362060a041c0c500ea052c0809161003f007c04180dd021203940a280d481cb000404b8bc30f5a519206ec14b0189020e030852b0106007c0008101008e079c43a87b7011e25541a0408f8a5606ba038c011022a02dc0474047893a06ba00fc01f008e01c4041822f01ae040c008805500c201dc07784a901ca037403f802f00be0314063823b8082028a072c0c7000203940624075828a031a01ac07505a1003e168800f006908e6007920e846b0d841684233801e0e22117c00f04660b4206bc2d1001e035a0d8c00f036108b6007833c8413003c1044227801e0dea011c02305a1001600780048447003c176400b801e002a02cc00f00b1021e04382d0829305241684221801e089a10ec00f06a20b4210dc22105a1086610d82d08307060c168421392be0b42103c30505a1080e007821283fb081c16841f784060b420fac00f092907ce2de82d083db0b4400781fc83d3003c11c417d801e05f416841e7801e14ca0f1c1f505a1078646c82d083bf08d416841dd864a0b420ebca5b05a107563b982d083a709fc16841d1944a0b420e7c00f08fa0b420e2c26905a106ee168800f037506fe3cb82d0837b18ac16841b9907e0b420dbc00f036d06ce2c982d0835b2acc16841a98f3a0b420d1cbb905a1061e0c382d0833b092c1684199a5d20b420cbd2af05a1065669382d0831f55941684181801e06041684189a53a0b420bfc8b105a10476168800f0239045e08b82d081e7003c079417ba8620b420bcd23705a105de00793e682eb47041684171a07e0b420b5c2d1001e4cc20aecbcf05a1056692f82d082af4a2c1684151801e24aa09bd34305a1046632d82d08223187c168410d801e41e41684109801e2a82080c00f14d103fe22b82d081f31a2416840e18d160b4206fc5b305a103760078b6481ab003c51340c7801e2bc2062c00f1901027634682d081371a3c1684097801e2952045c00f183d020e0078c86808f011c038c539003d011e0818071008e053a038c0dd00e2040c0a7800f05a2)) (q (ReplayFast.packedGroup 6 0x28a02ac033009e014402a80a3003e056446887b3109d0156001801f004201c405180552aee06546228c4904521274621405580060084180830b00c63112028c14f00061dac051819715f5013e0148033023e2bf2024c0490715012e00f80ff03d2044402d8fa28073007c07f805b0071011e0148afc807307a40be8fa2806700cc051403783820a92019c01f000600a407f8311006e00e40228033008e0a9402d809103363c647ee8fc7211a059a023c01f005203fc7c38f991e060c74021c1e9050100ce001801f062203fc021803303d204447d140438122247ca5a80d28067007c0018045062203fc0968f911f320d6c0978095042e3c141078125024602e47718fa31e5e3d44021803302a62a1a022c003003e03fc093812e8073000c00f803701fe0c44055812d1d86010400f80ff1d56016c01c4041803e03fc755891f296a0aca016c01f01fe3aac02d802c80730114016403786ce000c00f80ff025e519427f85070c4100b600f802901fe3aac1528e891d7600b417e827b038220547658dd31d2500b600f802901fe3aec7558e891c460bf4152802d102a066c8da4031913a0382014c00302ea007a013c021014d008e391875c803308bc03f80ba8027400c00f4009803e051c28d8374800f08bc06a40038006052c00381410025001e001814b095a007c0018009004e1274011851f000e00c42548028800f007c001814b0282001c0e28019058500c6001814b0282001c2099275082d00a600f80070006002401380290e0603d401081430296050439b9595001e00c4252800d044e16b40c3861303c6108a018c70301ea0ae42458489007210440d540298e0603d40108143029603c40b484ad0022089c05d800d00e606841234027803e000c0a580010282009c0034009803e000c0a580010282001c0048027809601bc37a84df0a36120c96740098006009c07a82b900524efc21e8009046500a600f80030296000411781130282001c01180e906d200a42418fdc8053000c0a08045000d009e00f80030296000411781130282001c4d281c3095a1274011836901d23f72001c0030661008e0a58007076206b40a082be8033007c28d83e102f1004e00f818d028e03da007c2250dbe1d72006c22f094a035a005c1f9005d001e00f800d000e07fc0058011028203fc00782db0522400c16c940310d20b5c105884b01ea011c38181dd05be107411484a509160d0404a8026801f007c00680ff0282002c007806f058652fc0f9805f068208c2007c01f001a050429d826e801b007c00381ff0016000c165834f0a36051c801817f10d20cec5e1826d00e202bc20d400b80ea001e256801f0006052c165821d01fe05140de826c8007007c001810301fe0034034822f0026044c003800b06d212b43a2800f1cca38c473992a30ac60822007c01f0006040c0a7800f01fe0034117800700160da401084ad045a006416d81191fd6008c09b815900e1008e00f8003001a08bc003822d00160da407f81030486044c7e58f9903963c6c2568745119e00c46ee80df01b60bfa00cc0690475002e003800f001a01a40018103029e0ec402082de800f007c00180ff001a08bc0348007003202140054019826e001e00f84850006040c0a7800f01fa00341178069003203fc00b800b000e410404f8557073625640d7400b9cf612b40d7800b265d005e08c80a2801f007c00684e5001e00dc28d81eb20fe0b5a007c003001a08bc089810300d2003c009c01f01fe066c1218108801f007c0078003001a08bc03480ff095a1d140d780130016399471882fb254620542b19063046600a40b14013803e000c3a2800d045e03fc99780130a3e08a41b4845908ca0b6c1188fcb1d92029405480eb05f60d1c0aa4013801a139400183b105be077c1e7400f801a01a4009400d801a000c081814f001e008c027801700ce112402882e2809f007c044801f01fe1384980886921d605c40c24023801a000c16d8469004608c440481708047000c00682a505b60464026846900ce111c00781030046053a026c01f01fe035c09b8fa48047007c07f802300e10036001800d035d00de001818c8063007c07f800311a2234c44e910502ba3fe416d402f81920154017400d803e0134018800301fe03bc03f800f0022003405d88d111a6089c17c8851220a0e3c7fc8413029241ea006c01f001a0c0403f80ef009a00c400180ff002202ec09a822705f2005425f81f7010a39eca498fd51fde3c8417d87dd06a5003603f804d0062000c081814f001e004405d800d05f200dc04a80bc809b000c1bc4031803e000c081814f0966017c0078031002600dc09d80110336006407f802b0076035c09b80851faa385c0d78ecf05f606dc07788131ece4b841d58f40807712a40a784b3006e00ac0ff813b0016004409982470916036444581af00fe129438085b904e20ff40b7858c806f0044809823c8027007c0018103029e03fc09c813d00261eb43d990eb10de3fe4118817105b500c6007801f002212cc02f800301fe005c22382db0062028406687ad026643ac0ac80b08063007c001805f002e0b6c081814f01fe0454011c159019e234200bc01f0006040c0a780fd003203fc28d84e1260221a443a90eb0f6e01040098301027a006c0cc91f329264b3c20e820b0ca61bcc25480ef02d9) (q (ReplayFast.packedGroup 6 0xcc008876b001d00460048003000200141808035064e01a4019881d0016000c180805b03322b72007c1991671002e004800300a6000c004800d014606d402e8033191d001600880290012002c00080130216076c1068539001e379c00285168027002401480130ed6002414a82208027005400980090002120c7de4015802200a4004800103b6083429c8090802700340038075008a028a006c0290ed60022005c5250013000c0048001001a002c044807f002607ac5694013800600a4004800d001600ac03c400b800e002408d801100120034046802b006a208c3d98027000600340468035103a0304854800b15c100360148003002200040d7810b002a00340c381730e42004c00c801b002e00d4193805f00d202ec017800f1bfa3efc0fb8206803700240354019800600a400981ff00020024042830100c601ca009c0070052000c00680870002002401f811b1886256c4ab80a300260204434887510de43ac413889d003d003600380010012184c00680170236028c0098119006221ba00bc003002200040d78085006a208c193889d00be026c07085ad03a202ec00740158052001c0018011021600040d78009052a008c0a68613001a021401a8823064e227402f80e10032003c0e8400d80520044180821103b5002e01a881d21d60562004c0170012002c00980fd002a0c04006886921d6524a00ac003027e02840d4400d8052002c025806d0012006c041400b802200a4005810b0012006c0e481ff0a5201c4101800101ae04dc0e88e168017002c5b580030002010c0338327043e00d2005c00b000601f464e400b80060044004800101fa14a438182b7043e002c01a832700be01a400c80ef001e37f40fe81d11f85002e008800901fa0084381825d00160054007822f001a12cc2458132802b004400080d7026e07447f2804d03960764012836c8017004400180010032003c09b81d11cf6041c7784009829e001e0818003800e000c0058a1e80070514004800b000629640058a7d02e22354413811b00a9000e004800b14c200440148009002a012c0ab8875104e21a487580010016007400180590332460c5198a570106003c09e822f0076006200ec04b03ad0056004800b00ae2982004c029028a002400e8021002a01c2004c011004205140058301001200e452c401d802204dc0a280d70042000400e8fe500120742012c0371e423fbc0248f40803b006c0a282a9002204dc06b8001001601347ea820d1ece29bc53582d300c10056037800b800e052c00e81410052009400a81ff0096055c43a882700e6023c01a84f9052a002a012c029002a07fc04784f90572002a00ac1410096055c43490eb01c5002e00880250116017c09040078146011c003801310d2030400a8f3d001500560088029002600f4437889d10d2030400781af03c23cf402f810b017616b40c3861303a9001e023800700a1002e09680ab01ae02fc014802d002a0102003c12d009e001c09b81d10016000405580d7009a02fc1b68ec28017001c02e8c26800f028c008800f086e001c1178bc3297e050c44c805f0015014603b804780521dac295814b00ca014402e8aa88067056c0074011802200a6051811f095a00cc0d2802900d2011a014c14b0052019629c800e808f0194931804680cb1eb40609081008d00ce25680010066019409b811f017e01ec3e4400383ce000a048c0e50005015e04b8002805300a402b401f800608d400f408d8166000a045c237003d02260498002810b12ac00140818452007a03fc1a7000501f6a6f800280f700a410240759cd6000a039cc11000501ae5f9800280cb00a40d940618876007a02ec1a30005016e0c7800280b30a5c00140559972000a029c3b7003d01461f8801e809f0c54001404b8a36007a021c2a3000500fe14c8002807b0c4400140398626000a01ac345000500ce007815b0959003e014800f00662bf4007804f007e053c06e803504be0b3c08283e7013d00d600f804f007e003c0a780dd0b5a03fc05080cb0f6e228c04e809b0ca6184c11581cd0042007c2bd804f01fe00fc007814f0b5a028406587b711460274329822b07ce00cc01c80950132128c29394b700b2014c05c400f828a12b400f8003001e00fc0a2813d01fe00d47c880e51bce02846bc804b013202dc293803d0a2a0f9c02181db038e080410880230185010e00f800f027a03fc01a8f911f0e062caa4403d843e057a01ac145001e013c01a822b027a04e402580b70a4e00840998247091605dc256810b0e72086c0d7849f00b900d600f800f027a012c1068215028a03fc28a815100ca061c01a400f803e03fc0078099007a016c021400f809e0b3c1f483e70a2a14440a2802101f612b40d7800f0b72129201fc033009e12a40a1803f03ca050400f814b00be08dc57b403f8052007c0278143029612a40198051007e08e4030822700be050411b8b4280a300cc028814100710146014801f289a05040a5803300a2248c5a1817b046e017c0c94051809e067ca268485028612a429382270042009495380ed067d013e00f804f00a20504008814b0066008457b8025046e017c0358abb247606ba028c04f00660504023404f8066013c0288145003e00cc027805100420154537851b00de01c405181d714c101be00f8a6f0a36055c43490eb02b2) (ReplayFast.packedGroup 1 0x205140044001800e002c000800d00e9000600480030052002c0028301000200d440e832700d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32421 : (runProg 6 (evenMask 217) (s32421,get4 s32421 0) p32421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h63 h64 h70 h78 h80 h87 h90 h110 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z4656,Z1095,Z1095⟩,⟨Z1975,(R Z5538 u87 87),Z1975,Z1975⟩,⟨(R u113 Z2712 113),(R Z6572 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1399,Z5000,Z1399,Z1399⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5627 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2846,Z6878,Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z4201 u26 26) u90 90),Z559,Z559⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z5747,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3033 107),(R Z7427 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z957,(R (R Z4449 u26 26) u90 90),Z957,Z957⟩,⟨Z1774,Z5392,Z1774,Z1774⟩,⟨(R u113 Z2553 113),Z5860,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 (R Z3314 u127 127) 128),(R Z7650 u24 24),(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1164,Z4925,Z1164,Z1164⟩,⟨Z2026,(R Z5563 u87 87),Z2026,Z2026⟩,⟨Z2751,(R Z6739 u94 94),Z2751,Z2751⟩⟩,⟨⟨Z300,Z3831,Z300,Z300⟩,⟨Z1423,Z5031,Z1423,Z1423⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R Z5647 u26 26) u90 90),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2878,Z7103,Z2878,Z2878⟩⟩,⟨⟨(R Z615 u74 74),Z4244,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u63 Z1588 63),Z5279,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u45 Z2335 45),Z5771,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3090 128),Z7476,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z993,Z4476,Z993,Z993⟩,⟨Z1833,(R (R Z5433 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z6132,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3337,(R Z7673 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4953 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2054,(R (R Z5591 u26 26) u90 90),Z2054,Z2054⟩,⟨Z2777,(R Z6809 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3874,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1461 u90 90),Z5200,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2233 107),Z5678,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2937 113),(R Z7142 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5304,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z5798,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u109 Z3151 109),Z7554,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1021,Z4536,Z1021,Z1021⟩,⟨Z1873,Z5485,Z1873,Z1873⟩,⟨Z2652,Z6350,Z2652,Z2652⟩,⟨Z3418,Z7755,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3719,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1362,(R (R Z4979 u26 26) u90 90),Z1362,Z1362⟩,⟨Z2076,(R (R Z5609 u26 26) u90 90),Z2076,Z2076⟩,⟨(R u63 Z2802 63),(R Z6848 u94 94),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4070 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1507,(R Z5230 u87 87),Z1507,Z1507⟩,⟨(R u43 Z2249 43),Z5711,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2984,(R (R (R Z7229 u24 24) u74 74) u94 94),Z2984,Z2984⟩⟩,⟨⟨Z883,(R (R Z4427 u26 26) u90 90),Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5342 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z5828,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7602 u94 94),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1038,Z4582,Z1038,Z1038⟩,⟨(R u45 Z1892 45),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R (R Z6460 u24 24) u94 94),Z2672,Z2672⟩,⟨Z3495,Z7803,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1113,Z4680,Z1113,Z1113⟩,⟨(R u70 Z1982 70),(R Z5543 u87 87),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2719 113),(R Z6588 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3799,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1407,Z5007,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5632 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2863 u24 24),Z7076,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z586 u16 16),Z4205,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u63 Z1576 63),Z5256,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2311 45),Z5756,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u127 127),(R Z7431 u24 24),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z962,(R (R Z4453 u26 26) u90 90),Z962,Z962⟩,⟨Z1780,Z5399,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R Z5982 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3318,(R (R Z7655 u24 24) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1168,Z4930,Z1168,Z1168⟩,⟨Z2038,(R Z5568 u87 87),Z2038,Z2038⟩,⟨Z2757,(R Z6758 u74 74),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z306 8),Z3842,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1433,Z5039,Z1433,Z1433⟩,⟨(R u43 Z2214 43),Z5654,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2883 128),(R Z7110 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u45 Z637 45),Z4274,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u63 Z1592 63),Z5283,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5776,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3097 128),(R Z7492 u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z1003,Z4487,Z1003,Z1003⟩,⟨Z1850,(R (R Z5437 u26 26) u90 90),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z6186 u24 24) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3357,(R Z7678 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1276 u26 26),Z4964,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2058 8),(R (R Z5595 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2782,(R Z6819 u24 24),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3880,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1466,Z5217,Z1466,Z1466⟩,⟨(R u107 Z2237 107),Z5687,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4384 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1656,Z5310,Z1656,Z1656⟩,⟨(R u113 Z2507 113),Z5805,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3176,(R Z7568 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z1026,Z4548,Z1026,Z1026⟩,⟨Z1878,Z5494,Z1878,Z1878⟩,⟨Z2660,Z6406,Z2660,Z2660⟩,⟨Z3437,(R Z7772 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3758,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1383,(R (R Z4983 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2081,(R (R Z5613 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2810,(R Z6852 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u43 Z521 43),Z4084,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z5235 u26 26) u90 90),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u107 Z2269 107),Z5718,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2994 u90 90),(R (R Z7258 u74 74) u94 94),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4431 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1742,(R (R Z5346 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z5835,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3301 128),Z7623,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z1042,Z4600,Z1042,Z1042⟩,⟨(R u109 Z1931 109),(R (R (R Z5519 u26 26) u87 87) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,(R Z6472 u24 24),Z2676,Z2676⟩,⟨Z3501,Z7819,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1131 70),Z4700,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1996,(R Z5547 u87 87),Z1996,Z1996⟩,⟨Z2731,Z6638,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5014,Z1411,Z1411⟩,⟨Z2176,(R (R Z5636 u26 26) u90 90),Z2176,Z2176⟩,⟨Z2867,(R Z7086 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),Z4212,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1580,Z5266,Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z5761,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3073 u64 64),(R Z7454 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4457 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z5418 u26 26) u87 87) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z6002,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3322,(R Z7661 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1238,Z4935,Z1238,Z1238⟩,⟨Z2046,(R Z5577 u87 87),Z2046,Z2046⟩,⟨Z2764,Z6787,Z2764,Z2764⟩⟩,⟨⟨Z320,Z3858,Z320,Z320⟩,⟨Z1445,Z5045,Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z5665,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z7115 u24 24),Z2889,Z2889⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z4319 u26 26) u90 90),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1619 u87 87),Z5288,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5784,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u45 Z3115 45),(R Z7507 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z1010 u24 24),Z4498,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1858,(R (R Z5441 u26 26) u90 90),Z1858,Z1858⟩,⟨Z2639,Z6298,Z2639,Z2639⟩,⟨Z3394,(R Z7683 u24 24),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1299,(R Z4969 u87 87),Z1299,Z1299⟩,⟨(R u8 Z2062 8),(R (R Z5600 u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2786,(R Z6823 u24 24),Z2786,Z2786⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1471,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2241 107),Z5696,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2968 u26 26),Z7161,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4412 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1668 80),(R Z5330 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2511 113),Z5811,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R Z7572 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1030,Z4566,Z1030,Z1030⟩,⟨Z1883,Z5501,Z1883,Z1883⟩,⟨Z2664,Z6422,Z2664,Z2664⟩,⟨Z3463,(R Z7782 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z175,Z3762,Z175,Z175⟩,⟨Z1389,(R (R Z4987 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2089,(R (R Z5618 u26 26) u90 90),Z2089,Z2089⟩,⟨(R (R Z2835 u87 87) u127 127),Z6858,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z542 107),Z4100,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1528,(R (R Z5239 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u107 Z2273 107),Z5723,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2998 u90 90),(R Z7280 u74 74),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4435 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1754,(R (R Z5350 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z5841,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3305 128),(R (R Z7634 u24 24) u94 94),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z1067,Z4616,Z1067,Z1067⟩,⟨Z1949,(R Z5526 u87 87),Z1949,Z1949⟩,⟨Z2680,(R Z6480 u24 24),Z2680,Z2680⟩,⟨Z3517,Z7838,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3604,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u94 94),Z4921,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2020 u47 47),(R Z5556 u87 87),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2746,Z6664,Z2746,Z2746⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3826,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1419,Z5023,Z1419,Z1419⟩,⟨(R Z2202 u110 110),(R (R Z5641 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u128 Z2874 128),(R Z7095 u24 24),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z608 80),Z4224,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1584,Z5271,Z1584,Z1584⟩,⟨(R u45 Z2330 45),Z5766,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3083 128),Z7462,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4462 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),(R Z5428 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z6118,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3326,(R Z7667 u24 24),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z4944,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2050,(R (R Z5587 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2772,(R Z6797 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3863,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1449,Z5054,Z1449,Z1449⟩,⟨(R u107 Z2228 107),Z5669,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2921 113),(R Z7137 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4360,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5295,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5792,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u109 Z3137 109),(R Z7535 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1017,Z4516,Z1017,Z1017⟩,⟨Z1864,Z5474,Z1864,Z1864⟩,⟨Z2648,Z6320,Z2648,Z2648⟩,⟨Z3412,(R Z7738 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1305 u90 90),(R Z4974 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2066,(R (R Z5604 u26 26) u90 90),Z2066,Z2066⟩,⟨(R u63 Z2795 63),(R Z6830 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z463,Z4056,Z463,Z463⟩,⟨Z1488,(R Z5226 u87 87),Z1488,Z1488⟩,⟨(R u43 Z2245 43),Z5705,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2973,(R (R Z7193 u74 74) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4422 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,(R Z5336 u87 87),Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z5819,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3186 128),(R Z7576 u24 24),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z1034,Z4571,Z1034,Z1034⟩,⟨Z1887,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨Z2668,Z6434,Z2668,Z2668⟩,⟨Z3488,(R Z7788 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z183,Z3767,Z183,Z183⟩,⟨Z1393,Z4994,Z1393,Z1393⟩,⟨(R Z2098 u72 72),(R (R Z5622 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6870,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z4116,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5243 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2278 107),Z5735,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7414 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4442 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1769,Z5380,Z1769,Z1769⟩,⟨(R u113 Z2549 113),Z5848,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 Z3310 128),(R Z7646 u24 24),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z1090 u87 87),Z4636,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1966 u6 6),(R Z5532 u87 87),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2692 49),(R Z6534 u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,Z4662,Z1100,Z1100⟩,⟨(R u70 Z1976 70),(R Z5539 u87 87),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2713 113),(R Z6578 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3794,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1401,Z5003,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5628 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R Z7050 u74 74),Z2852,Z2852⟩⟩,⟨⟨Z565,(R (R Z4202 u26 26) u90 90),Z565,Z565⟩,⟨Z1573,Z5250,Z1573,Z1573⟩,⟨(R u45 Z2308 45),Z5750,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3035 107),(R Z7428 u24 24),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z958,(R (R Z4450 u26 26) u90 90),Z958,Z958⟩,⟨Z1775,Z5393,Z1775,Z1775⟩,⟨(R u113 Z2554 113),Z5863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 (R Z3315 u127 127) 128),(R (R Z7652 u24 24) u94 94),(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1165,Z4927,Z1165,Z1165⟩,⟨Z2032,(R Z5564 u87 87),Z2032,Z2032⟩,⟨Z2752,Z6742,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z302 8),Z3832,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1430,Z5032,Z1430,Z1430⟩,⟨(R u43 Z2210 43),(R (R Z5648 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2879,(R Z7107 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R u45 Z631 45),Z4246,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1589,Z5280,Z1589,Z1589⟩,⟨(R u45 Z2337 45),Z5772,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3091 128),Z7480,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z997,Z4482,Z997,Z997⟩,⟨Z1837,(R (R Z5434 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6148,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3339,(R Z7674 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨(R Z1253 u72 72),Z4960,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2055,(R (R Z5592 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2778,Z6811,Z2778,Z2778⟩⟩,⟨⟨(R Z352 u87 87),Z3875,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1462 u90 90),(R (R Z5209 u26 26) u90 90),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2234 107),Z5682,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2942,Z7146,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4376 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5305,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),Z5799,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3153 u127 127),Z7557,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1022,Z4540,Z1022,Z1022⟩,⟨Z1874,Z5488,Z1874,Z1874⟩,⟨Z2653,(R Z6366 u94 94),Z2653,Z2653⟩,⟨Z3432,Z7756,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3733,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1365,(R (R Z4980 u26 26) u90 90),Z1365,Z1365⟩,⟨Z2077,(R (R Z5610 u26 26) u90 90),Z2077,Z2077⟩,⟨(R u63 Z2804 63),(R Z6849 u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4071 u26 26) u90 90),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1510,(R Z5231 u87 87),Z1510,Z1510⟩,⟨(R u43 Z2250 43),Z5712,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R (R Z7232 u24 24) u74 74),Z2986,Z2986⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4428 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5343 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z5829,Z2522,Z2522⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),Z7618,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1039,Z4584,Z1039,Z1039⟩,⟨(R u109 Z1918 109),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2673,(R Z6462 u24 24),Z2673,Z2673⟩,⟨Z3496,Z7804,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,Z4686,Z1122,Z1122⟩,⟨(R u70 Z1985 70),(R Z5544 u87 87),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2720 113),Z6606,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3800,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1408,Z5009,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5633 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7079,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4206,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1577,Z5258,Z1577,Z1577⟩,⟨(R (R u45 Z2312 45) u47 47),Z5757,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3052,(R Z7432 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z970,(R (R Z4454 u26 26) u90 90),Z970,Z970⟩,⟨Z1781,Z5400,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R Z5984 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3319,(R (R Z7656 u24 24) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1169 u24 24),Z4932,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2041,(R Z5569 u87 87),Z2041,Z2041⟩,⟨Z2759,(R Z6781 u24 24),Z2759,Z2759⟩⟩,⟨⟨(R u8 Z308 8),Z3843,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1435 u26 26),Z5040,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2218 43),Z5657,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 Z2884 128),(R Z7112 u24 24),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u45 Z638 45),Z4296,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1599,Z5285,Z1599,Z1599⟩,⟨Z2435,Z5777,Z2435,Z2435⟩,⟨Z3102,(R Z7502 u24 24),Z3102,Z3102⟩⟩,⟨⟨Z1004,Z4490,Z1004,Z1004⟩,⟨Z1851,(R (R Z5438 u26 26) u90 90),Z1851,Z1851⟩,⟨Z2626,(R (R Z6198 u74 74) u94 94),Z2626,Z2626⟩,⟨Z3382,(R Z7679 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2059 8),(R (R Z5596 u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2783,(R (R Z6820 u24 24) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),Z3881,(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24)⟩,⟨Z1467,Z5218,Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z5688,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2957,Z7158,Z2957,Z2957⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4388 u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1659 80),(R (R Z5314 u26 26) u90 90),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2508 113),Z5807,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3177,(R (R Z7569 u24 24) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z1027,Z4556,Z1027,Z1027⟩,⟨Z1879,Z5496,Z1879,Z1879⟩,⟨Z2661,Z6410,Z2661,Z2661⟩,⟨Z3439,(R Z7776 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3759,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1385,(R (R Z4984 u26 26) u90 90),Z1385,Z1385⟩,⟨Z2083,(R (R Z5614 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2816,(R Z6853 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),Z4088,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1517 u77 77) u94 94),(R (R Z5236 u26 26) u90 90),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u107 Z2270 107),Z5719,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2995 u90 90),(R (R Z7261 u74 74) u94 94),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4432 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1745,(R (R Z5347 u26 26) u90 90),Z1745,Z1745⟩,⟨(R u49 Z2526 49),Z5838,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3302 128),Z7624,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z1044,Z4604,Z1044,Z1044⟩,⟨(R u109 Z1936 109),(R Z5521 u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2677,(R Z6474 u24 24),Z2677,Z2677⟩,⟨Z3505,Z7820,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1133 70),Z4704,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2006,(R Z5548 u87 87),Z2006,Z2006⟩,⟨Z2734,Z6646,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z5016,Z1412,Z1412⟩,⟨Z2177,(R (R Z5638 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u128 Z2868 128),Z7089,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4216,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u63 Z1581 63),Z5268,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2323 109),Z5763,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3075 u64 64),(R Z7455 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4458 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1807,(R Z5420 u87 87),Z1807,Z1807⟩,⟨(R u49 Z2578 49),Z6005,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3323,(R Z7662 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1240,(R Z4938 u87 87),Z1240,Z1240⟩,⟨Z2047,(R Z5578 u87 87),Z2047,Z2047⟩,⟨Z2768,Z6790,Z2768,Z2768⟩⟩,⟨⟨Z326,Z3859,Z326,Z326⟩,⟨Z1446,Z5047,Z1446,Z1446⟩,⟨(R (R u43 Z2225 43) u47 47),Z5666,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u49 Z2898 49),Z7125,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4320 u26 26) u90 90),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5289,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5786,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7508 u24 24),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R Z1014 u24 24),Z4500,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1859,Z5448,Z1859,Z1859⟩,⟨Z2640,(R Z6302 u24 24),Z2640,Z2640⟩,⟨Z3395,(R Z7733 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3686,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1301 u90 90),(R Z4970 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2063,(R (R Z5601 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2787,(R Z6824 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1475,(R Z5223 u87 87),Z1475,Z1475⟩,⟨Z2242,Z5698,Z2242,Z2242⟩,⟨(R Z2970 u26 26),Z7163,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4414 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1669 128),(R Z5332 u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2512 113),Z5812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R Z7573 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1031,Z4568,Z1031,Z1031⟩,⟨Z1884,Z5506,Z1884,Z1884⟩,⟨Z2665,Z6426,Z2665,Z2665⟩,⟨Z3464,(R Z7783 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z176,Z3763,Z176,Z176⟩,⟨Z1390,(R (R Z4988 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2092,(R (R Z5619 u26 26) u90 90),Z2092,Z2092⟩,⟨(R Z2836 u87 87),Z6863,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4104,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1534,(R (R Z5240 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u107 Z2274 107),Z5729,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2999,(R Z7399 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4436 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1755,Z5358,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z5843,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3306 128),(R Z7635 u24 24),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1076,Z4624,Z1076,Z1076⟩,⟨Z1955,(R Z5527 u87 87),Z1955,Z1955⟩,⟨Z2681,(R Z6482 u24 24),Z2681,Z2681⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1159,Z4922,Z1159,Z1159⟩,⟨(R Z2021 u47 47),(R Z5557 u87 87),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2748,Z6666,Z2748,Z2748⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3828,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1420,Z5026,Z1420,Z1420⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5643 u26 26) u90 90),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u128 Z2875 128),(R Z7098 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z609 80),Z4232,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u63 Z1585 63),Z5272,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2331 45),Z5768,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3085 128),Z7468,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z989,(R (R Z4464 u26 26) u90 90),Z989,Z989⟩,⟨(R u107 Z1827 107),(R Z5429 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R Z6122 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3327,(R Z7668 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1249 u87 87),Z4946,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2051,(R (R Z5588 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨(R Z348 u72 72),Z3866,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1458,(R (R Z5195 u26 26) u90 90),Z1458,Z1458⟩,⟨(R u107 Z2229 107),Z5670,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2924 113),(R Z7139 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4369 u26 26) u87 87) u90 90),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5296,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2490 49),Z5793,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),Z7546,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1018,Z4520,Z1018,Z1018⟩,⟨Z1866,Z5475,Z1866,Z1866⟩,⟨Z2649,Z6326,Z2649,Z2649⟩,⟨Z3413,(R Z7739 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1306,(R Z4975 u87 87),Z1306,Z1306⟩,⟨(R u8 Z2067 8),(R (R Z5605 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u63 Z2796 63),(R Z6839 u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z474,Z4064,Z474,Z474⟩,⟨Z1490,(R Z5227 u87 87),Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z5708,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2975,(R (R Z7206 u74 74) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4423 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5337 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z5820,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3195 128),(R Z7588 u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1035,Z4572,Z1035,Z1035⟩,⟨Z1888,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1888,Z1888⟩,⟨Z2669,Z6438,Z2669,Z2669⟩,⟨Z3489,(R Z7791 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z187,Z3769,Z187,Z187⟩,⟨Z1394,Z4996,Z1394,Z1394⟩,⟨(R Z2099 u72 72),(R (R Z5623 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,Z6871,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),Z4193,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1543 u14 14),(R (R Z5244 u26 26) u90 90),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2299 45),Z5736,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z7424 u24 24),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z936,(R (R Z4444 u26 26) u90 90),Z936,Z936⟩,⟨Z1771,Z5382,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z5850,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 (R Z3311 u127 127) 128),(R Z7647 u24 24),(R u128 (R Z3311 u127 127) 128),(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨(R Z1091 u87 87),Z4638,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1967 u6 6),(R Z5533 u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2693 49),Z6542,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1102,Z4668,Z1102,Z1102⟩,⟨(R u70 Z1979 70),(R Z5540 u87 87),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2714 113),(R Z6580 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3795,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1403,Z5004,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5629 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),Z7068,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z568,(R (R Z4203 u26 26) u90 90),Z568,Z568⟩,⟨Z1574,Z5253,Z1574,Z1574⟩,⟨(R u45 Z2309 45),Z5754,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R Z7429 u24 24),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z959,(R (R Z4451 u26 26) u90 90),Z959,Z959⟩,⟨Z1778,Z5395,Z1778,Z1778⟩,⟨(R u113 Z2555 113),Z5866,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u128 Z3316 128),(R (R Z7653 u24 24) u94 94),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1166,Z4928,Z1166,Z1166⟩,⟨Z2034,(R Z5566 u87 87),Z2034,Z2034⟩,⟨Z2754,Z6744,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z303 8),Z3835,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1431,Z5033,Z1431,Z1431⟩,⟨(R u43 Z2212 43),(R (R Z5650 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2880 128),(R Z7108 u24 24),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4248,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u63 Z1590 63),Z5281,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5774,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3093,Z7483,Z3093,Z3093⟩⟩,⟨⟨Z998,Z4484,Z998,Z998⟩,⟨Z1840,(R (R Z5435 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z6160,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3351,(R Z7675 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨(R u8 Z2056 8),(R (R Z5593 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2780,Z6812,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z360 8),Z3877,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1464,Z5211,Z1464,Z1464⟩,⟨(R u107 Z2235 107),Z5684,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2946,Z7148,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4378 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5307,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z5800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,Z7558,Z3158,Z3158⟩⟩,⟨⟨Z1023,Z4541,Z1023,Z1023⟩,⟨Z1875,Z5489,Z1875,Z1875⟩,⟨Z2654,(R Z6402 u24 24),Z2654,Z2654⟩,⟨Z3433,Z7764,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z156,Z3735,Z156,Z156⟩,⟨Z1368,(R (R Z4981 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2078,(R (R Z5611 u26 26) u90 90),Z2078,Z2078⟩,⟨(R u63 Z2805 63),(R Z6850 u94 94),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z512,(R (R Z4072 u26 26) u90 90),Z512,Z512⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5232 u87 87),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u43 Z2251 43),Z5714,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2989,(R (R Z7234 u24 24) u74 74),Z2989,Z2989⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4429 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5344 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z5830,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),Z7619,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1040,Z4592,Z1040,Z1040⟩,⟨(R u109 Z1924 109),(R (R (R Z5517 u26 26) u87 87) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z6466 u24 24),Z2674,Z2674⟩,⟨Z3498,Z7805,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u70 Z1124 70),Z4688,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1988 70),(R Z5545 u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2725 113),Z6608,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3810,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1409,Z5012,Z1409,Z1409⟩,⟨Z2155,(R (R Z5634 u26 26) u90 90),Z2155,Z2155⟩,⟨(R (R Z2865 u24 24) u64 64),Z7082,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4207,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1578,Z5259,Z1578,Z1578⟩,⟨(R u109 Z2319 109),Z5758,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3061,(R Z7444 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z971,(R (R Z4455 u26 26) u90 90),Z971,Z971⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨Z2574,(R Z5994 u94 94),Z2574,Z2574⟩,⟨Z3320,(R (R Z7657 u24 24) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z4933,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2043,(R Z5570 u87 87),Z2043,Z2043⟩,⟨Z2762,Z6783,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z309 8),Z3847,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1437 u26 26),Z5042,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2222 43),Z5660,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2885,(R Z7113 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z724,(R (R Z4317 u26 26) u90 90),Z724,Z724⟩,⟨Z1601,Z5286,Z1601,Z1601⟩,⟨(R (R Z2456 u47 47) u64 64),Z5780,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3105,(R (R Z7503 u24 24) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1005,Z4492,Z1005,Z1005⟩,⟨Z1853,(R (R Z5439 u26 26) u90 90),Z1853,Z1853⟩,⟨Z2628,(R Z6206 u74 74),Z2628,Z2628⟩,⟨Z3392,(R Z7680 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1292,(R Z4967 u87 87),Z1292,Z1292⟩,⟨Z2060,(R (R Z5598 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2784,(R Z6821 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3882,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1468,Z5219,Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z5690,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2958,Z7159,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4404 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u128 Z1660 128),(R (R (R Z5327 u26 26) u87 87) u90 90),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2509 113),Z5808,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),(R Z7570 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,Z4558,Z1028,Z1028⟩,⟨Z1881,Z5497,Z1881,Z1881⟩,⟨Z2662,(R Z6414 u94 94),Z2662,Z2662⟩,⟨Z3460,(R Z7777 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1387,(R (R Z4985 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2086,(R (R Z5615 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2819,Z6856,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z525 43),Z4090,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1521,(R (R Z5237 u26 26) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2271 107),Z5721,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2996 u90 90),(R (R Z7262 u74 74) u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z921,(R (R Z4433 u26 26) u90 90),Z921,Z921⟩,⟨Z1748,(R (R Z5348 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u49 Z2527 49),Z5839,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3303 128),Z7627,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z1064,Z4612,Z1064,Z1064⟩,⟨Z1939,(R Z5522 u87 87),Z1939,Z1939⟩,⟨Z2678,(R Z6476 u24 24),Z2678,Z2678⟩,⟨Z3506,Z7833,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1137 70),Z4712,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z2017 u47 47),(R Z5549 u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2737,Z6658,Z2737,Z2737⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3823,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1413,Z5018,Z1413,Z1413⟩,⟨Z2178,(R (R Z5639 u26 26) u90 90),Z2178,Z2178⟩,⟨(R u128 Z2871 128),Z7091,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z597 80),Z4220,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u63 Z1582 63),Z5269,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2325 109),Z5764,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),(R Z7457 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4459 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5425 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z6006,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3324,(R Z7663 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1242,(R (R Z4939 u26 26) u90 90),Z1242,Z1242⟩,⟨Z2048,(R Z5579 u87 87),Z2048,Z2048⟩,⟨Z2769,Z6793,Z2769,Z2769⟩⟩,⟨⟨Z341,Z3860,Z341,Z341⟩,⟨Z1447,Z5048,Z1447,Z1447⟩,⟨(R u107 Z2226 107),Z5667,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2902 49),Z7131,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4324,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1621 u127 127),Z5290,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z5789,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7509 u24 24),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R Z1015 u24 24),Z4506,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1862,Z5451,Z1862,Z1862⟩,⟨Z2645,(R Z6304 u24 24),Z2645,Z2645⟩,⟨Z3397,(R Z7734 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1302 u90 90),(R Z4971 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2064 8),(R (R Z5602 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u63 Z2789 63),(R Z6825 u24 24),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,(R Z5224 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z5699,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2971 u26 26),Z7164,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4416 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5333 u87 87),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u113 Z2513 113),Z5814,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3184 u64 64),(R Z7574 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1032,Z4569,Z1032,Z1032⟩,⟨Z1885,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1885,Z1885⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3465,(R Z7784 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z177,Z3764,Z177,Z177⟩,⟨Z1391,(R (R Z4989 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2096,(R (R Z5620 u26 26) u90 90),Z2096,Z2096⟩,⟨(R (R Z2837 u87 87) u127 127),Z6866,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4108,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5241 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),Z5730,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7402 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z932,(R (R Z4438 u26 26) u90 90),Z932,Z932⟩,⟨Z1756,Z5361,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z5844,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3307 128),(R (R Z7643 u24 24) u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z1077,Z4628,Z1077,Z1077⟩,⟨Z1964,(R Z5529 u87 87),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z6484 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1160,(R Z4923 u87 87),Z1160,Z1160⟩,⟨(R Z2022 u47 47),(R Z5559 u87 87),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2749,Z6694,Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3829,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1421,Z5027,Z1421,Z1421⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5644 u26 26) u90 90),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2876,Z7099,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z610 80),Z4236,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1586,Z5274,Z1586,Z1586⟩,⟨(R u45 Z2332 45),Z5769,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3087,Z7474,Z3087,Z3087⟩⟩,⟨⟨Z991,Z4472,Z991,Z991⟩,⟨(R u107 Z1828 107),(R (R Z5431 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),(R Z6124 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3328,(R Z7669 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1250 u72 72) u87 87),Z4947,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2052,(R (R Z5589 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2774,Z6803,Z2774,Z2774⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3868,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1459,Z5198,Z1459,Z1459⟩,⟨(R u107 Z2230 107),Z5674,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R Z7140 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,Z5300,Z1625,Z1625⟩,⟨(R u49 Z2491 49),Z5794,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3141 109),Z7552,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1019,Z4524,Z1019,Z1019⟩,⟨Z1867,Z5476,Z1867,Z1867⟩,⟨Z2650,Z6328,Z2650,Z2650⟩,⟨Z3415,Z7742,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3713,Z139,Z139⟩,⟨Z1360,(R Z4976 u87 87),Z1360,Z1360⟩,⟨(R u8 Z2068 8),(R (R Z5606 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2797,Z6842,Z2797,Z2797⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4068 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1503,(R Z5228 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z5709,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R (R Z7215 u24 24) u74 74),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4425 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5340 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),Z5821,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7599 u94 94),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z1036,Z4576,Z1036,Z1036⟩,⟨Z1889,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1889,Z1889⟩,⟨Z2670,Z6442,Z2670,Z2670⟩,⟨Z3491,Z7797,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3773,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1395,Z4997,Z1395,Z1395⟩,⟨(R Z2100 u72 72),(R (R Z5625 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z6872,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z557 107),Z4195,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5245 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2300 45),Z5739,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R (R Z7425 u24 24) u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z941,(R (R Z4446 u26 26) u90 90),Z941,Z941⟩,⟨Z1772,Z5384,Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z5854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 (R Z3312 u127 127) 128),(R Z7648 u24 24),(R u128 (R Z3312 u127 127) 128),(R u128 (R Z3312 u127 127) 128)⟩⟩,⟨⟨Z1093,Z4640,Z1093,Z1093⟩,⟨(R Z1969 u6 6),(R Z5535 u87 87),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2694 49),Z6546,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,Z4676,Z1104,Z1104⟩,⟨Z1981,(R Z5542 u87 87),Z1981,Z1981⟩,⟨(R u113 Z2718 113),(R Z6586 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1404,Z5006,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5630 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7073 u94 94),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4204 u26 26) u90 90),Z579,Z579⟩,⟨Z1575,Z5255,Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z5755,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),(R Z7430 u24 24),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z960,(R (R Z4452 u26 26) u90 90),Z960,Z960⟩,⟨Z1779,Z5398,Z1779,Z1779⟩,⟨(R u113 Z2556 113),Z5978,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,(R (R Z7654 u24 24) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z4929,Z1167,Z1167⟩,⟨Z2035,(R Z5567 u87 87),Z2035,Z2035⟩,⟨Z2756,Z6745,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z305 8),Z3840,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1432,Z5034,Z1432,Z1432⟩,⟨(R u43 Z2213 43),Z5653,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2881 128),(R (R Z7109 u24 24) u94 94),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4262 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u63 Z1591 63),Z5282,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5775,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 Z3096 128),(R Z7489 u24 24),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z999,Z4485,Z999,Z999⟩,⟨Z1849,(R (R Z5436 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z6182 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3352,(R Z7676 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1275 u26 26),Z4963,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2057,(R (R Z5594 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2781,Z6815,Z2781,Z2781⟩⟩,⟨⟨(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),Z3878,(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u6 6) 8) u16 16) u24 24)⟩,⟨(R Z1465 u90 90),Z5216,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2236 107),Z5685,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2947,Z7149,Z2947,Z2947⟩⟩,⟨⟨(R u80 Z809 80),(R Z4380 u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5308,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z5802,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3165,Z7561,Z3165,Z3165⟩⟩,⟨⟨Z1025,Z4543,Z1025,Z1025⟩,⟨Z1876,Z5491,Z1876,Z1876⟩,⟨Z2659,(R Z6404 u24 24),Z2659,Z2659⟩,⟨Z3434,(R Z7770 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3756,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1369,(R (R Z4982 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2080,(R (R Z5612 u26 26) u90 90),Z2080,Z2080⟩,⟨(R u63 Z2807 63),(R Z6851 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u43 Z519 43),Z4080,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5233 u87 87),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u43 Z2252 43),Z5715,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2993,(R (R Z7248 u74 74) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z906,(R (R Z4430 u26 26) u90 90),Z906,Z906⟩,⟨Z1731,(R (R Z5345 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z5833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7620,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨Z1041,Z4596,Z1041,Z1041⟩,⟨(R u109 Z1930 109),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2675,(R Z6470 u24 24),Z2675,Z2675⟩,⟨Z3500,Z7818,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1127 70),Z4696,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1990 u110 110),(R Z5546 u87 87),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2726 113),Z6616,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5013,Z1410,Z1410⟩,⟨Z2175,(R (R Z5635 u26 26) u90 90),Z2175,Z2175⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7083 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4208,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 Z1579 63),Z5265,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2320 109),Z5759,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3067,Z7451,Z3067,Z3067⟩⟩,⟨⟨Z982,(R (R Z4456 u26 26) u90 90),Z982,Z982⟩,⟨Z1784,Z5410,Z1784,Z1784⟩,⟨Z2575,Z5998,Z2575,Z2575⟩,⟨Z3321,(R (R Z7658 u24 24) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),Z4934,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2044,(R Z5572 u87 87),Z2044,Z2044⟩,⟨Z2763,(R Z6784 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z310 8),Z3854,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1444,Z5044,Z1444,Z1444⟩,⟨(R u43 Z2223 43),Z5664,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u128 Z2886 128),(R Z7114 u24 24),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z736,(R (R Z4318 u26 26) u90 90),Z736,Z736⟩,⟨Z1610,Z5287,Z1610,Z1610⟩,⟨(R (R Z2457 u16 16) u47 47),Z5783,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7506 u24 24),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z1009,Z4496,Z1009,Z1009⟩,⟨Z1856,(R (R Z5440 u26 26) u90 90),Z1856,Z1856⟩,⟨Z2633,(R Z6218 u74 74),Z2633,Z2633⟩,⟨Z3393,(R Z7682 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1293,(R Z4968 u87 87),Z1293,Z1293⟩,⟨Z2061,(R (R Z5599 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2785,(R Z6822 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),Z3883,(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24),(R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24)⟩,⟨Z1469,Z5220,Z1469,Z1469⟩,⟨(R u107 Z2240 107),Z5691,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2960,Z7160,Z2960,Z2960⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4408 u87 87),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5329 u87 87),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2510 113),Z5809,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),(R Z7571 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1029,Z4560,Z1029,Z1029⟩,⟨Z1882,Z5500,Z1882,Z1882⟩,⟨Z2663,Z6418,Z2663,Z2663⟩,⟨Z3462,(R Z7778 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3761,Z165,Z165⟩,⟨Z1388,(R (R Z4986 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2087,(R (R Z5617 u26 26) u90 90),Z2087,Z2087⟩,⟨(R Z2834 u127 127),Z6857,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u43 Z531 43),Z4092,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1523,(R (R Z5238 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2272 107),Z5722,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2997 u90 90),(R Z7279 u74 74),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z922,(R (R Z4434 u26 26) u90 90),Z922,Z922⟩,⟨Z1749,(R (R Z5349 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z5840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3304 128),(R Z7633 u24 24),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z1065,Z4614,Z1065,Z1065⟩,⟨Z1943,(R Z5525 u87 87),Z1943,Z1943⟩,⟨Z2679,(R Z6478 u24 24),Z2679,Z2679⟩,⟨Z3510,Z7834,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1140 70),Z4716,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2018 u47 47),(R Z5551 u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2745,Z6662,Z2745,Z2745⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3825,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1418,Z5019,Z1418,Z1418⟩,⟨Z2195,(R (R Z5640 u26 26) u90 90),Z2195,Z2195⟩,⟨Z2873,Z7092,Z2873,Z2873⟩⟩,⟨⟨Z599,Z4222,Z599,Z599⟩,⟨Z1583,Z5270,Z1583,Z1583⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z5765,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u128 Z3079 128),(R Z7458 u94 94),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z986,(R (R Z4460 u26 26) u90 90),Z986,Z986⟩,⟨(R u107 Z1818 107),(R Z5426 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6014,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3325,(R Z7664 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3649,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1245,Z4943,Z1245,Z1245⟩,⟨Z2049,(R Z5584 u87 87),Z2049,Z2049⟩,⟨Z2771,(R Z6794 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨Z1448,Z5049,Z1448,Z1448⟩,⟨(R u107 Z2227 107),Z5668,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2916,Z7134,Z2916,Z2916⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4352,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5292,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z5791,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7522 u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨Z1016,Z4508,Z1016,Z1016⟩,⟨Z1863,Z5461,Z1863,Z1863⟩,⟨Z2646,(R Z6314 u94 94),Z2646,Z2646⟩,⟨Z3399,(R Z7737 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1304 u90 90),(R Z4972 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2065 8),(R (R Z5603 u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u63 Z2792 63),(R Z6826 u24 24),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z3918 u87 87),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1487,(R Z5225 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2244 43),Z5700,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2972 u26 26),Z7167,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4421 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5335 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u113 Z2514 113),Z5818,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3185 128),(R Z7575 u24 24),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z1033,Z4570,Z1033,Z1033⟩,⟨Z1886,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1886,Z1886⟩,⟨Z2667,Z6430,Z2667,Z2667⟩,⟨Z3467,(R Z7787 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z182,Z3765,Z182,Z182⟩,⟨Z1392,Z4992,Z1392,Z1392⟩,⟨(R Z2097 u72 72),(R (R Z5621 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R Z2838 u87 87) u127 127),Z6869,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4112,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1541 u26 26),(R (R Z5242 u26 26) u90 90),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2277 107),Z5732,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3009 43),(R Z7411 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4440 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1768,Z5377,Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z5845,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3308 128),(R Z7644 u24 24),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R Z1089 u87 87),Z4632,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1965 u6 6),(R Z5530 u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2688 49),(R Z6486 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z4924 u26 26) u90 90),Z1161,Z1161⟩,⟨Z2025,(R Z5561 u87 87),Z2025,Z2025⟩,⟨Z2750,Z6735,Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3830,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1422,Z5029,Z1422,Z1422⟩,⟨(R Z2205 u74 74),(R (R Z5645 u26 26) u90 90),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u128 Z2877 128),Z7101,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z611,Z4240,Z611,Z611⟩,⟨(R u63 Z1587 63),Z5275,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2334 45),Z5770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3089 128),Z7475,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z992,Z4474,Z992,Z992⟩,⟨(R u107 Z1830 107),(R (R Z5432 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6130,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,(R Z7670 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1251 u72 72) u87 87),Z4949,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u8 Z2053 8),(R (R Z5590 u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2775,(R Z6806 u24 24),Z2775,Z2775⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3873,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1460 u90 90),Z5199,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2232 107),Z5677,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z7141 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4371 u26 26) u87 87) u90 90),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1626,Z5301,Z1626,Z1626⟩,⟨(R u49 Z2495 49),Z5797,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3150 109),Z7553,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1020,Z4532,Z1020,Z1020⟩,⟨Z1870,Z5478,Z1870,Z1870⟩,⟨Z2651,Z6334,Z2651,Z2651⟩,⟨Z3417,Z7754,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨Z1361,(R Z4977 u87 87),Z1361,Z1361⟩,⟨(R u8 Z2069 8),(R (R Z5608 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u63 Z2801 63),Z6843,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4069 u26 26) u90 90),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1505,(R Z5229 u87 87),Z1505,Z1505⟩,⟨(R u43 Z2248 43),Z5710,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2983,(R (R Z7218 u74 74) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4426 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5341 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),Z5825,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R Z7601 u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨Z1037,Z4580,Z1037,Z1037⟩,⟨Z1890,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1890,Z1890⟩,⟨Z2671,(R (R Z6458 u24 24) u94 94),Z2671,Z2671⟩,⟨Z3493,Z7798,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3774,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1398,Z4999,Z1398,Z1398⟩,⟨(R Z2101 u72 72),(R (R Z5626 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z6875,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),(R Z4200 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5247,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z5744,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3028 107),(R Z7426 u24 24),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z954,(R (R Z4448 u26 26) u90 90),Z954,Z954⟩,⟨Z1773,Z5387,Z1773,Z1773⟩,⟨(R u113 Z2552 113),Z5857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u128 (R Z3313 u127 127) 128),(R Z7649 u24 24),(R u128 (R Z3313 u127 127) 128),(R u128 (R Z3313 u127 127) 128)⟩⟩,⟨⟨(R Z1094 u87 87),Z4644,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u70 Z1973 70),(R Z5537 u87 87),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2708 113),Z6554,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3555⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32421 ok32421)
