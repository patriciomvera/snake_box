import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s27953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544059948) (lf 57349) (lf 57349)) (node (lf 720663361889681550) (lf 1044938476770623496) (lf 720663361889681550) (lf 720663361889681550)) (lf 5302198343) (lf 16040943819)) (node (node (lf 79790579942186610048679940) (lf 810731504132325400) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524453) (lf 882808890587643918) (lf 12416524453) (lf 12416524453)) (lf 130306960629957) (lf 16577798329)) (node (node (lf 87420906365063) (lf 109963242962996) (lf 87420906365063) (lf 87420906365063)) (node (lf 7718002739) (lf 114361155977266) (lf 7718002739) (lf 7718002739)) (lf 2023575) (lf 3359007)) (node (node (lf 1237015) (lf 116012436766762) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 846777896424374314) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3359063))) (node (node (node (lf 1335443) (lf 13825761358) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 846758103201513484) (lf 1400995) (lf 1400995)) (lf 12101532535098123534404) (lf 130307833036972)) (node (node (lf 110512261243017) (lf 954855485616750620) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234443) (lf 1071944682177413140) (lf 11611234443) (lf 11611234443)) (lf 113813078204559) (lf 1711436586065690716)) (node (node (lf 149534722342924) (lf 112163608428616) (lf 149534722342924) (lf 149534722342924)) (node (lf 64324987412501) (lf 134153036365940) (lf 64324987412501) (lf 64324987412501)) (lf 1810635) (lf 3326247)) (node (node (lf 10330573028832560988180) (lf 129756533751916) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528610995) (lf 1062952878501363768) (lf 138001528610995) (lf 138001528610995)) (lf 15906676933) (lf 3211625))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 846767998806310924) (lf 99517413499013) (lf 99517413499013)) (lf 1044945627757707400) (lf 7852679219)) (node (node (lf 10403045515) (lf 98966650126366) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 801730904363253796) (lf 130303739125925) (lf 130303739125925)) (lf 941365585509941392) (lf 3326211)) (node (node (lf 7674566190327676371080) (lf 14228095060) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702322573461) (lf 8781397866791225835556) (lf 134702322573461) (lf 134702322573461)) (lf 1810645) (lf 3391803)) (node (node (lf 828750302635262088) (lf 828750301493657608) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228341791) (lf 127557309005928) (lf 4228341791) (lf 4228341791)) (lf 16040911047) (lf 3342709))) (node (node (node (lf 13355786375) (lf 9664708624) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 1062963870664851468) (lf 57727112241189) (lf 57727112241189)) (lf 59928551661581) (lf 16443662549)) (node (node (lf 112709673787525) (lf 113260972589096) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564839) (lf 1044926383753330726) (lf 1564839) (lf 1564839)) (lf 9003002017000365523092) (lf 3522833)) (node (node (lf 83418980732527781374738436) (lf 116012436520972) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 8781695104366632828964) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 106994141370981130044981282) (lf 3244363)) (node (node (lf 10478164980977407000588) (lf 846767998537875464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 97926681115941660810297348) (lf 128108608430249) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087703092) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 936853185225015304) (lf 855771350710796430) (lf 855771350710796430)) (lf 98531217785703672605851654) (lf 68727060930661)) (node (node (lf 110510650499207) (lf 113259898847256) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447385737) (lf 936853185627668494) (lf 128104447385737) (lf 128104447385737)) (lf 8117504253868195217548) (lf 1908921)) (node (node (lf 13892722831) (lf 12080513076) (lf 13892722831) (lf 13892722831)) (node (lf 133603213615283) (lf 103366442352696) (lf 133603213615283) (lf 133603213615283)) (lf 5973286937) (lf 3490079)) (node (node (lf 253975) (lf 116012436881464) (lf 253975) (lf 253975)) (node (lf 1531963) (lf 1044938479052324906) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 3539287))) (node (node (node (lf 872488965) (lf 14228414548) (lf 872488965) (lf 872488965)) (node (lf 24741763391493) (lf 765699906978791436) (lf 24741763391493) (lf 24741763391493)) (lf 12101532535098123517960) (lf 69826572574823)) (node (node (lf 7379454317793297612932) (lf 12080021532) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 846774596413046804) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1071971074416623758) (lf 14093884496544902398014)) (node (node (lf 88520417992845) (lf 13422788680) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987297813) (lf 1044942876427747396) (lf 64324987297813) (lf 64324987297813)) (lf 2056403) (lf 3244331)) (node (node (lf 88520954929301) (lf 936825697433911304) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029098) (lf 936856486981173304) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15369543845) (lf 3285391))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 846777894411108364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5302231115) (lf 16846315699)) (node (node (lf 1155085) (lf 113260301500446) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 882795697656070180) (lf 12684992653) (lf 12684992653)) (lf 1990867) (lf 3211529)) (node (node (lf 10403094675) (lf 1032316) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 936849888569131044) (lf 101716973625493) (lf 101716973625493)) (lf 1040479) (lf 3178821)) (node (node (lf 1946378251) (lf 1044923083607834632) (lf 1946378251) (lf 1946378251)) (node (lf 12819325087) (lf 1062977068025610344) (lf 12819325087) (lf 12819325087)) (lf 1908841) (lf 3219847))) (node (node (node (lf 11208417415) (lf 918817891967795224) (lf 11208417415) (lf 11208417415)) (node (lf 31338833158153) (lf 747685508603494414) (lf 31338833158153) (lf 31338833158153)) (lf 12249124504285601153036) (lf 16443416757)) (node (node (lf 918813498284261508) (lf 11275321384) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1958079) (lf 828755800662409258) (lf 1958079) (lf 1958079)) (lf 729111) (lf 3375385)) (node (node (lf 99516071190675) (lf 950360686377500692) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986470969) (lf 936849888703348774) (lf 7986470969) (lf 7986470969)) (lf 1876163) (lf 3457357)) (node (node (lf 1279072873654419468) (lf 8781397851398063046664) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 112713432342661) (lf 15638012073) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 1062963870396416008) (lf 10805780625) (lf 10805780625)) (lf 15503843527) (lf 68726792233005)) (node (node (lf 84122371432581) (lf 10201579544) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118005452542083208) (lf 747685509006147604) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8707854109071898083468) (lf 8389615675)) (node (node (lf 10671480967) (lf 7822320306140008218676) (lf 10671480967) (lf 10671480967)) (node (lf 8929061900174174208146) (lf 1044936279357980728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 680011) (lf 3227941)) (node (node (lf 10671546515) (lf 14161674428) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124557991190806554) (lf 846777896961245234) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7852564549) (lf 3539291))) (node (node (node (lf 2483134469) (lf 1335408) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 882793497290637324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 114912455614601) (lf 16040911055)) (node (node (lf 2885787659) (lf 13825064988) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 114361826967572) (lf 59926403964941) (lf 59926403964941)) (lf 114912858316945) (lf 3162371)) (node (node (lf 88520417976457) (lf 13691125836) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973740197) (lf 129756332032108) (lf 101716973740197) (lf 101716973740197)) (lf 2056347) (lf 3162419)) (node (node (lf 88520954912905) (lf 936826796945555464) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399665325) (lf 882809993186279486) (lf 103916399665325) (lf 103916399665325)) (lf 7047274535) (lf 3457393))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 882808890453426188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15772262603) (lf 68727329415221)) (node (node (lf 24740957921293) (lf 10604232734) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 1071946882005975076) (lf 130304812884133) (lf 130304812884133)) (lf 102762974726248130400632900) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 87970057707528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 882808892064038948) (lf 134702859460773) (lf 134702859460773)) (lf 1712289) (lf 3342661)) (node (node (lf 3959644171) (lf 6789140484234552836104) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 936856487383826494) (lf 614467) (lf 614467)) (lf 13282160193960349040712) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 6641584554839210524696) (lf 13745036271623) (lf 13745036271623)) (node (lf 10920940896786378440712) (lf 846766899428884494) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 114912724082829) (lf 1040503)) (node (node (lf 918828891648401540) (lf 109962706092076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1417385) (lf 114360619106346) (lf 1417385) (lf 1417385)) (lf 581655) (lf 3490073)) (node (node (lf 117108257235077) (lf 116009483894820) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544570589206) (lf 114361827115046) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 1892547) (lf 3440975)) (node (node (lf 10551960982613777399830) (lf 936846588155150344) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 125908377247941) (lf 7315742795) (lf 286748)))) (node (node (node (node (lf 1335431) (lf 13691543628) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 9003056017858387312648) (lf 352291) (lf 352291)) (lf 57729259987013) (lf 130307497500845)) (node (node (lf 110512261111941) (lf 10603446300) (lf 110512261111941) (lf 110512261111941)) (node (lf 10994736873683535806474) (lf 103364831641620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 12322848423038629232654) (lf 138004951548090)) (node (node (lf 7600770206283894702214) (lf 116560715481146) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638579221) (lf 13960183968) (lf 31339638579221) (lf 31339638579221)) (lf 614427) (lf 3162407)) (node (node (lf 31337759301653) (lf 130856045215854) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 1098981675117740082) (lf 103916399648939) (lf 103916399648939)) (lf 16443580645) (lf 3195235))) (node (node (node (lf 4630814725) (lf 1597564) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 1098966279404814348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 128106595131529) (lf 202317723713644)) (node (node (lf 9597722763) (lf 1032220) (lf 9597722763) (lf 9597722763)) (node (lf 12684992683) (lf 1062963871201722388) (lf 12684992683) (lf 12684992683)) (lf 14027432137) (lf 3252619)) (node (node (lf 14026940557) (lf 13825343566) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995733) (lf 6789149506826970382372) (lf 103915996995733) (lf 103915996995733)) (lf 6241820701) (lf 3408183)) (node (node (lf 720660063086346376) (lf 738678308946083848) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685099180) (lf 114362364166212) (lf 12685099180) (lf 12685099180)) (lf 16040927463) (lf 3178869))) (node (node (node (lf 4765048839) (lf 113259361976336) (lf 4765048839) (lf 4765048839)) (node (lf 1035920284480454790) (lf 1071960074803331084) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8634004080183119200394) (lf 13724936101522781798452)) (node (node (lf 81000834017446539126980612) (lf 7822230227550390878248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400999) (lf 828753601639153702) (lf 1400999) (lf 1400999)) (lf 1098999269653364932) (lf 3408145)) (node (node (lf 46731190542357) (lf 950363984107126792) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 1071960076413943844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 942181) (lf 3424585)) (node (node (lf 12550627475) (lf 936838891573641224) (lf 12550627475) (lf 12550627475)) (lf 1613893) (lf 13282160193960348811304) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 98966247473176) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524455) (lf 846770197963816974) (lf 12416524455) (lf 12416524455)) (lf 114912724033677) (lf 16577896681)) (node (node (lf 43432789811215) (lf 11543642156) (lf 43432789811215) (lf 43432789811215)) (node (lf 11544101008) (lf 1098971778305130538) (lf 11544101008) (lf 11544101008)) (lf 2023635) (lf 3440925)) (node (node (lf 954846693886673028) (lf 116011094540324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 1098981674312433702) (lf 3825639449) (lf 3825639449)) (lf 1925283) (lf 3424597)) (node (node (lf 88521357615255) (lf 8707691939896383438856) (lf 88521357615255) (lf 88521357615255)) (lf 8412634141899923931268) (lf 16846266603) (lf 10940039198))))) (node (node (node (node (node (lf 548869) (lf 13087637548) (lf 548869) (lf 548869)) (node (lf 855771900802187414) (lf 1062952875280138248) (lf 855771900802187414) (lf 855771900802187414)) (lf 4899528711) (lf 9224444023324234301610)) (node (node (lf 79791760605864921497911300) (lf 102264782405656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 114361826918414) (lf 11342749833) (lf 11342749833)) (lf 130305886822541) (lf 2007273)) (node (node (lf 113809185431687) (lf 112162266251316) (lf 113809185431687) (lf 113809185431687)) (node (lf 63225878437907) (lf 1044932980823097394) (lf 63225878437907) (lf 63225878437907)) (lf 135254024700054) (lf 3408159)) (node (node (lf 2080579607) (lf 116011094655026) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 855787294702420010) (lf 12416622745) (lf 12416622745)) (lf 7315726437) (lf 3408215))) (node (node (node (lf 1597587) (lf 13825065027) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 936830095748923404) (lf 1466531) (lf 1466531)) (lf 12101460469257547055112) (lf 130307430383788)) (node (node (lf 6198790635083801870468) (lf 92367298560028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 1098966279941685268) (lf 129205167038635) (lf 129205167038635)) (lf 1071971074416656582) (lf 14020088513050675347548)) (node (node (lf 149534722342920) (lf 113263120072776) (lf 149534722342920) (lf 149534722342920)) (node (lf 31339638464533) (lf 882809991307231294) (lf 31339638464533) (lf 31339638464533)) (lf 2056413) (lf 3424553)) (node (node (lf 84628054252196339615170568) (lf 720652915320127496) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 1071960077756121144) (lf 102816351084699) (lf 102816351084699)) (lf 15906676901) (lf 3309929))) (node (node (node (lf 10000375941) (lf 7822104113566684741648) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 936839991353720844) (lf 125906229502117) (lf 125906229502117)) (lf 1044949476249747592) (lf 16846332147)) (node (node (lf 13624270987) (lf 102265185058846) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 828752502127525924) (lf 12684992677) (lf 12684992677)) (lf 696403) (lf 3350935)) (node (node (lf 1204243) (lf 14228111444) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 846770199440212004) (lf 103916265447589) (lf 103916265447589)) (lf 1810637) (lf 3522875)) (node (node (lf 1269787) (lf 103364831543304) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 129756332261484) (lf 8523341883) (lf 8523341883)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 10134610055) (lf 7822320286348798918672) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 1071971069919608844) (lf 31338833174537) (lf 31338833174537)) (lf 12249124504285601153092) (lf 16443662517)) (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368207) (lf 1062940782262845478) (lf 1368207) (lf 1368207)) (lf 729171) (lf 3178773)) (node (node (lf 83418980840614172431630340) (lf 103363623149582) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228325427) (lf 846770199574429734) (lf 4228325427) (lf 4228325427)) (lf 1892581) (lf 3293515)) (node (node (lf 1279072873654468628) (lf 936839991085285384) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 97926681115943859833552900) (lf 15638241481) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 12482723875) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 8560145008904202862600) (lf 88521357598865) (lf 88521357598865)) (lf 13893181639) (lf 68727060930637)) (node (node (lf 92919001325703) (lf 116558433779736) (lf 92919001325703) (lf 92919001325703)) (node (lf 12416524425) (lf 1044949472289554446) (lf 12416524425) (lf 12416524425)) (lf 8707800064226900869260) (lf 135256306679992)) (node (node (lf 10671480971) (lf 12080611380) (lf 10671480971) (lf 10671480971)) (node (lf 837768498751226002) (lf 855785095008075832) (lf 837768498751226002) (lf 837768498751226002)) (lf 761931) (lf 3522847)) (node (node (lf 10268893331) (lf 116011228954686) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 1062952877561839658) (lf 34638576115755) (lf 34638576115755)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 1409359877) (lf 14227767363) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 801728703997820940) (lf 55528357437477) (lf 55528357437477)) (lf 114912455614661) (lf 69826572574799)) (node (node (lf 7379454317793767399558) (lf 12482723868) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 846777894947979284) (lf 1417261) (lf 1417261)) (lf 1071970524325265550) (lf 14093884496544365527102)) (node (node (lf 9731956877) (lf 13422805064) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 1062957274937262148) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1728667) (lf 3309867)) (node (node (lf 84122774184073) (lf 8707493781512778776584) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 1044949475108126776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9003074085041038983332) (lf 3375473))) (node (node (node (lf 13221666949) (lf 92368640737296) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 936849886958518284) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7181295691) (lf 9224480056519836713138)) (node (node (lf 15944059559947) (lf 116558836432926) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349229) (lf 114360216453156) (lf 15906349229) (lf 15906349229)) (lf 1728659) (lf 3293449)) (node (node (lf 12013707411) (lf 116556689277012) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8560118002699601379364) (lf 134702591025317) (lf 134702591025317)) (lf 778271) (lf 3195205)) (node (node (lf 3959660571) (lf 1062937482117349384) (lf 3959660571) (lf 3959660571)) (node (lf 12819316894) (lf 1071984267280367720) (lf 12819316894) (lf 12819316894)) (lf 62129454243913) (lf 3375485))) (node (node (node (lf 13356032135) (lf 927825091356753944) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999397) (lf 765699907113009166) (lf 57728185999397) (lf 57728185999397)) (lf 100344827939107644646129676) (lf 134705544077493)) (node (node (lf 7527046280383705464964) (lf 7822320299542938452008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1958031) (lf 103365502828586) (lf 1958031) (lf 1958031)) (lf 680007) (lf 3408153)) (node (node (lf 117108257235091) (lf 116011094409236) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228276263) (lf 8560118003799113007142) (lf 4228276263) (lf 4228276263)) (lf 1876131) (lf 3490125)) (node (node (lf 1302559) (lf 846770197561163784) (lf 1302559) (lf 1302559)) (lf 125908377215173) (lf 1049465172316979368) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 1071971069651173384) (lf 88521290481808) (lf 88521290481808)) (lf 13893165191) (lf 110016382146554406048989228)) (node (node (lf 110510650499205) (lf 7822320290746845429784) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 765699907515662356) (lf 1400875) (lf 1400875)) (lf 61028197556239) (lf 8523833403)) (node (node (lf 113810124955783) (lf 109963645616186) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 1062950677867495480) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1007699) (lf 3260709)) (node (node (lf 10671546503) (lf 127557510332520) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559987) (lf 882808893003563058) (lf 105016045559987) (lf 105016045559987)) (lf 7852564517) (lf 3318163))) (node (node (node (lf 4630618117) (lf 917571) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414894044227608610) (lf 114359947853836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 128106595147913) (lf 131407344877774)) (node (node (lf 2885804043) (lf 14227767324) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 1044938477575929876) (lf 59926403915789) (lf 59926403915789)) (lf 14027448521) (lf 3187075)) (node (node (lf 9731940489) (lf 13691224140) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 1062977066146562152) (lf 101716973740181) (lf 101716973740181)) (lf 1126020867216195738) (lf 3227955)) (node (node (lf 101715631349909) (lf 720657313366704136) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916332548268) (lf 114361961513022) (lf 103916332548268) (lf 103916332548268)) (lf 7449927751) (lf 3482023))) (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 114361826902028) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 68727329300565)) (node (node (lf 42333143965709) (lf 94569274638376) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 1098968479770247204) (lf 130303739076749) (lf 130303739076749)) (lf 102762089264516544363790356) (lf 3293453)) (node (node (lf 1220629) (lf 87970057805832) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 114361827098660) (lf 134702859460757) (lf 134702859460757)) (lf 14765654176) (lf 3211591)) (node (node (lf 10671579283) (lf 846766899026231304) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 1044949475510779966) (lf 1614019) (lf 1614019)) (lf 13282160193960349040680) (lf 3473789))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920940896786378424328) (lf 936838891976294414) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 130305886871749) (lf 2023667)) (node (node (lf 1171471) (lf 112161729380396) (lf 1171471) (lf 1171471)) (node (lf 1417361) (lf 1044928582776586282) (lf 1417361) (lf 1417361)) (lf 974871) (lf 3522841)) (node (node (lf 117110136316053) (lf 116009886548010) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544167936022) (lf 1044938478783889446) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 1892515) (lf 3457359)) (node (node (lf 10551960982613777399822) (lf 846777894142672904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 117111747289221) (lf 7315742763) (lf 1335324)))) (node (node (node (node (lf 1597575) (lf 13690830915) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 720654015100207116) (lf 417827) (lf 417827)) (lf 40136939708425) (lf 130307833233612)) (node (node (lf 92919001391241) (lf 11274616860) (lf 92919001391241) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 882793497827508244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 12322920488879339945998) (lf 14020088513050675347548)) (node (node (lf 1187857) (lf 12483166266) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 127555966599272) (lf 64325255864371) (lf 64325255864371)) (lf 1007643) (lf 3211559)) (node (node (lf 31337759285257) (lf 134154580099188) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 882808893406216248) (lf 103916399648923) (lf 103916399648923)) (lf 15638241477) (lf 3228003))) (node (node (node (lf 9463472261) (lf 1335422) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 846766899294666764) (lf 99517413531813) (lf 99517413531813)) (lf 128107132035209) (lf 202317723713640)) (node (node (lf 10403029131) (lf 954873077803057180) (lf 10403029131) (lf 10403029131)) (node (lf 11611234445) (lf 1071971070456479764) (lf 11611234445) (lf 11611234445)) (lf 114912724066449) (lf 3285391)) (node (node (lf 10805715081) (lf 13825441870) (lf 10805715081) (lf 10805715081)) (node (lf 134702859460787) (lf 846768000416923684) (lf 134702859460787) (lf 134702859460787)) (lf 8389369933) (lf 3424567)) (node (node (lf 828750302635278484) (lf 747685508200841224) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103916332548268) (lf 1044942878306795588) (lf 103916332548268) (lf 103916332548268)) (lf 16577798375) (lf 3195253))) (node (node (node (lf 9597689991) (lf 116557896908816) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1098981672567603212) (lf 1384489) (lf 1384489)) (lf 1679437) (lf 13724904574675183108148)) (node (node (lf 81000834017453136196747268) (lf 102265856147496) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1564843) (lf 103365234393126) (lf 1564843) (lf 1564843)) (lf 990909030104334484) (lf 3440913)) (node (node (lf 46730922074117) (lf 116012436488200) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002857885867424759956) (lf 1098981674178215972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 827459) (lf 3457353)) (node (node (lf 12550627467) (lf 8560027915313891016712) (lf 12550627467) (lf 12550627467)) (lf 46734412161093) (lf 13282160193960214593576) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 7379508360984463310872) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766217) (lf 846777894545326094) (lf 11342766217) (lf 11342766217)) (lf 130306960662733) (lf 16577896633)) (node (node (lf 9961376916589078724614) (lf 11543740460) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 828760198708920370) (lf 1466419) (lf 1466419)) (lf 1728663) (lf 3473693)) (node (node (lf 954862087250813074) (lf 116012436717604) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825541145) (lf 1044949473900167206) (lf 3825541145) (lf 3825541145)) (lf 1990851) (lf 3473749)) (node (node (lf 88521357615247) (lf 855787292420718600) (lf 88521357615247) (lf 88521357615247)) (lf 8412670170696942895236) (lf 15906726091) (lf 13087522846))))) (node (node (node (node (node (lf 90119) (lf 12080021539) (lf 90119) (lf 90119)) (node (lf 855771900802187406) (lf 1071960074534895624) (lf 855771900802187406) (lf 855771900802187406)) (lf 6912860231) (lf 1941613)) (node (node (lf 79791760605869319544422404) (lf 109961363914776) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 1044938477173276686) (lf 15637749925) (lf 15637749925)) (lf 130306960629901) (lf 2007225)) (node (node (lf 10671497359) (lf 113261777895476) (lf 10671497359) (lf 10671497359)) (node (lf 92487031319405306755432466) (lf 1062947379332612146) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 5973385289) (lf 3440927)) (node (node (lf 204823) (lf 116011094704184) (lf 204823) (lf 204823)) (node (lf 12416524441) (lf 882808892466692138) (lf 12416524441) (lf 12416524441)) (lf 7852597349) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 13826023502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 738678309214519308) (lf 1351717) (lf 1351717)) (lf 12101532526851584983048) (lf 1957999)) (node (node (lf 7379382255801213173892) (lf 92367432777756) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550758539) (lf 846766899831537684) (lf 12550758539) (lf 12550758539)) (lf 936862535504150670) (lf 1711436585663037532)) (node (node (lf 149534722326536) (lf 116561655005256) (lf 149534722326536) (lf 149534722326536)) (node (lf 64325255864357) (lf 1098982773421408318) (lf 64325255864357) (lf 64325255864357)) (lf 1810587) (lf 3162411)) (node (node (lf 10330573028832560988168) (lf 846753704886501384) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 1098981675520393272) (lf 138001260109995) (lf 138001260109995)) (lf 16443547845) (lf 3342697))) (node (node (node (lf 11074117765) (lf 9663905808) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 846770197829599244) (lf 125905692565637) (lf 125905692565637)) (lf 1044949476249731208) (lf 16443662515)) (node (node (lf 11476885643) (lf 109961766567966) (lf 11476885643) (lf 11476885643)) (node (lf 11611185293) (lf 103365100175396) (lf 11611185293) (lf 11611185293)) (lf 1745107) (lf 3547567)) (node (node (lf 3422724115) (lf 1015920) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447573) (lf 846774597486788644) (lf 103916265447573) (lf 103916265447573)) (lf 14832804045) (lf 3350935)) (node (node (lf 2080612379) (lf 882793497022201864) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 130855843889262) (lf 69823216705567) (lf 69823216705567)) (lf 15503777959) (lf 3449251))) (node (node (node (lf 11208351879) (lf 927820696531877904) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 846758103335731214) (lf 57728185999399) (lf 57728185999399)) (lf 12249052438445024641036) (lf 16443547861)) (node (node (lf 112711552835717) (lf 11275206696) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958055) (lf 1098969579281874982) (lf 1958055) (lf 1958055)) (lf 729159) (lf 3277077)) (node (node (lf 83418980840616371454885892) (lf 116011094360078) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825623079) (lf 846774597621006374) (lf 3825623079) (lf 3825623079)) (lf 1925349) (lf 3375437)) (node (node (lf 1279072873654468620) (lf 8560036922513145774088) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 117111747322053) (lf 15638241449) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 12483584058) (lf 1138821) (lf 1138821)) (node (lf 10805829785) (lf 936856483759947784) (lf 10805829785) (lf 10805829785)) (lf 15503794375) (lf 68727060930605)) (node (node (lf 110511187370119) (lf 10201464856) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637881001) (lf 1071971070053826574) (lf 15637881001) (lf 15637881001)) (lf 8707854109071898132620) (lf 2056315)) (node (node (lf 113810124955787) (lf 12080627764) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089973376486105250) (lf 882806692772347960) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 1007709) (lf 3178789)) (node (node (lf 10671562903) (lf 116011631607876) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 1071960076816597034) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 2483101701) (lf 14228676692) (lf 2483101701) (lf 2483101701)) (node (lf 55528894308389) (lf 828750301762093068) (lf 55528894308389) (lf 55528894308389)) (lf 128106595147973) (lf 69826438324303)) (node (node (lf 7379454317793767399556) (lf 13422362652) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 8707691946493453205524) (lf 24741897609229) (lf 24741897609229)) (lf 114912858317001) (lf 14093884494345342271550)) (node (node (lf 88520417992841) (lf 113263388508236) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363716797751741415444) (lf 1098986071956291652) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 2056395) (lf 3391789)) (node (node (lf 101715094462613) (lf 720654014831771656) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 1062963873617641528) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892455) (lf 3408241))) (node (node (node (lf 13221798021) (lf 7822176171160722800656) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 8707691942095406694412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 99740291179273090748661770) (lf 2007157)) (node (node (lf 24740152582155) (lf 10604118046) (lf 24740152582155) (lf 24740152582155)) (node (lf 15906218125) (lf 1044925284241702948) (lf 15906218125) (lf 15906218125)) (lf 1744981) (lf 3326217)) (node (node (lf 12013723795) (lf 950336496316022792) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 8707691955289546227748) (lf 134702591025301) (lf 134702591025301)) (lf 1810641) (lf 3260741)) (node (node (lf 3959676955) (lf 1098966279136378888) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 1099005865044639848) (lf 565315) (lf 565315)) (lf 62129454227529) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 83571339657240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 103364831592462) (lf 57727112224777) (lf 57727112224777)) (lf 12249124504285601103884) (lf 1103514964915290292)) (node (node (lf 918828891648401546) (lf 98967589650476) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583311) (lf 855777398426681386) (lf 16040583311) (lf 16040583311)) (lf 974931) (lf 3424537)) (node (node (lf 117110136283283) (lf 950367283447365652) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544570687510) (lf 855787294433984550) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1925351) (lf 3359055)) (node (node (lf 34636696870927) (lf 936842190108573704) (lf 34636696870927) (lf 34636696870927)) (lf 117111478853765) (lf 1925227) (lf 10201096216)))) (node (node (node (node (lf 1138823) (lf 13423370312) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 1098992667415445512) (lf 303139) (lf 303139)) (lf 8486430125394151096454) (lf 110016824868412175078228012)) (node (node (lf 92919001325701) (lf 954846691403137048) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994520700901422022666) (lf 801728704534691860) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 61028197523471) (lf 16846315707)) (node (node (lf 13892706439) (lf 112162668904506) (lf 13892706439) (lf 13892706439)) (node (lf 1482805) (lf 1098979474886524984) (lf 1482805) (lf 1482805)) (lf 679963) (lf 3309861)) (node (node (lf 711652314142883974) (lf 129754989428819) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105016045559963) (lf 114361827213362) (lf 105016045559963) (lf 105016045559963)) (lf 6778560549) (lf 3514795))) (node (node (node (lf 2483200005) (lf 1597552) (lf 2483200005) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1044923083876270092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107132035269) (lf 62129856946281)) (node (node (lf 5033287691) (lf 917532) (lf 5033287691) (lf 5033287691)) (node (lf 1351139264859242508) (lf 1062952876085444628) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 114912858284177) (lf 3195139)) (node (node (lf 10805715085) (lf 13691240524) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025331) (lf 1099005863165591656) (lf 134702591025331) (lf 134702591025331)) (lf 6241820749) (lf 3424565)) (node (node (lf 101715094446217) (lf 846758102933078024) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916332548268) (lf 1044939579771912254) (lf 103916332548268) (lf 103916332548268)) (lf 7449927719) (lf 3506545))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (node (lf 10847144904496058220550) (lf 1044938477039058956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 15772278987) (lf 68727329300533)) (node (node (lf 42334217707533) (lf 98967321215016) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884109) (lf 765703206855852070) (lf 130304812884109) (lf 130304812884109)) (lf 102762974726248130400632852) (lf 3293455)) (node (node (lf 46730922074131) (lf 950360685572194312) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322458773) (lf 1044938478649671716) (lf 134702322458773) (lf 134702322458773)) (lf 843877) (lf 3375433)) (node (node (lf 10671579275) (lf 7010501413119470108680) (lf 10671579275) (lf 10671579275)) (lf 1630403) (lf 108807456308923179341512744) (lf 3506557))) (node (node (node (lf 40134925950983) (lf 7822176175558769311768) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766245) (lf 846767998940528654) (lf 11342766245) (lf 11342766245)) (lf 130305886871693) (lf 2023655)) (node (node (lf 43431850270731) (lf 113261241024556) (lf 43431850270731) (lf 43431850270731)) (node (lf 1384593) (lf 1062942981286101034) (lf 1384593) (lf 1384593)) (lf 103367511432038938879508502) (lf 3375389)) (node (node (lf 117110136283269) (lf 14161510560) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 1062952877293404198) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 3375445)) (node (node (lf 10551960982613777367054) (lf 936849886690082824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8412670172896167502018) (lf 7449960491) (lf 548892)))) (node (node (node (node (lf 1204363) (lf 13691805772) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 846754804666581004) (lf 1351843) (lf 1351843)) (lf 57730333745221) (lf 130307833233580)) (node (node (lf 110511187435657) (lf 918826688060915740) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994736881380117200906) (lf 1044923084413141012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 12322920488879339913230) (lf 1711436586065756268)) (node (node (lf 9346855575561) (lf 12483264570) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 129754989854828) (lf 29140480991253) (lf 29140480991253)) (lf 104576584825608356753915930) (lf 3227943)) (node (node (lf 10330428896601853558792) (lf 116012436979780) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001394393267) (lf 114361827262520) (lf 138001394393267) (lf 138001394393267)) (lf 15638241445) (lf 3309923))) (node (node (node (lf 10000343173) (lf 1597566) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 7231862344203410636812) (lf 99517145063557) (lf 99517145063557)) (lf 1044949476249747652) (lf 202317723697256)) (node (node (lf 11476770955) (lf 92369580261406) (lf 11476770955) (lf 11476770955)) (node (lf 15906218155) (lf 747687708834709540) (lf 15906218155) (lf 15906218155)) (lf 14027432081) (lf 3293443)) (node (node (lf 14026940553) (lf 13825458254) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 936839992964333604) (lf 99517816152213) (lf 99517816152213)) (lf 6241755165) (lf 3522871)) (node (node (lf 828746454143238280) (lf 765699906710355976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685050028) (lf 1062957276816310340) (lf 12685050028) (lf 12685050028)) (lf 15638257863) (lf 3277173))) (node (node (node (lf 10134560903) (lf 9664593936) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 936853185493450764) (lf 31338833174565) (lf 31338833174565)) (lf 59928551710789) (lf 112434676543674628493180980)) (node (node (lf 112709673787531) (lf 109962437656616) (lf 112709673787531) (lf 112709673787531)) (node (lf 1400975) (lf 882796797167697958) (lf 1400975) (lf 1400975)) (lf 1098999269653364884) (lf 3457297)) (node (node (lf 46732801155093) (lf 87970326142988) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 8560145024297365651492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 876647) (lf 3490121)) (node (node (lf 837756402512576650) (lf 8781388844198808289288) (lf 837756402512576650) (lf 837756402512576650)) (lf 46734143692805) (lf 15638257865) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 7822230218754297856024) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749927) (lf 936849887092736014) (lf 15637749927) (lf 15637749927)) (lf 121510062301325) (lf 2023657)) (node (node (lf 87420906365067) (lf 11543756844) (lf 87420906365067) (lf 87420906365067)) (node (lf 3959857203) (lf 103366039699506) (lf 3959857203) (lf 3959857203)) (lf 2023623) (lf 3490077)) (node (node (lf 954862087049461892) (lf 116011094556710) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638497305) (lf 8781695105466144456742) (lf 31339638497305) (lf 31339638497305)) (lf 1990819) (lf 3490133)) (node (node (lf 105014166282395) (lf 882808890184990728) (lf 105014166282395) (lf 105014166282395)) (lf 8412670172895966150788) (lf 15906726059) (lf 11275624488))))) (node (node (node (node (node (lf 548883) (lf 12080930868) (lf 548883) (lf 548883)) (node (lf 855771900802154638) (lf 1098981672299167752) (lf 855771900802154638) (lf 855771900802154638)) (lf 5302181895) (lf 68727060930667)) (node (node (lf 84122371432583) (lf 112160387203096) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168319113) (lf 1062952875682791438) (lf 101716168319113) (lf 101716168319113)) (lf 8707854109071898132676) (lf 16443580601)) (node (node (lf 113810124972175) (lf 116560312827956) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816485367955) (lf 1098976176351641650) (lf 102816485367955) (lf 102816485367955)) (lf 5973385241) (lf 3473695)) (node (node (lf 188435) (lf 855785089840693304) (lf 188435) (lf 188435)) (node (lf 101716906541208) (lf 114361827147818) (lf 101716906541208) (lf 101716906541208)) (lf 7047258181) (lf 3490135))) (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 747685508469276684) (lf 29140078370853) (lf 29140078370853)) (lf 12101532535098123534344) (lf 69826572574827)) (node (node (lf 7379454313395251101828) (lf 11543085084) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15772115115) (lf 846770198366470164) (lf 15772115115) (lf 15772115115)) (lf 1071971074416656526) (lf 14093884496544902529118)) (node (node (lf 79724190736521) (lf 13422690376) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 114362363936836) (lf 64325255864341) (lf 64325255864341)) (lf 1728715) (lf 3195179)) (node (node (lf 10330573028832560971784) (lf 7231754255613330292744) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 7010609527555859234970) (lf 936853188446240824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443547813) (lf 3178861))) (node (node (node (lf 13221601413) (lf 79173158928400) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 846774595876175884) (lf 125906229436549) (lf 125906229436549)) (lf 1663051) (lf 16577880243)) (node (node (lf 7453250302387237781643) (lf 112160789856286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218149) (lf 855774099891798052) (lf 15906218149) (lf 15906218149)) (lf 1728707) (lf 3178761)) (node (node (lf 10134659219) (lf 1032304) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 846777896021721124) (lf 134702859493557) (lf 134702859493557)) (lf 778319) (lf 3547567)) (node (node (lf 1946378259) (lf 114359947821064) (lf 1946378259) (lf 1946378259)) (node (lf 8523341855) (lf 134154378772596) (lf 8523341855) (lf 8523341855)) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 13355835527) (lf 10200776728) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 738678309348737038) (lf 57727112241161) (lf 57727112241161)) (lf 12249124496039062568972) (lf 16443547829)) (node (node (lf 774698310208405636) (lf 11275305000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564815) (lf 801734202898137130) (lf 1564815) (lf 1564815)) (lf 974937) (lf 3293461)) (node (node (lf 83418980840616371656237060) (lf 116009215361044) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228325415) (lf 846777896155938854) (lf 4228325415) (lf 4228325415)) (lf 1990885) (lf 3391821)) (node (node (lf 10478164980977407000588) (lf 8707610875103090622472) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125907840344261) (lf 128108474212521) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (node (lf 10805829777) (lf 1044949471886901256) (lf 10805829777) (lf 10805829777)) (lf 13490512007) (lf 62129722466349)) (node (node (lf 110512261111943) (lf 10201563160) (lf 110512261111943) (lf 110512261111943)) (node (lf 15637749897) (lf 738678309751390228) (lf 15637749897) (lf 15637749897)) (lf 8707854107422429315212) (lf 8523849851)) (node (node (lf 13892706443) (lf 7527172400960118521908) (lf 13892706443) (lf 13892706443)) (node (lf 1089970077883973778) (lf 114361558630456) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 761883) (lf 3195173)) (node (node (lf 10268893319) (lf 13960183891) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957843482) (lf 1098981674580869162) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315693605) (lf 3490139))) (node (node (node (lf 4630585349) (lf 917539) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969221) (lf 103364831576076) (lf 55528088969221) (lf 55528088969221)) (lf 110514274869385) (lf 69826438291535)) (node (node (lf 1138699) (lf 13690830876) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 882808890990297108) (lf 59926403964965) (lf 59926403964965)) (lf 14027448525) (lf 115457101795695841518534718)) (node (node (lf 14026940559) (lf 116561923440716) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447603) (lf 127557308776552) (lf 103916265447603) (lf 103916265447603)) (lf 1663131) (lf 3457325)) (node (node (lf 88520954929289) (lf 846754804398145544) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224218816401005428890) (lf 8707908139066776682552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7449944167) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 94567664025616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 855787292689154060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13893214411) (lf 68727329415253)) (node (node (lf 15944059559941) (lf 10604216350) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460010125) (lf 1062939682751217700) (lf 103915460010125) (lf 103915460010125)) (lf 64327135043605) (lf 3178765)) (node (node (lf 12013756563) (lf 950340894362599432) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 855787294299766820) (lf 103915996881045) (lf 103915996881045)) (lf 1810593) (lf 3293509)) (node (node (lf 3959644179) (lf 6125057697579801018376) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 1099008064067895404) (lf 581699) (lf 581699)) (lf 62129453998121) (lf 3416479))) (node (node (node (lf 1122313) (lf 86871619387416) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 1071944681774759950) (lf 57728185999369) (lf 57728185999369)) (lf 130306155323595) (lf 2023543)) (node (node (lf 918828891447050372) (lf 102266124582956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 882798996190953514) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 974919) (lf 3473689)) (node (node (lf 99516071190661) (lf 114359142080532) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512781245633052694) (lf 882808892198256678) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 1990887) (lf 3408207)) (node (node (lf 10551960965571011592206) (lf 846774595607740424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 125907571875973) (lf 7449976939) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 13690830883) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 8781695088973470040072) (lf 319523) (lf 319523)) (lf 1646665) (lf 130307900154029)) (node (node (lf 110511187370117) (lf 954846692208443416) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736881380184383522) (lf 828750302298963988) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 12322920488879339946054) (lf 16846250171)) (node (node (lf 13892837519) (lf 113262180548666) (lf 13892837519) (lf 13892837519)) (node (lf 31339638579237) (lf 107764757299268) (lf 31339638579237) (lf 31339638579237)) (lf 1007691) (lf 3326245)) (node (node (lf 1253401) (lf 129756533588076) (lf 1253401) (lf 1253401)) (node (lf 138001528627387) (lf 1044938479589195826) (lf 138001528627387) (lf 138001528627387)) (lf 15906709733) (lf 3162467))) (node (node (node (lf 4630683653) (lf 1335420) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414891845003001860) (lf 1062937482385784844) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 114912455598217) (lf 1657386792662171752)) (node (node (lf 5033517067) (lf 1015836) (lf 5033517067) (lf 5033517067)) (node (lf 11611234469) (lf 1098981673104474132) (lf 11611234469) (lf 11611234469)) (lf 14027448465) (lf 3227907)) (node (node (lf 114909770817677) (lf 116562057658446) (lf 114909770817677) (lf 114909770817677)) (node (lf 103915996995749) (lf 1099008062188847212) (lf 103915996995749) (lf 103915996995749)) (lf 8389369941) (lf 3359031)) (node (node (lf 101715631349897) (lf 936830095480487944) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685099188) (lf 1071961177536184382) (lf 12685099188) (lf 12685099188)) (lf 6912794663) (lf 3539313))) (node (node (node (lf 2617368583) (lf 112159850332176) (lf 2617368583) (lf 2617368583)) (node (lf 15503515783) (lf 1062952875548573708) (lf 15503515783) (lf 15503515783)) (lf 13893197963) (lf 68727329169461)) (node (node (lf 42334217805837) (lf 7527082322370501181480) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 801732003874881574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 134704470204565) (lf 3375377)) (node (node (lf 29139004497941) (lf 116011094310920) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 1062952877159186468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 876645) (lf 3408201)) (node (node (lf 12550660251) (lf 7231862342004387381256) (lf 12550660251) (lf 12550660251)) (lf 1663171) (lf 13282128667113555558440) (lf 3539325))) (node (node (node (lf 13745036271621) (lf 94568200896536) (lf 13745036271621) (lf 13745036271621)) (node (lf 92919941079177) (lf 936839991487938574) (lf 92919941079177) (lf 92919941079177)) (lf 130306155323589) (lf 2023669)) (node (node (lf 43431850270727) (lf 116559775957036) (lf 43431850270727) (lf 43431850270727)) (node (lf 11611218065) (lf 1071950180540858410) (lf 11611218065) (lf 11611218065)) (lf 1728711) (lf 3391773)) (node (node (lf 810731505810817156) (lf 129756533358700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 1071960076548161574) (lf 3825639465) (lf 3825639465)) (lf 1925315) (lf 3391829)) (node (node (lf 86441664369572064459407374) (lf 8560117987306438590472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 7822338331541218279556) (lf 16040960235) (lf 1597468)))) (node (node (node (node (lf 1597579) (lf 13825064995) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 720657313635139596) (lf 1368227) (lf 1368227)) (lf 57729259970569) (lf 1067481769849749676)) (node (node (lf 110512261177481) (lf 927833887449874460) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550774955) (lf 1062937482922655764) (lf 12550774955) (lf 12550774955)) (lf 100949364644899552838074382) (lf 1711436586065756252)) (node (node (lf 1224988445433233416) (lf 12483280954) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987412517) (lf 130854501482606) (lf 64324987412517) (lf 64324987412517)) (lf 1810643) (lf 3309863)) (node (node (lf 10330573011789929414664) (lf 127557510496360) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 1044938479991849016) (lf 105015911276715) (lf 105015911276715)) (lf 16443613413) (lf 3342691))) (node (node (node (lf 11074084997) (lf 684626310076760080) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 936838891842076684) (lf 125906229469349) (lf 125906229469349)) (lf 936859236700815496) (lf 1990771)) (node (node (lf 13624254603) (lf 94568603549726) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 765702107344224292) (lf 95119232770189) (lf 95119232770189)) (lf 14027399313) (lf 3318163)) (node (node (lf 14027071633) (lf 14227996756) (lf 14027071633) (lf 14027071633)) (node (lf 134702322573477) (lf 8560036937906308562980) (lf 134702322573477) (lf 134702322573477)) (lf 8389369885) (lf 3359035)) (node (node (lf 828750302635278472) (lf 801728703729385480) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 1071964476071067716) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3309941))) (node (node (node (lf 11208302727) (lf 9664692240) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 1044949472155336716) (lf 22542605918217) (lf 22542605918217)) (lf 42336231399437) (lf 13724936101521842143284)) (node (node (lf 112711552835723) (lf 112161460944936) (lf 112711552835723) (lf 112711552835723)) (node (lf 1958059) (lf 114360350670886) (lf 1958059) (lf 1958059)) (lf 1098995421161226388) (lf 3490065)) (node (node (lf 46732801187861) (lf 116011094343692) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 1044949473765949476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 942183) (lf 3539273)) (node (node (lf 1279038238836817932) (lf 6789149491433807593480) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 97926681079912863791333380) (lf 15638257833) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 810731503327019032) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 855787292823371790) (lf 128104447402121) (lf 128104447402121)) (lf 130306155323533) (lf 2023609)) (node (node (lf 113809185431691) (lf 102266661453876) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959840787) (lf 882803394237464626) (lf 3959840787) (lf 3959840787)) (lf 1630359) (lf 3522845)) (node (node (lf 954862087250813060) (lf 116012436733990) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973658265) (lf 846774597889441834) (lf 101716973658265) (lf 101716973658265)) (lf 8929278100447367282850) (lf 3539285)) (node (node (lf 88521357582479) (lf 114361826869256) (lf 88521357582479) (lf 88521357582479)) (lf 1630279) (lf 16846282987) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p27953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd046104c2f81660a6260dc54109b919ee2f4868a85730ae44ff461585b20b6c61789e2866b0f3423083e28537185412389d918de284414d82af18350a6e6378a11048e276433d8335142a164c30a8389042a31e44d4803113fe0cbc1cc89ed0be602c414d8c6d0e520ca43e189b70e2208d412d8c33070d31e663c82c913fd31e612389d918f200d44db89ff06660ef263ccc79062a0ef44ff4c79848e276433d8335142a164c30a82150472306c38687c70e4a31bc508824713b218541c48215186131de614870c866b088c19a8645061d31be4ff832f18dd31d63c9874e98e7091c4ec82ad183531c661d870c8f4f1c343e38725048e276410a82e918ae0a5a33dc615048e27644ad801d001e053c33d82ab13fe0e641ce89ed055a0abc4d48a1101de11d623a84850a6519ee4ff824713b2052c4db80350c2a0c1c1c4821512b61e9c1cc89ed18da0ca450a8c6f142230c439487c30e2208d412d8687141e19ec13089e298df0b2c1de4c6d848e276410a82390e1a1f1c3928297052a17d40598a1305d626c230ac615076e27fa359c27904b1184e2f980b10d66184a635c14b008605da633c5b10bad3196207802498bf0f3426783e0947b088c51e47a7848e27642c98a15048e27642c486798d0e283a1fec59f048e27640138039006a00c450689b713520f4c26b83fc8c2b0cbc4ff4005942616d42fa80048c27184c4f1870d048e27640188c671422163c4eb825d04c227d43448a0e8c271d24386824713b200c4504895b043e184c50785bf18be27c433c831518ca275c12d8c6b141a185450887a7142a0ca44db8259147a01a403586470a051e9e506825b0c8a165c1e685eb082e0f84266866c8c2b0f3412389d90e1a00c44eb825b0f4e1d242f984610c2a0f7c50a84170b3217aa635c315048e27646358a150d0e27d419189b70296012c26b817c98d7166c18a85bf043e091c4ec895b065226dc12c8a3d00d2191c634c42d0bd5319e16589fe98cb0c5412389d90b02164c2ca8a15141a1914336868709ae27d419189b68cf316fc10f824713b208544ad8239046216042c9859504b6285450685eb0cf210b4034825898bf184c507870d048e2764018821518be08e42c98a1506c6318e34389f498bf184c507824713b20c5c18f89f5187b1a1c50a46138f4e1c3412389d9006208542c489d70472096c13589f513fe0b2c50886130c6a0b9450946138be60c5410f824713b2256c3098c3d08b6283462f89f1070e19ec50a8329136e28f40d6867f0ade140c630c06b04b119ee10f86450cf60c3c00b814d04b217142814c5f848e276418e831f136e285462ec04b0c011f063228a3c8d871b0c3e04c5b8bee187262cc1db03b20092002c2190e321c9412a800505311ae639486b91825315e2fa8a128d631ac400446b58d6a00223ddc7bb0f921e821fec48307f931561e68591099e0f8a629c36b13c5314610e8049069e0942627c48108e614ca398c7c70e611b1636286f2989b14b42464c4b8d7e1efa624c67d0a05311e0338502988b0f4c1fe4c438b7217aa620c74d0f7b1ea43de4c3f8c821aee3a686bb0f7a196a167c21d008a0b3c1244c3d8be6086405884611879306610e8c18987b184c3d386b38d661c9414c4c3b8f8e1c6261cc21d009a16a412746158b160f34019846107c6195c30a4c378d06283a38ec7a70c251ae635c871c986b1584361879e986706cc4e34c1b983627b2618c5f3052d30ae1b389e2984b186c611c5f90bf614ca60fc21d0c8a169c128800f061d0c363e48726848f0c34612830d04ea307c6118c1d141a087412582470491307e6118c1f13ea0d8c61589f0985f0d9c50445ed81620a742f685f30c3a2842613c5fd0c390c364f18c23183e27d461389f106ce282418689fe8d9f30a4367430d843a0cdc1864c2d87a601342d483f88dcf0f4c02685a907f51afe35f86e698570cdc4ff4c298f8e1c92613cc23183e0d944fa4c2585c22822248c135138d122e24885210915308e16189fe8da71e4c3694c218c8a0c4260fc281043a30745068c21048e307c1254247809226dc02289a9004e003c1e6821d0ace16042ce85a30b4e091c5078a11142a118426783e30e921acc3928797184627b410c85f301620ac414d8389077627fa611c2df05b2284c4f185ef0b5e085c2b08641061e27c2610c281043a092460fc34313fd307610e804d0b52093260dc39913fd30662d386450622003c1284c178d721e6c2b0430d87260c2c186800f0ace094260ac5410aa5188631085650c45304e10c805704a9304636b8c0f8fb61c02606c3291369302e02a85b104a9030e06080c30a651d6e3d9875a981312fc2a94c07898a140a602c4af089e1292601c0bd0576039a216c42d0a0530062ff863297ff1a5c34a857e97fb2f741048bfb83aa0092300c3d309ae16941fe45ff8c0217fc29945db8f9e1dda2ecc5db0aaa17625fcc1d5018d2fde29c84d303c22fd63bc8bf38f8a1be25f8c44908c92fbe1408ac897db0a045124beb8816113c25684a497d312cc5f3c40b09512f9620584b309492f8e1e4888297c31aa45efc7090f2a1f8a1d4c1cb07190e9e1d48531074d2f760c881d304112f6e0eb820297b306240f84bd7817602fc2994a3d82960c3a4ebc2150469269e4eb8031005a269a4ebca3d0052275a5eac04301d1) (q (ReplayFast.packedGroup 6 0x1674125429783c60a5c3ec49a98d1e26a45ec4bdb82122faa50ac4c518351c2e3a3870a94232c245908325158928362a184bd0aa51cee3e2873a93db1f1437649e38cea19cc2bf49a997be184a4adc4f50dd21f6c3c047c187922f6a3d3c3c905291e7e0218177003a03ba26fc4c509bd1e6e262854509b91de65ce832316a51d3e26284dc89b30f9426c473d8b2e1872399c4c509b11c9e0a5830a8e4b072c0f1471983c60a6e1a686ea815b07140c1829b03e102ae055800b01591c4633186670afd1c260ac839d89860e72378c6910d3d1ae61bc836c8d67075407e82008d030bf41d443b38a0e130c1d946798e8e1cf2311c7db0fb118563ed87d90c27152433883c70d5118060e686910a96062417e83c1071a1d043e7870303e117b620584428b8b1f3c3e6455b8fa20ff426a45598efa1e543ea869e8aab1884069860b146d135e21484918eee11d63e7875687fb1f143bc43b58f9a1f3c3ee43b389aa06841cfc7770f9e1baa1cec4d507371de43e286f903c50e6607c81228727193434f436b8f2a1c221a6c7cf0ded0ae6347869e8537078c38082978fb61bd214ac18d17b508d601c8234847315141f284da8467115c5f2423181061c643e386c6845f17142e18502845b087c2e28c6080d7010c07740318f2a1bc2003c31f0d0a2852002c5970c3d000e0018a0901e227c4002838b046227b2002c0f113e200c450a8641048e27642c9831f0006282410a895b046627b400289e3043e0b94171822d142626c4059829d0e521f0c399879b060a0d8c00389f50ac216b42d786b3141e01ac03486810a0500c612389d9045e00c42c48c36845f000c50480f113e2314c116c2d905ca315c4f640318006282407889f100620dac1b189e313ea0b9450985af0cf100c61168031142508b60018a0901e227c41728c52806300c45088003141203c44f8824713b208b43e48727045e27b4119c0f113e2000c504823185b2314a117c21507160abc618422d986e1e840188a110c6a091c4ec86850ba609ac4fa40318006282407889f1048e276410a83fd0b3e00c450789ff0596309c4f6838b000a278c17189b101660a7439487c30e2208b4135868513e908b612389d9042a08dc115c315077908a609580e6806327fc2cf83fd0006282407889f1048e276410a82cb0c3a17f44f6838b006226a415685ed0e521f0c3888239062e318a018c2cb0b3e18742bc856d0c42120c00289e304fa17ac630843e800b000c50480f106d627c2001c24713b2085400282db13da000c15582af055a08ac50889a905c20b9c17489e31362284c12e8261016617d42da89f5141e08a414e87290f861e6c34380f113e2091c4ec8215142a00c432085608453091c4ec82db13da000c1578a11000a0b844f18261141e0ba450985b50bea0b9c4d880b300ae0ab44d489ff045608a415580f113e208541c4822f142a190401885610f3e1d1436082ff001100c62cb83cd141a120c311400380061f0c39483988007001407889f1048e2764388879b00620b8417489e31426097413085f50b6a27d45078c3d042a0c7c3208003047100c639986b7000a03c44f8824713b208542ac858f0b2608b45088a15006226dc0a28305071227fc117c005048e276417082cb13c60ed412e834713e900c612389d90b2628542c78a110b2a2834002822f0ab6085402584d70c02120c4d480b105c20b9c4f189b104ba015c4fa8009069a050c0be4005852a27fc16d89ed048e276410a800507120b9c17489b1142602cc2fa85b50d720a72002c231000a0c541db400585b627b412389d90062155438689b10f8e0bb4002423185560ee2001c0030ac100c612389d9042a08c41198027007200d4018858f0b2628344db89a914222854241860081e303c414b829b0c250a5e12389d9057226a4018829701e208546378389073e31cc4f687a704610ae614b80f10572091c4ec83930c260b6c4f6839b055e27fc50883b3067631dc19c8a150e2a26dc3c980350e9e271c09a80ed08b6120c62a8a0c873703c41c982db13da184c14b824713b20b8417389e30aaa26c21ccc2e918ae091c4ec821505ce30ca1c9c0f105370e4c4ff429781e20a6c4fa824713b2097414ac2e113c503c6637829518e626a415c824713b2256c4ff8399073a0e6c4f682af142211d424880ed81da003407842958572185414a833913fd0a5612389d905720a5c3e08a150b26185418a8c6f07120a6c10a89b706c200d41cc823913da1c343e3872511a60a6c4fa824713b2085412e89e305c626c405982948f83185419d89fe8c2b0a6c4fa8223048e27643e088ec852f282414d89f51856096c30a89ed18de0e2414d89f50446091c4ec821504fa283c2c482e5142617d414b87290f861c4411983150f830c8c19289b70f82285263bc24713b2085419d8339142a26dc2c98035046d31be4ff82b9077130ce61789b08c2b0a6c30a89f48c270a6c4fa824713b20c8c19289b70aae285215cc2b913fd155e1118c328573155c4f182b913da0b843094557857227b4155829b13ea091c4ec825d18de0b9c4d88555062a0c8c19289b7142a191451e455580ae08542ab82550aaa15741198c77185d155e10a87190e361f1c3e4870d0e4e08cc2ab8c2e98df27fc309c2ab048e276410a82cb0592284430989a898db018c2814c338296) (ReplayFast.packedGroup 6 0x234c03f88a711f614fc26988f90b9e302c1ec84bd11e618843058b330a821a0c39947c38f861f3e2a887ce981710a43ab8767097a12dc66f47cf90ee1e7447888d302761f3a5fbc66911d91f6e1ff84ef08021a9c47a862509511f3e03f80028f9300f402084da8f8f018428147c587e21cca3cec4bf0f3a1f0e4538c1509a51ece30286a08f5319c435347a58a8a0f9426c848b0912167c228861c8f3b229c47d820f19a623f23ccc60b08c6125c3b687648f2f151c671439d8a720e72056c54b01591c2629c87088f2b0c6c61f479389862fda3c8c53f185508d62ca82348f1f085c61743358b1a0cd23c6c26718151d1e106889883e7152c0f9430584360c1212ac21704a90a6610c8298853b086414e43df879a0f7a1f0c3cd07c10f8e1e683e28933151c24c44d589861352268c4c309a11aa62a486a883ef152c0fb41ef8a9607ba0fac54b03e91aae2a486aa8d4f152435346af8a921aba24fc547093d12762a3849c892f151c24b449b8a8e126a11bc215046d1d0e3a387428f0f1e543c347618f2a1d8236fc7950dbd1bf63ca86fc8ebb1e543ae46b78f861ada3c4c7c90f111ad63e486b48e971f243a5470f8f921c3a3b4c7b30ed11cbe3d9872e8dbb1ecc36e47638f8a1d8a391c7c50e451cd63e287348f071f3c3c147678f9e1d9a396c7cf0e591e163ed87848e7f1f6c39f47458e8a1e923a8c7450ea111363c9844c8dab1e4c36a46cb8f261b2a372c7a90dc915863e385608d631f1c35845618f2e15823c5c79d0ac11e263cc85608a3b1e4428e47878f1e14723c2c78b0a391e0e3c6851c89eb1e2427a47638f0a13d23b0c78709e91d4e3c184f4889b1d8c22646c18ec21132204c7530811002636080088d6f1adc0044bf38d2607345f94ce7831207c62a581f089b3151426c46ad8a921ab2393c2230e4d315601b8c549843088c6104c19867e306260fc33f183d094610e8250849f087412743f587a60fd21fdc3d307f5192e264864a82a3132c0a8424b843a092a126c21d0499092610e824884b3087c12c44e1898a138226dc4c509b511661eb845887ef0f4c1fb43f987a60fe220ac3d508290aa611082a893b3091c4ec49f181e227c2188c22306210c4e1118312861f088c187430b84460c2a672c3db0845338e0f785190931338620584b50885337e47988f50c1611242314cdd889e123266ac03b01451376269854111a60e0c1de84dd11e2327c17c44dd8a821314344868511f213742e781b316352cc6326868a8fb30c9c1948b4689a723ec46988f709a623e466a887711fa2cc42a887d899b701bc1ec843e98af10cc28147d98d1e1524283837b030a19c462b86e90fb61f6461886a7117e18943158cab11e9335e22380c90919335647d8cd5166131e6302848a8923195c2484b3189a623e447d8cd911e6188417c860b097e2cc2380c7010fb631e23e6c68f0a92130c29f869b0f9a335c3e784d50fba139c3534cd98a8612e42a94cd78d1e14fc2ac4ca18c4a18ac47a8777881612cc25185210aa51bde29f872489a723dc4788505098623ec29f88d319ae21dc0ac807f11f2173c6508cd90f9e1bdc3bb878d09a60f641ed88f30a86154447e85490d1e336c0e288bf041e0be266dc51d03c2111c064848899b31d5c375819f09e2109a66bc8fb1942335610688bf038a3352663c657198d335610688bf199326a447e4ca191ee234c47888fb11f2173c282880311fa328422d860b07b618845998cc91655334e45f8cd1838a26a2650c8f30a8628342a9884f095e01f447a8759880218ac213863b19421d62667c7d50ed71e543b54491898614fc2484ccd8efa1f5223ac40117e2108c23a8766999707140f1455b8d1e14fc34f44918d3e057c2ad442189221082664c59b07e9331e29f839c998b13fc2214cc38e320672660c44f197f150c2578486997b152c0c181f09837087460d4cbb93da069265cc1530e9d32de3e287588de71bcc21187470ebd1bfe3a386fe996b07145ec4cb38fb61f64658c6930a920f0c33886a8995f1a4c1e18680995b1db43aa4cab822e2f9a654c4c309a50ece0ac83b2994f1d643e286da994b14e46434ca38802109a63fc53d18fd32863e287ae993f08446044c9d82be078a64bc359192e0d6a1cec15f07391af600487930d79326e0c181a083b7076c229853297b3152c1e38bd89933130c0a984d4992f012412646d9869a1b623bec7950ef91b863a386e093d327b436d49dd942e277413089e88edb1f6c3b641a78076039a0cec1a709d2067264ac20d0f4d324e31187aa9923146c28681e289b3131426c4c8f81a6048211cc4c504711ec63d987b0991b070c0f14c8b8a0e315a07ec18d041608040df81bb01fa05a40434c89822e23d2643c15903c5314e2628c52990b14fc0ab8c2b053606825f9c3c517c315245f046ed8a7a034c3768bf303c1320e0a9819e990305d40b6802498ff034c0f04c7d889e14ca63dc52f091d31e637a81e498ef1bf43ca87d497c32f840f8473982a6078a048c09d037d021e048808700490db61b6838d0e721d063e787408e6f1f6c39b4c7388021e063ed878109e931be28d861298c71f843b9c7b30ee5318603d81a498af05640d049a98a960f1c4d44c5382e6137261ec5bf0bd530de03d800298672f5c0124c318d1e184a615c15703c5309e03d819e9837))) (q (q (ReplayFast.packedGroup 6 0x3364478817102d6054c2a08801100623f434788ed117e06340df88f70eaa1f2c46983931ad1234e037818d0c56100421284230b9e139c46986a701161f84012877303aa1274079820091ef18ac34786230f3a1aac07983bf040d23b629f81c501f21e7461744dd89ba229a3e6c8f71b1e0e743e688a70a82136c1de8cc9185a23b2664c555073a23dc3e688a711f60ef44798541193e213c07688f90c423286069860b14ad23de1ce854109b61d3c2d283f30f9a09446c788a7077a23b64768a99158a0c8c26e8b088f9b0e74269c5410cd21d3a23ac18917e50e761ce88f311ee363c2aa88fb0f9a22fc0c688a709a6328423a88ed1a6a141447880a109ba06fa23ac4d30aaa063447b853506fe36840df86b303aa01bc050884f040223c4069810d0a0a0f6c23a88f49943229c26988f311ee15540dc81bb014202541bf88f107ee23b41de83db02be2aba3e6c8fb073a23cc47b8d8f1a1e054c4538cc911da195c69a850511e223f447c8ca10c161f3269ac4910d1e23f2664c8f7073a23ec68788a709a615540b78cc911ea34d447883f711e623ec6c788f907b6182c3108b2a9a6b12cc050840b087e34d42214cc9914e071447984490a6a130c66488fc9a1f23dc6c78d0f11da229c1de815f15311346268877b08d936663b587e29a1f0e746c788f311ee155445384d306fe070404d80a1012a213c07688f107ee034c1ed8a309993152c3478d0f18610e766c78cd911e2155447b850511f6366466488bf031a367c6d088ed0cae229c248851b073936862aa8801100605a40b788a7004a134c045837f037d367e2aa818d1b1e36760ea810b0401366647d88f71b1e15544538d99117e063426e81ba9b37195c0af8ab69b33363c66c88f10a86154c25788f50802151c28284c311fa365e0c48c310ce21d8c3ef4d958c0a0f642474d938dea303c3b68ce799ce07ba6c8c413022a30126c7c555041a22fc664c8a7038a332447d44dd8aaa0e1426e4d8d831207ba3a1c38d0e861f5a6c5c453091d36260c780a69b0f02e40734d858816128a684c34d0b8a34226c1c51708d1360622487849aff19cc3254d7d8a0206ea6bdc52f091935e607c81f29aef0fec2d0848c9aeb08243cbc10b0222009238ec4010f2d15862b0871c9ae713fc0de4d718ce2342a3d4c62b0f5135be2f2857e9adb16a46224b2f965e2b7c1308aca9abf14040df4d15831a06fa673c4f10931334e1e081cd19cd2fde315849d093613c443bc51903dd1f3e1ec8ca88f3b188c3b6868f0c561a9c277849c8aab23e43ce88fb0aaa150c66c88f11ada23dc60a84af11ea10043ce88770a121f3c427807b114e2fdc6ac88fd117e1a3c669819f0dd21bac3b68623069a357c37b8d149adb21dc261879d19b223c428485430aa612bc47a88fd080218ac3478d5c9ad701dc08f4d6987b21cca2aac8fb11f21f3c42788a70f3a23cc07685549acf0f642324d658ee61f8435644d787b614d426b8ca89ac718943534d61878a32f26afc4010c56127435580f3077e08126aec549030a19c43b087e30d4d356e24b8c630d4d35660c180f9033e355e4f68d309aab1b143eb4ced99da13526a9c0410149354633283eb0e65353e2348d4d8ed21bea6a5c51b03c134de69b8c8a8f2f03e43cb479d8aa21e726a4c0a5002e05da69cc68f1a7132663268c989a8f1a3c3534d45808200ec2454d438c461d526a0c53d069a1d9c0f08d3f8a32119269ac5e71889344e02180e698df145c3534bd9854a0eb24b7cc0f0c4623be6378bd88fb7256c0cf47a5874a14ca3cec7cf109e21dc10987a50f3a23c403d8003114e23ec43b8d1311fa1a3c43b88f10a121f3c427807b030a19c43ed819f12de1ba401e8623014a32c4354805d00b623bc1df8c8983ae0822598c03d01491f6e2a48509030a19c40cf86e90c461e042008c890fb51e9645388f911f6213c47980ed0c42034c3058a608f3b229c47d87cf0f3a21dc68988fd166223dc69a87a50472136407386691a7b00740bb4b318d1e14fc3ce88770a0e124447683810a0e130c2a485e9030a19c4598806f033e1ba437587810bb60ffc65483d908792cc626185e91662110c3ba8d3b87fe1e0269cc6131a5634de36287e49a6b02641f686d09a6700ec2444d318e0a1dc43cb4d19878e34643094d2f89e2108a696c6050c7132e63268cb89a5706141bc81a49a53114c2444d2788021262692c5d31a471e243d04b318da2110c1ec84fd16621342690c04107ed347e2cf868a9a3b167c30e4d1b88a214ca68cc7e306d607d268bc109094d34560eb88ee813f027c2f48ce09a27056447b854517ed34461ed8ca908c61dee3b4877a884314d41ed84211951343e3c387e29a1b06440124d0b8d1e1aa2684cc910d3d341e305863899bf17a466f84409a0b1f4434f4d038b921a2a680c5a507f133fe4f8831713b133f63128cfb889e128a67cc19102a133de35e878a81e303c4123835899eb166c1fc4cf38c6a125a678c185191533be29f86f099db0e7c0cf46e38d621b8a675c04d0b520942674c449092d338e1a6879099bf13f43454cd3830a21da61fc04b07f130be37a81e28d6f1adc06c4bf782a6055c5fb874e98570e7c654446f88de14ca605c51903c51f3e17a879c8f8718ac24b46d18bd2111235bc6b70da11e7617c87c30f9e21dc3ce88f10a12) (ReplayFast.packedGroup 6 0x2ebc5a6826d13f13a9e54f819b13953a962b385750c353a8e2d182509d43169c12748ed8e0a23b274fc4130955045608a80249d3b1f2c3118c309d37017c0534e99843a0d5a74bc7c903712fce0c18bf29d2b12cc2f64e93961615445d34e899d122c22748cd830d413a2e7458b129d1f3a3458e4d838a1a360a746c55117853a2e2a88bac9d1315445ce4e878ed61ed2742c3d5098e140a741c60f0c71054618381509d0313ec0dc41518316054273fc4fb037539f6221843f1cf7166c6224e79898614d43c14e778c561ab46318dcc9ceb0d841ab8645062539ce1e48dd69c0b12cc2a94dc5896e154a6d8c5351b61346629d8dc491f3061447c4a0b8312346226bc50509ad10862828420857b17f415e4257843e095a360c327141511361e8844c88130f4436043cf879e102247ac27b11e908d601f8e04842b085411a433580660cd26dec3551b7937be3158def0d55377e25484a70826377a3ccc4490a761e62248ccc70a361242738c1d7040139be105818d037e1acc0434e6d8a021a2a5e7cba1179e0c945ab45598cae1562735c7dd0b8a1a6a65fc3d307ae32fa5a0c5410e65285e1eb83d5096e042425249dd942e2774133826d16811a6634c853296fb06ac2814b618506093250bca1716fa097c5b04e699baa06fa5c5cb8b170d399e1e286a91ccb13cc0f84d79878a35e264bc285192d398e1428e52857b0af430f4e61876208ec1ac40ff81fe115c2524cf3880214f428483db02b232a421087750eda33ca6b7c54109b51c262ef8d6e8d4b141c384469d8d3a14343524e5f8c1a18e26c6c0f91b19397638587e50d55396e19e83aa9cb30b642e3478d844608841d746038c0615fa10bc2170f19395e63882369cab393c1d548f5826623d2709c0451c25394e2ce8e51808a0932182c64106091b0e36187169c8f1674144803f049909fe13f8e469c9f0b6c1d74e4d8ada187a12bc57104ae0092725c5bf04b1392646583db118938de71d8e3711a1391e2df8e4580be0962721c5f30531390601e80a688eb19c423a4e3f98e238ca71ec5930c82196271dc3c70786230a71cc0551c5d38de1e0891e9c6b046c0744e3380ae38ba718c05704a938be2da82549c5b185c2bf4e2b8b620952714c5d51c4f1d143904b5d80b60462505c32316b527564ea826b04d2282a4eacb5d04de27524ebc02d13ad38961088a0c9c4719141874df58076049c6fa4e218bee186a70ec05d035638725b5c4390b3601041fd44d18a0a134259fc149018200924fbc62b0f8619c46b245e58bca1a2a4f2c0410b3610e41fc49db93ca2d2c59f826313b527964fb825d04d227924fbc9f704be2daa70fc9c915c2097c5664e1d807a02a270dcac115ae09845814b7f968a2dfc1568a4697172d4c1568a5296870d840a58312948b2e2c5a18a45055e28ea5a1c2b116852e2e52b8b57055a2e2a70cc2b11785385e005801702f1385601f8e138b4609325dacbb507162e22708c0d30249383e2d3824a96870acc5a14e0d808a0922705cbd71a253826375834d03bd381e1578a9e9c0b0a0c1244e03803a05f2700cbd71bb6039a6ffc5a3049537f6021817c83d314f406b81e683bf077c28781e89bf7012c012410d89fe06440c9810d094937e6089810d821a00926fbc0471beb02e40744df3809213826f8c049009a136a6f7c517092d3666224862b08d236643534ded8a8237a63998de90e9d37ae14d86f69bd3012c0bb4de78a4614941d648f1878e23c465a4de586d632d26f1cbdd1bc208245fe852f082612926f0c4ff032612946efc4570049377625484a709fe14bc1044ddb8086011c26d4bfb9ba6081c102819317f536ce0228db29bb314b42434dd783ae08126eac4ff0881040e20981030949374e0e98191040533e60e98cf88013033c0044dd18baa020c36587a29b9f00ec0744dcd8892126a688c29f074d34360c98d0c8f87112420087c299e711246798d10995f32bc3a087dd1961372e08282069b9312fc22148658a92151c4324c738a8e31ca1d9c539030a0eca65ec1c5197937163058dc49b8f034c29e81e49b8b1a443504cdb87fe336a268c53507b613426e1c7870fa935662008d588ab3156426a4dc18c221a826dfc147032936f60248dbb8b4e09426dcc04b1889356603d8d589b6f1f7c6584db58b7a16ec28142ed894a0bb42514db38b460b4c1284db187b632a26d7cccd057136b63238a3c9b570a7c1d642a3854615fa33cc6790fc936a665987ca9b4f072c29f81e49b4b0de46424da398520a6247cc15711f105fe38c819e82f705fc007817a9b43045c5f54d9f869a1bda6c7c00d014935a63ce87cb057135862828d1091f7056429c83c70159032e35e88fa8013034c06583df0ea2002269ac04501cd0a5e14b8cb09a47113c08b84aa9a1f30d4038800899ab182c2344cc98d1e124247ecd230bad23ee313878a91f30de40d048f580be3352479c07d024523c65ef86ac91df195c37848ed8fbe23ba469c04504a1179e0478099004917862f085e70afd22fe3c58c7507bd21de07c88770935229e15383ac909f03e40f74803839a3582400c5bf001609623e6c7510e2d15562d083f889bb07540868200873b23e42aa839d0f9a05cc47d83bd09ba23cc6c7860b0c422c7226ec8fb09ba15541ce87cd114e14fc6c78c15095e23d447c8a0d109e)) (q (ReplayFast.packedGroup 6 0xa1460d4c9d8a7232726bfc57f17fe198c1848d7e8b0b00ac2c2841f099e0f847c9cf270bad3e4616182349ce306341068e709f1f18ac3478d070f563e363b6862319d23e2e27786a69db7150c76d4f2b8a7e3caa7c4c3b51a310ea634883a8893f13bc24f4f8799de054c17d864d06b93e1668d857e9e5f12bc7974f83841a2cfe7aa8b3f04051d0e34887429f030e0c0dd4f7f87920eaa7bec18f011a06fa7bdc5411a031f2468048bf81be03940124863879a22fa301c4c70992149c2948602909b2a6459083271611197e2c8865e9087210c426807f00f2218a421c843112531062cd83fa8c3f0aac30f465f899e317c620865e8d77133c35d8c5e9ef304e4076456d8ada17aa7bbc5bf1eeb08b412c80690a0538fe71f82369ee7287c0b18a2a9ee302ec1004f6f802a00340534b9997322a945ad832116892e665cc8aa9063e2ada5ccc329063a2e627b6c015001a028a7b5c0371ecd3da67b4803500722aba7b4caa5006e2d42791c593065200d411b4f0984ba08da6fbcdf71bea10fa0fac18903e931862848c609b130f1c4fb41d383a60802694c76d181e071479144658a7a28545a0815307b211940ef44f1896e13c2080c18f041604041004c4b813a15141f2823909763c2421f816b18ca0374694465d837636240e0450b8382142c60a4163828a133c3208163189619727b3c1630dca0f8a7b2c34114790c2e1858727029a06e27acc62b1eb130261078c0887270e4c50a4f6396162ba41c58afa967f06fc0dd805b007a2cfa7b0c03f0b3a093a7afc4cb098a05f274bc1711d2d07de0e68189078207da1c8c35507213d762c3821707be1d2c38d424780fa091a72dc34f1cb53d6e5cc8b5b062e2e92546c0f915193d663b686230bf53c1e37a87cb0dee33bc0a98f069eaf136c3364ea186963a8213bc05f04ee02a2371cad3151e133c56441618dc60582637c14902ed1abe2f480a11d2917ee24e849b09de31ba278c1070bf6083c2908525094a13fc10041f383ea07cc27884f30a32146c24f8c630d5d323e07c81c503de1c1c36e8c8e9eab063410682069ea700a42c184611ea3107c1ef4e6f870603f607e81d31cdd3d3e0768a369b8b05640564877923e18ac48d47c58eda303c43b46658cca1f122fdc20f1b8911ce23985fa9b6314146d84e01898a38026f0c1911bc136960c28da49b2f15246cb4ced8a0e33b277dcefb09113d3627786ae8c6318c467d4f4b867e3d26322866c9ac70ffc2778d630955399e0e68623181e1a4c7334f4783122f827a2c40d087933fe67f89f48bdb17a42f64e65981e188c35586ad0a3639927a1c6251e613d062d3866c91d7195c773484d909a01ec4754f3f8b3e19b279ec64d1dcd3cee34786a09bdf1ab42778dee9e731ba40d24f3780f23cda5f0c67117c13cde1bd81a48f17193c329878a9e6b114c0634f338e560a6274cc2231d313cc608484b11e5f113c25346e58dca1d32796c6911e5718343504ce78eda303c28d851719cd3ca61f984da97ef03e45fb4115821e0452793c74b0f4121de07c887709e21272792c07d084d12b622784ad1b093c8e2248f2181f2339a507ca0f16be097c5bd47cf8bb61f3a619c4fb031e30ca78fc4110a0535963158d6519d12f6662c8bd900493c760c5816903713c6e31588b09e33056426a4f17802200840bb4f1588be39e23b8c7c30c56112420087711ab6144c3b14f138b423112788c15303453c3e1578aea9e1b00b42c782369e1701240be43dd87ba33da0a8c16902a13c260b88ee08e731ce43a74f078c9a285238cc5391916056438c4f05844608841d340ff927612dc07f4f0382a61bda73ece7d01213c0620084229dff16842cf87329dfb010c0bc4c9b8536326a77dc5a10c39353677c8eeb1a9a360a77cc53f0c223bac77bcc770d41359e2248d669deb15b430e4e7d89fe39f2779c5790c39156629b855898db12ec1f2848880cf019c6364ef1888e1232777c0d307b61e4a0ecc02d046d05460ec81509aef35dc2444eed897a3052775c53d01ae0792608cc1103e5379e1d88de69af307346bc4c79819231e2774c0d103c911665eb84589dcf183434e4ee587623442771cddb01d13b0e2318ec30d353b861f687c91bb637c40274edf8c1614fc06981e51d231bec37f87690fae3a42232c4491a9a119276ec3e518ca022421f4edb895e154a76cc4bf18290fc61f88b409daf1ec43e94d9381f211246c981e49a9f034c6a78dc69bcf0a7c6f34ed588922412758c37f1d613b4e0378ece88d7333c2354ed19d8611aa767c40b096610fa632c3d518c93b3636b812294df2a342a88a6e9d970f642334ec99cfa011c21f4ec79bb63402762c0d50c1e11a2608cc1102413b0e1ec864d16813b061ec84629d7f12dc60a455982ba156275ec68f0d22247a75dc4491cf108c610b805504613ae603f81a49d6f2d1c5c8831d15551d0e3a186f09d6b149c2554eab845e096234cc5631d5515ee2bd857707ae1a6243ac51708c9210e43a807d108535b60268d6c9d670d241c8c049049d086e10c821b07213a8e0248ea29d6308ec1b04b4396860d62680ca151a0235ba285c4370f920fe2236c5fd0551119e233850b08d933d621a8cf49d5f052c199830e8bf716842fd861a9d5b168c1274eab8ada186a754c05b01452ebe7538b12969b169c1628e5093f3) (ReplayFast.packedGroup 6 0x5400e816509b205e40d580a106ca3aac56a41659ede09ec57b4051855e0acc5148081137a04cc01d82ab01ce0144579828f08763dba028c6050b022bb4157805115260d4c59b833915ce0acc5148081137a00ec155813301ce0c5411287510b1e09ac11b87130e2e1ef43a283651c7a2b54306827b0bb2105c7b7405195da0c541128751055e02044de82b31452163c30282ab02a6059438687150e2e30ec63a8745068e3c3c1358051082e08ac20b82af010226f42c786050c1e0f7c57884371f790146028827b15aa16c4099803b01ce02e47188a6a80a304cc01d80a700a2017c7158ad4868f163c15782b3145202044de82250ea22bb418a81650e2a31d4099803b0c0a0a3c1a3865d08770abc04089bd08762bc21a3c03b055602ac7b68417087203ac3df827f88b60f7a0b2c2371e1209ac56a827f15e5020615782b31452163c3028225055600b404087bf02ca1d44134834711022a4c5788043027203b4073845b08fa00740be84cd07c61ccc63a87151c4608dc18b8ae6868f08940b2875104d2181404087bf005a0abc1598a290b1e160415583151e1a1c5463a8af102720d1c1ef8f51082e2bcc4238a9306722b9c17c827d15ef0d9456a484798aa2be42cc833b15ce0d9456a85d584fa30f21a3c2ab0653116c0764165855e0acc51482ab02ca0a341a382f882cb181411280810f7e0abc1598a291e1e0ca41a385d508b605922eac41f04da00b42c78f2707bd0d1e09c8af08653181411280810f7e107c157802d056628a4155860f15e204e417c82791eba2b52115c5d50b6216bc56a82e515ed020615586050b020abc42380810456381c0cd8ae9068e2cdc1948f230e1a1cc4576832f15ce0c141c483b895db18142c08ae385560ef2182c14506090d1e1a383bc84570aac3028581055e0acc51488470102011c016858f044a08ac11b87130f7a2b8c3a88aed15f20d4c1de4aed983e0ce4573836515aa0d8c1708aec983f065c0bd8177099a052c57386410cb52b8e1a283bc84571604155822a81030abc1598a290b1e18142c082ab0456011c01682ab010208da423c26d04d22bcc3448ae881031c543658ae30102046c42380ec95c7014c5358229817208a2440c22511012a7e22d8f7891031d440cd832302a601bc0e0887f90fe1834440484788f22bc23dfcfbd15911d4656182af15d11b261558e0f1b7a169c6dd88d304b6009c026803f0d921efc60d827505021d4457a8a9f1656211c5d78ae3043202c41e68055010a1b1c3588145183e2c123a8c2b115262bbc5798ae915aa107c7a9819b00aa1b363a886cd01091b2612d82ab143e28dc51889a3183609d4140858d146a289c516841f0b6201540cd80850d921b347dfc74b0e8a0f7c30785d49f6b3ed45174b3795f20abc59b497792e60abc4bb4fbd96560abc5774e079c0e2a4a787caf3055e2cca2c0cf0f163905960b282ab0b020abc41fc2ab107d2c4e2d885d2907f03b43108a368b0303b45144165855605947df82ad1f79059641f82ab0d7e3ed43df803f050608d45b08869183a0c541a78337068616040b282b115f22bbc19aca9315ce2ba42678795066905965958b37153e2c14589803302c91efe4e582b113791afe155862082cb133c32081450f2a196c1f187bf01ae1afc0b24b61807e2d827dfcabf05560ac47e0483f855620fc7df82b1055a3f063108ace9f7f20fc1558abf1f7b0acc3108af48d871b0c0ec4fbb95d60ab45624fb9855631441a785810b463ee2713ce270bad3ee61558c1b00520124124825b04ea3e4c1588b331656211c57185b100aa175c3d087a30e961b2c1ef80d501053e4e57a8af315de2b547a9841f0b623e4a41fc2ab107e18847da483f80de3ee441f8856908f2ccc20f8b2a907f035c15588470c220ef41a78343038220fc3108bae9f7303447dbc0d5115d3ed658e82b115d53c9e79385d88dcb0aac07641678dca059a687c417014921a61a88dba907f20fc06a88688f9b011c76745fb8e161f94383877301f218ac2fd42158b2a0f843e6821480ef01dc6874df3809a37ca08fc07b023d3ece68685029f63035430884669f5f100424e4fad99221aa26e0c53f1b813eae0ac8ca8999f333c3504ed18df61bfc3b487d70d421a7428b8ed08f4b0e8c3d24f198a723c62682c3fd0a363412379c5090cd23ea4399815307b21bca770c1751dc13ea6334879a9f4f054c0ef41e18a7205640f04fa58bd2110a379c6f303392fc629e80d317e13206640874e9f470e0c0de4fa1812a06f27cfc66918a53b766da85ea9b2707140698d9298df34a437a4c6d80f60492625c05d00c231220a4c1051ce5038606a8a3681bb03842978525097608e46368c4b029231bc06e8edd19010386297852509760fa407084889f0706347c143918b4e0e427a8c5871ea1157661d8c29182615743c74a0f9f3e2cf41338a0e9f3f08941368a0e8ba7095471385d2934f00bc4d34f9d831605a47c04f9b93da23e2367c1531429036e2f980b101b61b3c14c4f99831a080277ac18f0f8d116622c85328b27158c77a44318862018420a41d98b260762619c18b18653e5e5e28bc10c6a2f0a380ccb501a21c027cac37b00f2068a5f0c1d504012e960c481c517c12aae134826316751f663ec8aaa97232e4418d832516892e465a3831f17211f663ec8ba49837)))) (q (q (ReplayFast.packedGroup 6 0xc9c1948199065e216c09285e50dae19bc3c0432f89c21514076432989be21f2182cf9113990596075841f082e0cd403582b105560d4418289cd02ca28e2182c0eb083e105c03582b105560c144e08a2d02cb0a0c01f8164860b133c19a8337062a00dc075841f082e163403582b1060a268c5198a2b050604f43ca80ab07c6065c3088f72860b01140958167137e0a0c125c0a70156063c0dd4167899e00dc2c682ab0f2a0ca41f1412b826604e44e340eb81d60cd403585f304320aac095824b008a0b3c5a6824d062a0d3c19b83430ac6059c722832f060a2c1c1b28b14860b16341e685d1152a2a5c32085b104ca23f20b3c12b066a03ac12582cf06860cdc1a78315169a0c144e0816713990c16095833501d6092c167834f062a2d341828143065d0c16075812b04962d3419a82cf066e0d0c1708305164a2c1c1b18b14860b03ac095824b169a0cd41678315069e0cdc1a1843b0b1a059c1a38f6315f61d24398830488772a8c0b38a96849701ac19a80eb025616341588605055610ec36482491f22092c51c800b0092268c2b18a1f068e1d2461d821704b2289a21dc315069e0d4450f85d11471059e2e889b3152a19040b3432f95221744572412b80d60ac401a82ab144a04ac7bc8aca825700d4075806b056228940958abd12e2163422d82e515a20cbc1ef802f006e26e4547805f11ea06ac755432f8b5e18d463a858486370e2414e412b806a04ac4dc814384ce10ea095c12b0b6200d403582b1144a03ac2e483350b1a17cc155813300760c6c561865d14ce03b4073845b1eda050c0da8a8e8287015c0598253079a086443183df0c7e1d2461d86b11826050c0a28e1b065e0c3a18dc2b1144a00ec2d882ab04ca1aec609827f9b0e299a095c5b1006a01ac1588a2501d616341558027005e00dc4dc8a8f0266039c6c38f6d14ce06d43a88265025503ae2c6806b056200d4155825b01d6009c01787130b6209fc51289b90266361c0958a6684ff1c4c2d8825b0b1a0ac414186590257389c60940eb81d616c42af833500d60ac401a82ab0e2604ac140827515b2289c022886915ca059c18a83270636234c5488ad70ace28f2095c03501d616c42d7874c81d71eec32f825b0b1a01ac15882ab0f7e09d45138a690bae011405c812b0f4203ac3a5827e8f7f00d43dd865f14ce0b8c55e47bd8f021b5a3ddc25b0d76163403582b1006a0aac60987bb0f421e8c3a586cb07be116c38980530106046c3de827501da28923dec0ed144d1eee12d858d0bad1d3655e82e515a11c4e38989bb04ea26e2389c27b05062af235dc58d0e363efc390465f84b610ec03582b1006a0aac32c8283144a299c32ec03b0266361a32cc2ab1372268c4d6804504510cd601a8ac5066a096c141828504ea270c58d843b15b517663d185d6887716c420f802f0b1a3d7410b860f1c510cd63028035158a3ed402282ab0492394c5a68b1b066a2a645908315055610ec2e8c0370b1a0d1c32f86bb18ea18342af85858f46174219acb4d16420aac0228e531636092418a8349067a2c2457e83350877105c20f816513850cd632082ab02ce270c115c13305f1059e2c6802f04de059c1ef86110c1e19643dd85d882cf1d3463a87bd0f46196430685d880d72bac0358ae9066a2bbc0b38035157e181415583430d920a0457c834304920b3c125800b001e012401f8a290ac6159c2ce8a93137a118457984cf0e2608ac133825915a908ae46b84d911b101ae19a8aef0b1a059c20b8035157e1814155837500d610ec57c8aeb045609241258049007e167454989bd1cd22bcc193826f033621c221dc2ab0d92169c115824d008a3ed2035caeb04b60cd4577858d02ce105c01a8abf0c0a0aac11586c918363e4413a8af915e626f456a85b11f26175c2c28a290f422a4c022806a868f00dc62f422b84560d3c01b8a92866b0d1c19a8ae8868f00d455f804d055616a4128834315d50cd601a8abf0556307419a827515a90cd601a8abf009a0aac2d4825106ca2b9c19b8aea82cf00d455f82ab066a09d41408ad515d2059c57785a9068e31445754347809a0aac2d48251068e0fec3cd8c2c868f0cfc1b28ae682cf00d455f8335050a2bcc13a8ad50b62059c2c1828104b6181457589bd083e00bc1ec82ab04561b2457c843b00923ee42eb8a290f4201ae3a5806a84570d3c1a88a9315f208ac62f4335806a2afc30282ab183a2bbc2c6833515e6167460d8e53049a3ed4514804906a211845498af90456315219ac035157e0aac19a804904920d3c575433582ce26f401a8abf05563074577841f005e16343028a93066a3ed451484611ea60d1c007822b1c1e092c57c8567099e1974389c321061e2b9a32ec911121e15146f9443b952626f457481c103360c9c43d422b86a208aa1a3cc1d15de0924434822b95f2133c1154335983a2bbc2c68045169a092457c84cf18be2bac115c33706862b9c3ca8ae880d700bc20f83e11ea2133422d817d003a01aa0b3c035157e0aac7238af30b0600fc302823516c20a0c2d385a915f22bbc0b28fb514520cdc1a783430669059609980819ede039a028cc55006e133c0b3403585560abc1598a29010226f4099803505160be201ac2af056628a404089bd026600ec30289770b020894155875115da014401a8a9306a60ce407680e715ce) (q (ReplayFast.packedGroup 6 0xf0c74287f707a6336441a88150cee1e545a08299105907de41c869101f207dc41a87c5107915ee412857b0ff61fbc39487f7105a21a440e87ff0fd221f61078a0c8fff141c0c2815903960f4c41c86f70d4a1be432689ed191610740cf8f3706ea20540378cdf0ffd21a6394882d0fde1fdc0ac8023002605e400f845b10d21fa407480d310f7288c2a88a1e90d3116c0ac85770ad2186c41a88390c1633cc55c84bf102915ee41288690af521c631585f090d320e42a381cd08921fbc4348703100620f2434c6911cf2211e394882c8af720740f58389098e008c00f85430af51f1638587e50e0e1dcc31583c51e9a12722bdc1dd0af51efe6cf87dc8f77046c2a3845b089214f46e380d301d21bd44ae87848f3314143b147958d2618ac35547518c562a823a6c5f30b161cae32d8da30f711ca61e98013004635bc5a0866902ed156628385588d7b19a435e428985123d822c0c58115891b5606881e70da732cc37a41378a0a331a07dca7d14e609a44d840d9826e03b2000c6d30daa036400080fa8c83308c39e41d9864a07622f8c40107b61e62226c5a71e950f4615b8b6085331f742e285371e5a1f843d887410d26152426181cb075233bc10d87831a321a841c786410ca60f442f880b705321ca43958c17089a18bc2e5863a893310041ed84491e0232b424c47318c563e3233cc3c30ce219e46584713841e0522371c443088a0fa463246c98dd2107235cc52f090d19e633c818505fa1ae235ec17309bd1aee0b98fa88d63188c3b6862b1bdd080e0c6820105ce080a32fc62b0cb33e343e5463f8eca11a22e9c7e3196117466e18d1883e718ac2fd80f903e5161608b8e728abf370c35044e18306323a21dc1c518de31fa20ec509184d0eee07c84010306355c63041ad835a34840e04347838a08ae65a822b0e0509fe29b827e867719147b243378536067a19acc9706b10cbe01e8d48865302e45ea431b813a02447be81c1031637ea182c29b19150b3e0178f5084ff141426a424b95562782115c34d1b8d06b602583f68347061479b4199835a140a0b3c1c5198d059607c87c51d9903ae1cf81a2810b14e46e240818a7a364a035c1c50306321201ac03500d60ac40428a2501022b2415580ea810b0594040806b056202140b38a31161a2c9c0cc833715fe0d8c1b28b2305c22b720cccb0d055601144348b2d0272066454d83271f2227140e0819b10fd06660228869069e06620b3c08502ca01ac02682ab0b52094419b8c1d056209d40b380af145a28ac1b28a2682cf2c3c580836515bd0216040860505563ed458b80af163100ae0cd802b010902be09c80ae82cb020403582b1006a0aac0b28ac5162e0a0460e416582ca059c5188bed1839059e1a188d3059e16a45f74165944a2b24075c165159602be23c80ec810301ac158803505560cd404080af01d60d0c1408c1b059e28d2075ca25159a0a3412540af815e01bc040833500d60ac401a82ab01d628943a88acd02ce07041158abd04fa092e565813905f108ae11582b1144a0f645658a8f03360aac09c83651582092c56986e3065e0c9c43e424b8b3203b4322847d1ead08ae54782b1144a00bc2c683cd055608ac19d85991582051413f8749159604e4076845b07be105c2ea824a84ff014c53382e3049508ae1ec86e3151e066c1588a25055608ac0b2832e8457225c306889482cf00d4075875100d60ac451280af066a0aac0b3833905560ac4512804312e22b040b280ed01ce2b2c23e822b17ad092e1b28abc84570d8c56383970771059e021822902ce17cc0be84cd04561d246148a6701660c6c1dd422b805e16341f18a9f1595014e10c80b300a61ac20b3c01d01ce059609c8aca81d702bc040833500d60ac415580eb146a2c440b28c51069e159c167827515c228f41b28b0282cb0aac0228869166a2c44017806f07b22a740e0819b064e133c0958b03066e0ca2095c4cf0b1a04aa075c0af005e0cd42c6806b05620aac2ce8c5102c628b450f8c1b03360c541a88337147228ac2678f73028a03aa0b1c2ab1cc504ae0a2816301d718447b340af81020cd403582b1006a0aac05780eb0256268c73189c882570aac723803f146a2c444348f9102662cd41a78337153a059c58140eb806a26e401a8081159a0aac03582b1144a0a3c11540af825628944dc828b0455020619a858d07b20f3403582b10be600d415580eb082e107c0578165010204ae1a18281059e092401f89a2810328944dc812b051600ec04040af8432092c51289b9159604ac02180ed01ce361c23e801d015e3dbc533825b0e26015c2d882550e360c343c4829d071209fc1a983ba84ff2b4c399864102fa0ce4560424b869e36f40248f911346271c095819981da039c23e801d0e6605f20b2c0eb083e105c19a806b056200d40b28a8f13662a5c50f8283007e3e4409980a7066e017c54a836515210596075841f082e0cd41e6806b056200d401b8165144a26e4095803b03320c14560833b15a6092c1588a25137200ec155825b0e2609fc2d8858d00ae304c2e9871b0c1e1d2c62a4305855605144dc803b0432039c6c380af1ede299c12d871300ae16c435e871f18250666571833482cb03ac20c841d083e0cd41ec806b0562181415581650d920c1426783051f22268c0e089c112a62544167812b11a6) (ReplayFast.packedGroup 6 0x367e06f80e51a1a35d26c9c54305ae123c24684b90dcd2b9e0688ae71e5534163528d05136135de0af8d769b1b01bc7d24d8783ae0f246d54d799b5a140a6a1cd4319450e6e1cd8db089ab36bc26a45d58b2e17526bbc65715ad1f3e3e7848e9ac3173c2144d598a0a3bba1d4c34d0e820ea26abc6191c592b660b78ad89a9f176c6d84d498a8634fe2578cdc9a7b012c245439f8a72322c1cf89bc9a1311c423e8532875317141d4432b82be195c1954d038a560802666c525040109fe666827e9a0335543504cf78f961a82089c4dd022600921d4c3a91f0e1bda670ce831d0e3b1266bcda1126d1cae304872a999f1c4c42d4cc78c0a335a65fc7cb1e7532e63268d02995b063c0df4ae195c21f7264bce9103cd2be657c8da68ae307142b8463f81a614f42248d290c7d324e36e812498cb034c6324c8f93da068a423c60b108d15ee2bd8d7898ff1a3c288c509080218ac338851098df3a7415c4c658da6369a62fcf2b1dae397a628c1df0db31b640924c3f8c56225261ec53f1e5631dc77442079ba61e5c1034c278a4614b424445ef85e60e722b0c62f0bde15824a5c6930d22252a514c59d1451307e2558bef89fe32225f6c3e91ba92f5606881de976b027467049df84c2277a5c8c53b0c16235e34788d70c2514466ad85111ab92d2e315868f0a76182c2248f8d0eca1f2c7614b39878a1e5259bc50900fe244259aceff15a92cb6106818d03712a6e2a18c7c82bb2a6c0ae886681df03bc6fe4b25836a34020cac0550b6237420a6c14d03292c8e20f823096430f541eb84a300352c3e05e82a8883310642314b0d8072165471f4021802200840bc8e98860b07140c1830503c12c262a38eba81df007400780ee960f3d7c5be4b038f2e2fea233c3db08cd2bd601a8af49603045c00d41dd878a02120a7c14f03b92bfe4b786f495fb007400780e695f3399c37a4af7801a380a579c1b1137700f40bb46c38d8626ea578c34b1c1d2bbe2a1855295db05cc0e04ae996122b141918a9895cf1f5437e81de8e87072c3a1464b8612192a2b0c58b0ac12b967c48cb08f7f1efc6584ae18e820ea256fc60b15711bb60ac86ed19151ade6a38c930c6d01ce0ef81e3033a00a40e481c700f201cc35b4add81a61bf43b58d3f1b8d27360bd89cd06b12b661bf8fa08bff13e42ff89e295af14fc6844ad5968230fc50a4ad3841a06347c04ad197ea36c2565c58d00660f7a564c5a3058e2d8423b82c70dce30741428442958f0ab44bc4ac18ac63932118c267005208c255fc54519b92af62ce82850bd50b462d182d118a12ae628c851b199e11a255bc1cb1dbd2a8e335874e954312dc68b4a9f9882123a54ec25f140129be53789e09537057c0ab888a952f003469e4a9599b222b20aec15d11651cce2cd85990e6529be5378b7295272ed45cb4a918a7e1a34291834d0b8a078c65c869e951f3bec3104a6f84da2cea4d0c3c91ae91f663ec89a094d70e0c3454a6987021792533c46113190d0e70a834292ab149c262851f1ada1b9c21a848c898f088426484c70bfa168c2bf434392aa0d0c4ab4a2d8b7e28b21b2c36512f928e63a48c291c8528d60968ea89467131426584fb02fa06f2516c2e50c0528ae142868a9453169c3454a2780823c4a38ac71518ea3152512c417015526062cb85ea92e726042a88972938b107c4e24a2389f21a2a50fc527098a147c6bb83f6942f13142658efc933b25ac0cd89568fb311844ce44a189ee128429946c18fb21b045528325156d275e49483db128127360a58178938f151439943e1883e0f824e2c02f1eb926fe2848d58842b00e410a49bd8a0e3eaa4ddc31f1c790f8e2ca83e283b309a40ec49b38bee1cf24d3c06f134d26c62838f1884ef00fc13b49ad942e006a4bbc2c51cc525c61698e128ccb1514332495d997e006a3b8c5490ee100261e680088a6b14d46b048ef8a6e23ba46cc5411d8d0f8e01c83e2912b1a9c6318fae908f14f442385190a2e3bdc6e348478a7a034c2348d4f0ed2146c3e986a0905b034c29d834d0b8a371c0ef851b02a60e4a412c1c51dd109260248349049120565a5826716711d462a28f288c67163c4eb4415882e10522b8c68f1df107de06881208047063444a401b83ee1fec41e801b0a8220b43fb81c5104a151c41c868f0a8620742248e790fba1dbc41a862b19d213bc6a3401b83ee20942bb801f0ae2006c41a86330c56008c08c87e901f229ba011c023193e389440a8d891039008e31588470fde1fdc2668013004605640bc88d883ef07dc408895d0f4e1fbc41a8825002615dc01185710fee1ca4416817902b220f4319875092bb004c011820d0fde1ca40bc87f7105a056441a88250aee15c42a8883d0c6618ac55d4953838a3632488c5cf1945243e2a1848891fb19bc35348f582a6193444b48d99542154455d48d7876a1a82105c20b031a024244bc53f0dee1bfc3eb86f0912b082c6e545d18d22151c22485d0910301ec661487f876a3cea434c1d119ed1ffe1078eec8f8b35bc6de8b408f7719a426c457b81f21a4c3e2455f97223d6a0fbc8250a8e15ec0fb87e91c4a207441a88390892182c3fb869107a6072c2af882d168219a44048caf1079157e29d84c30abd07de009801f03ee1fec10687f7107a072c34987ff0f7620723ffc1f70ff6083441c818d107a))) (q (q (ReplayFast.packedGroup 6 0x1a141bc8e888ca3194465789128ca3046c0ab81970a1201ec2ff86510c9a28541978551138519460ab8ad70dd623e22ffcab1065e27fa0c9c665032e075c7018bef03ae1a3c2a08193124619c42e0c7a90c561f743ef85ff13da356c27288f883271a3c2a481570a12064c40f8823030a19c42b0c8f91b4a1ba43758515038e0724311878115ae388c35384038b66100c3288655019e032a0c9c07b03ae046c0cb862b0326154473987c101e606043ce86c883271ca42a084c50ac2300400185730f9217040c980a48ac32aec1978a12876b1a3c2a48157032e20cc4178ee303ae06143388e03124e142420e8da50dd20ed428a86230f0224e435383ff0a3712bc67e41a1929206844a184918a0e12420d0c94902ae06144a383790a8214fc28d8861041e283460489351256182c28481a11bfa321228dc157030a251c1bc85410a7e37bc49a85611256142420e8c850dd21bac37785190a361db42e28ad71c461d6c350864d019218145a08d3f07b2349c49e4561907a20ec47a891f07a7075c33043b58a7e1ba437586230b8a2b5c41686a70d4219442b042078df21f7c7d6416b95be325a0aec15d1dbe3ba40c6820d05fa0cac0b58207077e3d5408b8ee3076a0f0c47f43b5995e246448b865711ee1f2c2ad42078d1e14fc2a4820d031a081c47f89071ae2072c26187dd0f060ed429285430402240c08b8ed4876b35c447f85531dc62b9448184b905322402103cd71195e1f7448c85c50cae156a0b5c3b5041a06342a0816b1d2e0efc7aa8b01040d0ed64068caf100d0cae48e8caf121505ae6b8816b0c463c1c47f416b8a7e08340c68caf1ae2204440687dd069a17142ad864d142a05ac70342fd921a252441d891f05fa0ed44a1865711de1d0c3e883bf0e6a1b8c1ba832a876b243448f8ebd107a20ec106818d0a823a5c10383bf0d0105760ae8c951182233c46886710d1e0ed435386250e7e0f4c4658cc90a0a231446687a90eee23221e9c68f0a7e23343d488c91c1e3b6c42488c701a6182c56f86a107a6079c3ea81530ed63b2c6b7473f8d1e19c464a83b50d4e189429f821110921cfc465865702be332415c85050faa231437e81df01a6231c25688cd0f52232239fcc950422212434786710d4e189429f87f90ff6131446687a91bde23244638dab082219940b88bff15350ed6347853f0fba1f7c3f0834d0b8a32dc3b982b90d42193432b88cb142a054c466860b118e136446283b51db6232431584011816356a1dac53f0b8a1a84466860b118e13644628e25109219945a083d9142a1504262834d0ff21fec0d48e230e7217fc63e8ed682bb223c43c889110de14fc34783c902ba39cc6e980f3022e22241da888b0cae0ae43e586230f5222321dac53f0a8237a43268d69111905763898841111e1a3c29f8879076a222c0ae8657199235dc15c85050fba1f5444286fd03be034c4438da1111a1ea444443b58e2621041e4888f111a150426281d70d1e14fc3388def110e199470188850e7e13fc0c881ff1bd23014326888905720ed43d4473f83ae1fac3f78c8918fa03cc61f88888d031a0439f8f069dd3230c4688caf11813b8e4848caf12353b7e4418879195e224276bcd2711913b4630588869d9b034c46f43a987521f724d0c1d7134104ae01b812a9c0303b42a28e009d8f1a3c7954ec38a7214f449746e39eaa2c047c145e78bc212e42f386e29d7f181469f4009838e002275dc0f31ce123660a988d89acf359c6b74e9d9c2a2c6a151c2a307593a460798e729d0f0cbc7bd4ddf9642377a534c66714d10f862c383e095971184565464b8d2a192a4dec53913791bce2a286f29d0b14ec7684bd99e0a2f621e9c53b1d210c6e1e9831a941f01bc50748258a7e20925ebcbd71dc539a611c835309b1398e3088e289cc333ac3e24e5398da06144f48c609c9b313c5a0466b8cd60fc2722c3b11b0d390e6588e3d8c463c1a718c1750ea138b650780029c572f7c59c4e298a7e035c7688eea893f127c3534a9b9536104c62c4e238a7e0d342e28fa70725386e28c87908e8714fc3a14e158aa22f02709cd9118b22a6a707c2111d7d349e2008d27092e047431a84249bf703743304d7d870619a40b986bb0d7a07046be8dfa88d7184406b8ef91b821464235417182e21d42703c7390401380e3948e0297df12bc227832d8792045c5f784a4842b193410a832c9c0708e478b86609bfb146c680466189720f9426c86610d063d146f94c81879239cc08581111bce32026fdc9e50d1537ce26286650a8a346e5ff8f8482d705ac0b88796952319d44f18bff1a3517fe2628519088e2a4429945c18bfe30042e0850298fb31f434b8bff13c63c7a6f7c0d315be3b7a367c6690d9d1ce629281c30e7130962628eff18493756252801a91eb08e447a84d89ba3308c30e439b8a720e6a6e5c3d91b95333666685528933141424c4d038d1e1562359c211031a1acc278801b1a0536062a38d809b97111c2434d03810e00940b78b2c99330ec464c4ad181a62b4226ec2b3145d044e0c684dd0226340c0124dc58a5608226e1c07d1c212b4656881de986b18b43178c349b7711c407648f18ce223c26d7c5c11801340e6818ef49b5b3df40124ca78a0a01f42e783db1c22329c2144c998476398464c83569b5712bc67d4da380fa27c2682c5391a09) (ReplayFast.packedGroup 6 0x3b64702893510c2138449e44f585e6084a274c153094307141e9896f0dea3242216c68d07a70f1c7a34385923215ec49b432f898a2f5a048c0090122242c668890c863737bc48a42ed8a822b54399868a847314fc0e281eb02360e5c6f7821311123b6c44341679cce246209bc1c502ce35dc09b84e907a502461ce832f0472100c1c28837128a0cac176822b10be08441ca842d013a12fc04881c109fe2bdc18d843e885b0e544a08e251266084449481ad1b120f6c49d84b717710e161ce832f19a208e21bece671e0d08e64488949128e08e43428689070a23a41be88611c4a0844216809d097e3b646e48445128608b461c8657141e281a216c9350c1624ac2e78bc917822f342a68657166a250a1bec53f1bde24d41be892b19b213640d98d9b12850df62e78e9c84732524300891f04723a22197c39d076e0cbc176837c8843334449942ed8d12100c115838519a2217c4a288e7078e19c4712821112660e544a0815f05da24a404e8bb51b9224ec1ff8d6485db0f1c4a28d890b9e108449d83ff096e154c5e9852105d90e5671289330422383c76c839486fb06244488949038a1a143448385128e0df44308e25042223a4216809d097e372476c8445045a35b4597442d926a182c49581370b9e250c599854116690e564948d8912750cbe1db839d065e08e4201822b19a2217c1bb82f711cd08ae0e28cd1107220dc4a283c7045625bc0f989330dea24ec64e842d128108e64a48891128e0ddc474823905ee218211cc37711d2062429f883d107607146f78935047224f421686af128604dc49542398a7e37bc49a81c5109e1c0c3828707069a17146bb8cb70ee6078c0f2894302a60c9c6b782390d3a1a7c1ec892b0a2e349a197c395065d11963158dcc872b0edc1ca839d19a20bcc42f4395872a0f1c749442d9b2212bc2a184c502e219947098c5918fa2ffc27f8630880f150c16582c91a7d0e5e2fd862b109e2fdc27987730fc2351a1cac1c5077e0e541cb8cd1128a08ac47881f31266189449d85431e5e12846d5440399a2223a197c39d12920cbc0c4837d86fa251a1e9c703125607bc42780f317d624f21bec53f1bde24d42a181c505960b241788d3f11d224f442780f90e061c1c1a68d770dba078c4a1812302a601f411c892a865f0bcc43042a38b9e272210ac19d109601fc42a419d80f601e446e414790ee245a086cbff05450376697841c813f056456840738c461ea2004c15d032e002446088cf11a2055c29f868f0ab2232c262854100e6212406e88c7119a182c5a586a111921f5437e80310f22070c612810d118a102c04f88bd06fa06740378dc91d9e19f43448683085a2ab40a38de8821b230428488f881bb230403988490d1e156446587f90ff6065c08688c511ea037470188c2821b233428485490d1e06143388da511f2145437486230f02351c3d483ff0c4a36ac46440738a7e065c08d8213119a37bc4638cd91db6231420188c8801301cc485890d0a7e1a3c004885109e2083c506890512062424315860b1f1a33da004c90b0a7e00244818def12110026484890d12161a3c29f8805021a241c0ac8d050ca6085420b80091b422412004c1590a0e130c31587a91aba1f74203834d0bb6077c0f180091379085608d890b0d1e065c480807b08ca14441db8bef120904364038809021a23d41e988fe821b242408d868f0a7e065c480807b0a222414257810d065e000a086c44f095e199426285430d1e201c4048751072604343e586550c4632c447f4073832e055c039817b042a250427a885f09e2083c506893b126625146798929097e2ac438983b689eb01cc10a89410a0e130c0d0854902ae061433888f90dd21bac3118781069a0ffc64881df0d4e034c31289331b5624ec3158944842b08540d044038802194210ac68f0ab232bc48c8ccf0d1e156429f8215125e37bc49f42158d1e15644158827127e08544928cd70ce21a3c31587a90ac21f7c2728f9a842b19c40c2854902ae142420e8da50dd21bac3628515038e0724311834d15ae13d46a3840303bd01ce0d08073042911962ff855113860cbc54c421586560de40c28671042a217c278820f141a3b6449d8933128a24a42848770842b061426681570d0224cc06981df0df21bec39a89ed0ed210740ce892900de01e447385e91d2a24ec5f8821508c91a060eb8185106e065c3948661128a24a420e86e90dd6188c1a68c910f522fbc49d465583ae31f2328c1570c561584279841d0dd21bac3b6834d1c36125a2b0c68f1ab61a9c28c8ce30fb901ce0d0868f0a7e150403981930ac2170460488570ce2182c5a586a110b21f2c25986230caa1a9a2e0c5c110aa24842788b4b12451706347853f0a121704278865110ad1706284868f0a7e1704496865191f2182c68045c18a121a3c31584011aba14546d245619dc61c4c42e4193832e1ffc42e8caf10a6075c70188550a121a3c29f854111f21ba437586230b8a388c3d486a101923afc42c407383421a3c29f854102ae0e740c986511bde205c40d8671195e0de448a81d70ac224842e0892d0966102c32a86a70fba1f7c1a689ed00e606746c688de8cab189465545c18ce21a3c2e045618ce20614347854902ae14242b0465182ae24c41bc882d0dd6067403c83b585e223920c9c1a1076a064c1db865109b2)) (q (ReplayFast.packedGroup 6 0x375200ac0151b1d287e21c80410bd6287c70e8db4944313ec0de4a1392e62b1c4af499d969e2e0c1568a4e921b3eec5174907920e270a2aec2af0ab9242e0988dce857f02f415f8d34921301ec4e1470d970e38645294633858a34d22aec55d0e1a18ca483ca2f023a29b23e3c05d0f8d24160308fb29207217c03e89288d73149435c402980aa00a2480ca411492098c4d248f58a463132477c5251af523ae4f58a030562269246cc99d130900ee099803b1d3521de1928bc6849721dc1258b6690ef21dc12f8aab168d21de4e9825d13e5206e40d8877173e09745aa482b90562f22460c133015521e64e98a03055e27aa18cc879168a0c645524879862e0c8c554487790ee206a403c807178521de1328261168d209e4138a6e905b2a1c50e82b314e120164028b7490572d541578b88904f209c130826713a5209e5aa8a0104be2dca40dcb73167609ac5b3481397862d4c1598a5290132d441578b84900f2e1c1578b52900b2cec1578b628fff06bc28147ef88c2221a031c11900c6311a014c0290105018e03181188f3f266c4c684cf12d51e7620b84c087f3105c1fc479182720b3407647778b460b1c5b0477180763aa23b4cf1b11711d6e15582f88ea322ac1e188b88e872104442807d10e51cfe6aa8c608e6b22ac1e288b88e5f211407c88b08e5314ec79d4705918e182c46746c9919a1b244a346df8d662522357c6af12691b261e2891a8d670f1448e46af878a24522c1c58316250d461a8834f0e9d1a7e2b385750c391a7629e853f12651a064678ec7119915c64a0892f0ae2232a32ac211013a12fc73e4101842235f40a88e6f03ae040440c4651935224ca2ffce49118d106e5a083e507b20374494436987b201bc1bd836911d21d4c368841b12551266278887d127624cc105c4490c5608e2080c20b09e2063468a8101040201bc35980f31052204c24c8820880b141c0ac84c3039615246588d5d0fba1004202834d0bb61e0c0f389bd089600cc43145c1922e051c7c645b39a32399c3e5456183960f4c26c451d925e2b9449f40dd80f6142465b89ed01b9142e26189bd1b9614720b5c53f0c16034c0b544f5841a3344461445f82b2130c0e5853f1a321f2c3ea87850dfa1df40f3845f13790f3e261853f0dea1be437f878507fa1f5c22389bd1b2a1a82038c671030a15243ba877f0c461e0436287a90d4e16cc0cf841d0c4e1e2403883ce89bb06140d1819f083a23a40378cdf12551366466849795ca231a248ccb107862b821d4ccb107860a62195ccb107860ea211cc5490f061dbc3ee8f8b092d06862a587830e061dbc79041939186246c429891d122e07141cb41579ade15042854137806a2c72048ca49168e0ab45c0406b963a1374562400988060244004806b032e2434485853f0d1e04dc0ab817b120e0564484832b1e5631dc0c94157826e01ac486890b0d1e14fc0cb82ab1212183479587d50dfa055c0c989030c420cac3cf80d714ad064e43e8ccb1181055e485868f0a7e054c6b783d902ae11ac481415790fa3344460413780d62434485868f10a204dc483815915ce242209bc06b10a22434485868f055613142a08239121219943068c3d03863744747406b832e01ac0bd81570656068409b8561128612444a441378326250c4a48861026e23420d0c1a110fa064a195c2ab0a8a13d20c9c157032603440ef86f90dfe27b43eb832b06f233c44a0432b8d1e1244795893e8327217c248885a80d715040ab806b09b219441958ee30d1e2b9c0c982391812170226cc06b09b215860ab8561119e233434786711e561f2c3ea86230dfa351c3d481df0c4a232406b8f31118d13660cb806b055639842a081570472084c2a984d9152e344c5628a2f01a20acc42f85ff109113666b7847709b119460ab81970e261ca40eb82ab1cc2150426282390cca374426c8a971e2e344c52282dd079232246eb8d0d0aa234f226ccaa5156a1d4415982af1442300c553406b929206841bc88d100d6251c0e285090c1a1e444958e290dfe24d43eb8f3d09b1180677f8dd088072b8c0044395838a08ae57f8eea82bf1dd43bf86230dfe352c354415d80de03be3ea86df02490246048800902ba0aac11586210a8a0e5430082ab077a100c4a0893302be035c55a80ef14ad100e76188d6872b0aac1de82390a8a100c2ff8395128917fe29f88d684730aac2ff422b84563894201422b84721804115885f10ba18c629f860f8c1a235a300ccd1121508ae668822b065508e6447888d047221022ffc0ed094218842bdca570a8b1514306860f126515164a28611126113d63108ab48963221c5a588888943034406b885683672d6452c82ad1719024600481b30121040e2a284c50962113c0818abf18b237420d9c89105fa24340e282ab12920ef429f81b31286057c0f386ff0fae23ac4a341b3929214fc17e81c5055615040d98c15128e183425088611c4a327c49a86211d0a295c46c81e6894314fc6f78b1d145e11fc49a42fd81a2035c4308e25126906ce0e282ab0422218406888250df61bfc39787d7128e18347738c3d056a1934192868d142a38040d98a48812323444488c9511220bf44684009873a002404884f519a212840ab890a8ac3055c25044f581220024486894906f2060c0cb81c503d6124464289430a12150449584f519b2) (ReplayFast.packedGroup 6 0x261c17f84f48f1f150c54388910de6220c55682ff0986222a379c68f07620e7476387cb0c461ea45f7888885ff1a3c2a4853f039632c43ee834d0b8a1e0c6d38cc71e750a8e05b839b02ce065c17f821319b23b6c37982a305f3334443042a3838a3b6c66c870b054627041d882f88e1701ec495839712451bce468865b8d1e231428888c885ff02dc1cd816705fe336476d865b073a0ee4379886110aa31fc42c46f381a2126c729892a8cb73b6c66c83b11d7a0a8c430836d90aa144442c42a39db63364151891f125624f41b6807b08021bcc4a142a39d7a14fc30781cb06da0dc403d8cc31382054c1c0868909a60a8c471460f9226162e288891686db06141b642ff816e0e6c0b3855105fe0e741dc858b10c21a3c2f9cec70f96188c3d48bef10b1162e1ce80d1186e126c49581851cd2142c4a1449b8d1e3b1c57387d302a605643d884d315aa2fbc49b42ff8aa202dc1cd81670a860ec475e82ff10c2214c2a48cb105ee188c53c42ff8762154417f891f030a0db44a18c371cd224aa1b6c1591bd6322a17fc3b11d7a15442a1854905fe0db461b891306e3390c492436d8762056417b891300f627d41a289b685ff0ec4155853f0a860c5473482ff1232072c3388185196212441e187dd0fbe1f84180834d0e82171439d877303ca0e3c2ad8f3b06e203242c5865b0c0a181c69f848d0f7224dc2238c290c561e3c24d42ff8a92130c28381591a0a0bdc32786531016203c0388671030a26f464583d90dd234ec21f42f7839614fc0ac86f705ee0b541e740b78736059c45c80b71c4a21f4433889903a20ec41ce860d135225bc2878cbe83a322e434788ab0e6a200c38587e516721aac7a188b0816f22e405b8867150e1aec44c81cf916614dc0e783b10c1e0e720e7c8ab08ea22e205bc84511721a3c2a481cf0aa202dc1ce860d186e22b433881851cd222cc26185370a0e3cec3e587d50f0200c41ff81a31f4a226a0e7c1a5117102de45c868f016e069666c8edb115a144445840b78aa202dc4598fa91cd20d144fa88ac80ef073c03b40b78762074403bc5070a6e130c45588b90d1e15243f887f50ea219c40c28cb106da1f743ef830105fe1d042e2878313da1cec3b1838f1e7606941b885b70be602dc304807683a30ec40e7c8ab03a2073c2838537098622e42a487f10fea1d44338818519621f743ef85c513da1cec3b18f3b0de206941b885b70c12181c327807693eb01ec4fa439b916a251c1cd888199a223321cdc9470d1e152445a816710fa2a1c42e888d07360e7406881850a1624fc7348e23124e1bac630450b82b23824645439b8a7e150c1d8891b03960e6c49f815903c6330c37c86ff079e01ec1fe82d5124e12e4285439b9f5239a40a98881124d0bde5558c8682cf0bdc57b86af02ce334449a416782ce1abc0e28b9111220e0c4238861042235f40e0894302a605bc32a839b12551abe57c88ae82cf059c57f4305926a1abc48a808506fa24ba0b3c53b0c162be40e2816707620e7406b8ef91cc60c14347894282cf07140c18ebd0d421f2c3ea86fd0062078c645815309a6059c4a14aff915e1086210893495f32e4445c4af785ee22d4550c931128e2a84446838315ee21741088d7d038224fc0a9816f186219543ee8d4f124d2bde34781c501a63be457c8ad7873a0ec448d4aa1928e1a3c0e281eb1df20e741d8891b0d921dae1be8085127d0bde56b82f70ed627e443788d1118e08441c18ac71afa07043ea88cb02a605bc3be8db10caa23124fcca8709e222444438f8f1111197e32f8ac68ed72b7c29f8555118e37bc42445558a7e2a1c44384699bde210217bcad715ee196429f82f711a2231c382868f158e1f2c3ea86230ed6117c46183b1073a035c33887a90d4e23243128aa1088e11a222fc8c7158e1f5437e868f0a92117c4658f0309a50bde389820f09e214fc1dc8ebd05ee24d440b8915125a12441808cb10c561f742e28f3b0c12101428e8ed918fe248217bcebd041e13c429f860b0b821a842a084d30cd20d4460a8b411db21f541a2817507b2155467a876b08c627e422482f711c1170675e84f10a7e182c35087cb15fe170448f4aff89e214fc0e58aff127a250c2e8c4c30ba12bfe2a4845f0a39196644c88af117213c430587290d1e22c43b4865895ef2b7c57b83b115c52bde1ce862101da18342508a4d05f30e0417c4ae38a7e2b846f78935122a061465887df0c4627b47838c8b0a392b86430885715ca214a56fc899115e22e4563868f0f96188c33887a9196235c435388b111560efc31281171bba15446eb4ad7919a2afc45a853f126221744a380d30d1e319448d83b1073a3be43088ab890d718ac4354abf8e262a3e17983b881c3188407680e08bef113c69f8a8f0bee2afc6114ad58c56397a563c60b0e512b1630587dd0b8a1ca255fc4f719f52aee0ac853f038a078c3d9c6f90dfe0ff43eb87b30a152ad67888a14950f08345434aad9c86220a555c6f90dfe0ff42854651838a1a3c77c8650954f25bc3e547018e020e72552c891111e2a66668886e952f233c5f9891c950f2cb41a28d1494f33c1c42d4a63823a298a3c8c47f0f2129c653c82ad14e1293e52789a487c300bc1f04a6f86462e724ffcbc113fe107c5dc4a4f93d60ab44e941d397120ab45aa41918322074a1ebc3d507ae))))) (q (q (q (ReplayFast.packedGroup 6 0x13721c9c009150e223c44685550f1e002425c84af089507966588882839f079445b81cf03ca22a4003839306f2219a1c9c1e51172073c1db88a9113222d4361854f03df1c0445984c50d1e1fcc3fb89a912de282c0e1850f0f961cbc5638393115e06a43328c7c83cb100c0e7c1ef116a211444c81cf032e084c45c88b706fa0ec41ce896f0f561f2c56a81e486fb22e445587351cce07cc3e581e591622b1c76d88ae839f07bc44c8845116a219c0f288b90d5e1aec0e741ef86fa07bc1e0c949119e23ec1e0465b838a252436f891d03e6399c49d86f51db6142a1bec9870a7e07bc0cb821306fa23346f788c711a2336476d865a86fb07bc0cb8213038a060c1be83b1073a209437a8c0f109e0e145508edb12710e1641286ff0fae211c76389351db624f21bec1ef032e084c0c9891b0d921dac4a34193908e0c1466c8edb06fa064c48f437d838a1c2c0c187b9070a134c1be8153125626fc49e4385870a250a3dcc50702b21c7619b86f686d7071446141ef86d6084c0f781e510bd07be4c3836b0426153c2a8800710fe3e7c29f8def03de0ec438e88d1128624d448f84c302cd1c761d88f9f09b3334446188cb118e130c17f41ef8a7e37bc1ba839d077213644688935038a209461e86f50d1a303c0c4883b107a07bc42780f3127a1f9460244d98a7e37bc3478c3d038a1ee4463436b86d6217c0f2888e86d7001c1ba853f06d62194446436b8a7e07040df815303020dac38e894686d722046af81c106a61a2c0df818f02de3c74576836b0fd21f9c39f80250c0a1834305839d10ae0b244db436b8d1e357c0e083530d1606fc0c7815302de3c74576836b07622b9c1ce436b877238dc16482cb1ae21f8c1b58cb50ff61fe446184d9004a26de2a18cd908a62a7a43fc881128d2196448886f108237bc0e28887072e3b6c444471d91a221840e2884703c624d437a8cd91db6303c3b6892b0e3a24f23ccc8c71db623222fdc5fb19691cfe424886110be216c38ccc310a6e21fa359c2f510920f1c43046019da2223a2e9c3c3110502de05b89488ab3190468f8dd0880f0f1c46742f3898a180205bc6b3119d00c646583c51231001e2e9840710ce02dc45488b900620ef41db88b70d1e156445982f3116e153c2a888670fe61fdc45a88450426075c00388ad0cc222bc612860b16962eb445886891d29001e03d89f513b2001c4f840318ba622e42038867016e22a445a83b7116e1a3c2ac88b3182a00c450684b7115e2d2c458403190ce22a445b868f0ab222cc2a088b5108a0eec44c81d7030a1c644588edb1c0a22bc61288ad0c162b1c745850900f61f54342803115691c663478b4b0a222a5445743bb908a15044338183077622c476d8e05115e22b439f8ac687771fcc3fb83bb16960e5c45688af0386198233cc867117222a433c88aa880f02dc2e988b511720ef41db88b70d861d1c2038703972222ba203c8b511721b0c3a38211080e22e4347872f14151c0629b865718dd1b0e3478671052a1f742e28ac7115e389466c8edb115a22c461f80f30e5e39c444c42958ce2342c61883bf052a22622e9c0b70805142e6e3893289eb01f44e444ed9ba62c0a05bc0b7116e25244a284f50a16174c467849990fa13c4499893b0c561124389891d0d26126427584ed1ab5126643e869d03961a4c24c45d3911e0f040c181c50e31142e7128a870706084449988cf0382357c6be816f06a61a2c4a08655078e310449489f707b624ec25b8ba889eb02dc4a488b7062a217c0f2888f09ea0ec448e82971282134c3348b41068a0d3c19c83d90a1615444fa89291cd21a744998add0ba5142e58a89c115862bec03c86c2852f072c29c8159052d13d642f88b7073a03440c2850b1282134c3348153068a077c37c841b0c4203b42a28a4c89d31b3c4a043c192820e6e27484d283cb252445b8a870706233c0f2854f1f3e250429c82a3076211d448e42a3916e071438041e589d207020b3c1c50a9614fc3488cd30e060d342e2878303ca331c35040b7816e0e6c0b382a31c4a21f41e08a9911210f0643e84bd0a860a6c668887d0a8612f414d83c10d1e2314338851111921e641d8839d1d8e1f2c3118f430d4d0f067348bdb07820ec41ce8ec70f961f54311803119a213d214dc53f11a2071414d89431f5239a40a9892b03c6142464d429b8306152c55d815919160a6c6484799880e0ee227ac8c9119618ac64584f31a8d0f063478549097a150c1dc8bdb07822aec48c89371c56200a1e0c68f0a92230c17b88ca854702dc1cd8167054613d466c8edb08960f04430884110aa219442c88490d7619c461881890802216c3ef84c30f310f061e083b1073a1cac468893d038a209407c86f519ce30f2395c68f1d8e317c3e5862b181e32d446443c187961cac468891f11220f041c18b0a8e572a641c18e3b1615112e29f8315150e2244420888511121a3c33886f30c5610043d488951ab6220c62f87dd01ea1464225849107860ea43a085c506020e3c2ad872b1e7513d62a8878f04260e0c27a898785f2212227ac4f507620e743dc883d107623440e28825031230f437a868d181e07bc42780f3127a113c25287e589ee35cc0b78e128f731a3c7638ae7187a1f2c0a981c50c4635cc3d486711192146c35344f5879613d4468891f07822e9a27ac5431c76) (q (ReplayFast.packedGroup 6 0x22ca000c1eb00de000207accb10fbe32dc3ee87410fc619c4315840101ea356c28c821a800314dc1df82ab0d1e32c43ee87e1069a1d042e287731e76181c0c3885510b2211431584010396079c24e838f0162000479941878a6e32c43ee85c50572193c79d86070c121f7c65b87e30d1e061c3fa87f1115a03d4458418799621f741a685370e49057e1dc8383000e03dc569815f030e2b1c3e58623196220444068f82830f206440e8f8282bf3d5402d8cd905e2390207bc15701ee11d446540f782ae057c24b815719b203da0afc47502af230c081ccd1115503de23a8103118903d62828671098615242008c3f19461d8421180f701ea172c0c383dc82070ea444c40ad8a8205cc551815680e7220c448888f06a621ba038c68f15aa01cc3d54007815a22d40388007117222dc3478103115e19640f48ac6820722e445b887d1c4a226443381d1072621f444c83b1073a18340818f3b0a1e26a2081c87d154e2262056c071015a083c2a7855102be001c004820907620e740818339119e25241ca89328673151434e80090672234446382cb06d3035c55c43398a8a00240e282cb126a035c6a642cb8d3a3cec3ea86fd03c6054c0ac84d30ae1040e00483c100120ec41ce89ad06ea14fc16588cd0ff22344763868f0f961f5431186fd0eba1df419c88cb098a134c3348dfb07e238c40a98739118a2a440ef868b0c96032468d81030bbe232459b88bc867323340ac89bd03c6077c1ec81c3019217dc244848b1192149c2ac862b11f90b2e29f8009135a07140c18cd1107602144a184d31bf6054c49581e30a121be44f6819f00fe0bd44744085830607142a584c30a0e056404281e30df20d344f683fd033e0da44de4031838a1f2c3ea8c0f0dfa32f40f1815302b2134c0188942815b057c03880070012283416583b1073a18842a28ea706721c4c506839d0a8a188475381530d3a117c4678949080e02b222fc5451d4e054c08d845f11a21a043e5837b0ce2188c45e86b31a15117e34e80ad06c62c12165c07102be0ee455f82ca880b3af427885c1126a245440b892d125e1244315850702b20c0426a865308090b2e506869d0012106c1658949123a02dc0ee84e901590b2e0e28a0d0d3a002400383751d7a2a84182860b0d421f5437e81e302a60b2c5d7441b8012233446888cf08be230a0afc071000e0dd4004815f041e345443e888d13f2223a0afc07102be084455243539cce221c3e58ac682bf002410483b1073a057c437888d112218c444741e98c2a1f2a0afc00907620e740388a0d0d3a001c1ba81c115da054c0b7865503d2252449989411252101c06b867102bd07a600383751abe00240e083530d1617240388aed141a05bc32a83b1073a0ef40f48aa0877b1a7446888c70bfe1a3c23541e98012054c1d8839d0a8a07140f487ad0c7907a61a685c503d23b1c49a4209951e01c20e7c6991301057e0af8db080e3073c0f58071116a082456f88b687270de4454420980e20e4c0038375039e0824433837b05e2226a1c9c071000e0dd40e7820910ce211445a88b9116e0ef4347837b113606942a88c37115a17a47348fa51d2a22cc1ff87690986141c6ae420983d61d1c68a4071839e001c0048a8700e2217442f884110c2082442b860b158e1f5437e839307622b821c9c39d01da188425089ab0336077a104c0710012073c42e8861040e0ec4429885f150e2104003837506f60cac11d884a840f217c347839d0be60ee2038c00900e20ec41ce80d1040e03b43108545146e15445304207840e002403883b1073a03440e781d7150e001c1ba8543072620d4418894506f6239410484dd0cf6106c03d892689bb19343348d05127d08260eb850109f219f4548823f05220b841718208883720c441a8a690d16192c2ef8df31a3624fc265894d02b23bf44a743938a86081c004807107620e7406881cf03ae001c1ba8393107220dc4a4818506f619c42a488e70836154461b89290bd2110c22284fd09ee10341f3867b0cc6346a20dccd91db624a449d850900f6100463689510f790e4e004807107620e7410380d1039e001c1ba860d09360dec47483930aa230dc49585e9088639a427e89430cf6193468243938a86154c66c892b00f6272c3c889a2840f002403881cf150e223c448888d0a7e1bcc6f7888680e3073c1dc8009000e0dd41c98071128a246c4a3837b065608ec47240718012001c03884d30cd22d040a983d9083615441b8891d123e14fc6f78671122a39a4489807b13e203741034371839613745a083d9001239a41b8441b8aaa072c20d84dd8d3a078c37a862319622524225cdef1269106e5a083d919b20dc61b889491256112c37b437196820f642668371083636da1b8c6f706e2112e06e86f880e30024003837509ba15442a7844b123a202c407891f12323af4682818506f619c4261850702b2193c32988db00e226f41ec86d1122601ec20e89f113da081e1b1820688970dd422582971292250c75e818506f60bdc3dc88e90a8e01ec49e85ed12550a5e1ba829712820dec195823b11c5137626e8555923a247c29f8ebd1bde245466c8edb0c1d137626e844b8896250c28e894088971a740e5844a89bb336476d84dd1286249449b894b0a2113760e585390897141c0ac86a503c6193437a86f913da0ff44de83d91966) (ReplayFast.packedGroup 6 0x188c3c087a91a8e0ffc67e88b080e70ee403888ab00622b7c42288b90002219c003806f030a32c43ef89ed00e622cc2698e6902a610744564073917222ac65887df0e7627b43ee85c50e8219c40c287510d1e15243f887f5098614dc28380770ec63cec15c819f03460dd430486070c9a193c0a9815b02aa226c11d835d05f60dcc1c685b700b221a2038c4030062000404283b100e20e74389860d0a7e23443478ec70ce21f2c31187a90d4e23243128f31118e0da40894071810a01cc1d8839d0a7e01c4250808703be1bfc3eb8ec708962182043c53f02a60564269892f1bde216a038c00100620ec41ce8071000e01bc043886101a2314407ac15302b2134c4a1408787620e7424d820680e314fc424821311a201c46f78798810b02141dc8073006214fc003808708361014107813d1829021e003806f0a8621f425e88c31c6e234407a8e3d1ae10216039853f010a021c5718ae11bde0dec46f4087800e000404280ab010e3af41dc806f0a86336425c8e69042603d46d0816481eb0a5c0c28cb105fe1f7c2718cba810b021c1dc838104760214570832b02bd02160428087800e01bc430891f0396061408080e1128502162a1803107020ee411d80851d7a0004003806f010e154407a81651b22113c6d08d5302ad05960c289170f52183c3ef8e6913da246407fc50702b2067a07ac23b07020caa070c4d30cd2054c1b840879d7a336476d832b0c1d0216461832b11a101ce29f8031000221bc448868f00e60ec41ce8f2b0de61f2c44386230f522224278846880e70004448803110de14fc44181cb00e613c443e88890962221c2e8851c80e72104448800700de14fc6f788870a86220c34787ed0ba6079455687dd0922222c2e283010986156c79d82ff0ca6181c25784b9111203d444240318002001c018807301fe002445488671172340c45980850e06219c3fb87f300de37ec45685091a71021600088671172340c45981eb04260de41dd40738062000400383b100e622dc45c870300de0e74306808511721a3c2a184bd141a04c44d481c30a1e14642fb8f3b0ed222c43e58e650eda188c0f6849e810b0e740f588450426021407088ae810b3b6c3b48165116101ce01881c507620e74000800700de01cc043808502ce24cc115894882cf07140b38891126a060c73181011285059e2a281c503d6044e34782cb1df2221a042c1c5000e01bc042888f1292060c1cd89410203141c6528159066d021625e8543135a07140f5800700de14fc668889110760a6c0c18085128637ec269892b02a614240bf408785f2217a039c39d03d6046c068821300e618842a28f4e80e707ac08d8213073a034466c8edb002a2d740d38a1b01f20e1449d403180020edc039803110ce22dc4558845117207440c34031876e07ac000800700de021c4a48891123e14fc0c180311a321ee418289431cd2134c49581530a121c72043c3b703d60004003806f19a2223c48e8183152e077473384e712821ba464184d280e707ac08d821300e60df445b407383d6046c1098073023607ac4a48193112101ce0e2811b03d6196c1cb819311123b6c0394001810e08447128001076e002445b82091171021e00083b701fe021c20188b9115e182c29d81010e8e0822080c8d71171021e00080ff076e325404340ff801222da043c54300020edc00488a9113222e434781ef11723b6c66c876911621cbc456867111290006000800700de059c08089ad01360274712821107063e744a4883711ce24a449980870b9e0f6c28284d70852054c3aa81bb0eda13fc3e180fe8203000445b8101192a000445b8101041a059c29c800707062b4c7ce8949123a20e441b885f1f06054c01e869303960efc0b5893301a6079c37a86230d621aa449d866f022505ae4a48edb12761ac4617410182ce14e408083b11292217c15188ce82cf03dc4a041019292247423a88ce8003001c00081010136027471281671a420844712894311d224d449583db0c16173c59481cf1655059e1088e25013a150459280ac8203040464a810107620004003806f073a22e4468886105fa1b64412410181ee00040038101041a3e745698153007a063410683b9000e01bc45c883b10c220f44a1853f02d624d42a18cd91db61e5c495893d04021414295852f03aa009477a808b0cea19cc4748d570b9e328c16487cf0ead0406003806f020215442a788b911a2218448f8943108e130c0b38934820338dc45c88d110c206240e28847126a07c476d8707127a1b741cc4001870603dc00089ad1c4a2a3c1d8810104223894003809d04120e7432883bc81ef15047cf400180020ec407b8007041a01bc1ce860d0e7e07a444c8719116507a676380d101dd03de1d88c9501ee03b40f48209915e2b1414a41e98c420e742a284a1146d03de76d80f7073a01c445840f78e560e72000c0f70001061e2d988ae82bf14fc18d4157890e0b5424440f7841a1a3c0ab815f01ee15820afc475113103de22d820d0a9e154426c400181ee2b4c1a78007007a054c0af8f9d07720e0c000818710a622ac0b58914830f057c07b83bf0a3a001c569803d02a606340f58f9d07062b7c570816b103220743cb8cb104020a640ea8dad124100060c6845b19b23b6c00089190a6e006c455880d122e1e5c47b82010dea3232000c0010656))) (q (q (ReplayFast.packedGroup 6 0x1b741ef8495019e35aa11fc0010ce2152445a80e1030a0c0468583bf03ae059c5f789391a8e141c0ac8543098620c41ba837b11ca0c6c14f8309060e0fc411f431b8eea1dfc3c08c730d8a0ffc4938d8d033d08fe317862d03ae0c54419882f13621934329864f0d1630d4692850103aa1c5c225823f004e08dc5af43018a0e056426187dd0fbe176c4f68763137a10740cf83ff07b20c6c493429f86f623941ba8507116a056429c83a7053e35c43ee834d0bb62f5464c839c853f22d408d8363053e0a941ce80d11552344c52340e18a0e22d40ac84c3095e12e4070415b928a24fc0ad81e700020c04043888c860322d449880d302b2039c704850702b20d4c1da415b82b6251a149c5490ce206144ad841c81cf046c073839c83cf21744a388b50012251418a88b519a223340f3887d1261079e45a8cd1119a13c449c853f0d1e152400084490e26041448d81cb196212441e187dd06021d042e287831cf20e3c6e086f10e52258c059874c81c7038c1ce41658ec21f8c35640fd801222d2043c0fd010e233207ec8b5119a0024106818d03960e0c6be8f81128e20c44a280fd02ca24fc0a985490d2614fc42e83bf09860dfc1ce8d710fba0d343a085c50f06079c1c786a1088e032406982930c0a0734498437f8a7e072c36a4345831a0dfc56c81bb068a05a40b584d597c200920d3c45f0d15045609981a6806b00d4567401380260452258c013117d127e0098df8830f004c0c341658026059224ec01309d90436009810c8937004c2f344998026355a24bc0131901124e0098d9e88d7004c33041d580260752234c01318f9117e00989e288bb004c6ba444b80262682211c0131a19106e0098c32880b004c5ec4403802635fa1f8c0130e110f760098c5887af004c5fd43d5802617821e7c0130e2103f600980fc8783004c5ff43bd80262ff21ddc0130afd00960098024877315ac77943b789f606fa1d8c26d15850e3614f839c82ef0c54360855f02960e340bb439b90ee2d4a1c6c38d0d810e5620b85ea871b06a450841ff8026140c7d981ff17f10e162cf8f4886ef0ddc44d437d858a30721bcc2c504ea39421b9c4fd088211dc221437199f205aa178c2f107390da600487f281db148c6ec40e788b60354308862101da295a00fc1170425004e4d6801280371a3c72e4013803e004c00d85770ad21fa43fb883900023b6c40e88350c36328200fc55107ae0bac59040138026007c07380e9059a25721b0c31303d90b5e16b8a450739061e1c0818682271424089435f8b9e350c3ca435d8bb60d340f08f1513790d6e398862b0f5618da1acc62511e10d5e33489c6866f141c19b4353830a3e521a8c159030a33b21a7c55f0e4e1b021a2c08b19590d0e0f5814b03d10b5616a8edc867308cc6e743379962323c3ef433586921d3a195c5dd0d150c8601f803d03d50c6e037843e860b211c49642ff80fa244217ec07d1ac10be60b983830cd21af435d8c2d03d50bde111821d03d10b5633e8c5685970e040f542c982a607aa08fc53f023d0ae60008e14854700045a1412b864204aa14dc0011ce90a660008e8e852f0004746429580023a22115c3d71bc1086e1eb8de281e30004078420984be1572103c0011d610086000802083e3083468a403b84f600ea093c1270ee107be000835e83db00041ad41eb80020d820f4c00106b1077e000835683bb000474c41d589f22a420e8c3d51535073e0008334839b00046c9419584ce06520e1c03d160d06961a18dfe83272b246b641878c961c24345416b822e006c3cb41678d2e229a0b2c18d167d057e2928c7a82b7334445a4157878e2e920aac5cf00fe09c208fc69103961e12089c37b1d7104060e688aa81c3249c49c854900f610040c286710fb502163b488b480ef354c699407180c2301202ec4490c563382003c7c9014a01740308c06800300040038944802b045c6664007800222d400080e1111a002429f894709ba1a3c00a8931000e24fc2a084d316820d441a283d908d60cac56b4007800224c4003806f0a0e056403883b1073a061406b807680e3130c00089310d1e152429f891b151e072c37b885d0dea1bfc06987850fae1e4c22e8f3a802b000441a883100e2001c43e8085127e134c00a8345069e0cac48d4085800201c443e885d000e01bc08083b1010a0e72080c1590986150c34785490a7e0004003806f0772246c0e582f70f721bdc1e784b9095e13cc37a86fb0192249c49c86230f0a1b7408f84930d4d0386038800900020e0c5698947069e0cac043cc95123501c600088b510fe000603888b70002100a018c4bd0915000603880010062233c24c8948810b0344039c18500ed00060388001000e01bc447885f00e624741d8839d01a2061403b894109a6054c62840778a0e056419b81de80e7217c447800700e603844a040738396223c0378185020101c60188001000e01c43f987f710ce226445c807700e622a41db8d0303ae22cc2a08015115e3a1c612860b169622c425988a910ce0de45d6828b070d00562a087c9098a075c33286611522005448280a480ef226443e865880e701c445c868f0062226400088670fee1fcc0038adf0a8601cc1d881d7073a18340d2855100ee22cc26287c909a639a43328b31002a2a4448240778ce206143478549098614dc2838f3b0f96) (ReplayFast.packedGroup 6 0x58c3738a21131a23643f7407f806e00042204075856e25dc01b84f900ea0b4c34540758002014e01b84c502c61b9c4c2879f1306169c1bc8364806f01d41408001056e01144b88229132e01d415b8281008a090c2b280010ab60cc403f856112e609245a68977098a058c373879f1336260c4b5899312ca05144c6812b006e065c4608956806f0f3401b83e100a61d2203fc52b0a52395203ac00100ea131426586851e160a0403a819306020b0203ac28106ea13140b186e7062a00041a483310696064c160816112e601d44cd898d0f3e257c4c1896b034a164447180d7028a249403f8f6a82c3168c1608243001a14ac294846d05b60eaa03ac5a30486009c26281630dce08644c6879f12be260c4b581a5079a22ec45080b1028a01d403f81608327147c26281630dce149c247831a82c700040e7868309ee0a1c22181630b52135c0b18193050f058c26284b91ad9073e0e7868902c6073c2628d6d09ee1864166828706a918660b18619086e064e2628d6d0a4e13dc28f8193056e123230cc163098a35b427b83558972110a0e7c163039e131427b8193132d073e0b184f9039e19ec16641cf8c0a073a144c2f11871073e0b184f9056e255434541638512073c0708163067a0d24000821d053e0b041aa8a2d088326141b2898286ab0a240b183550692288a0e7c28902c60d241aa833d144616740e7416382c613dc21f83d180020b0a0b1c77702c6169c26b81630b4e000420b898d132e0adc1e8895f12e62b2c0588a3882c718640b184f712ee0adc22081330dc9187627c8a6a8c33000427b8619058610fa30cc77702c6000418dc4c5063624bc4cb8a6712bd0c6e000879e85773a04262879f11b2222a144c4f70512110421f83f105760b0a144c4f70512000421e82c38aa225d20b1c31b058612ec29384f70a3e058c24786190eee110230cc2850eb5058e18d816305860c6c25d84f70882185e141875a8637149c28f82b70582123a161c52709ee147c2438489087e10f418d82c28c2b00f401246139322308a308c86b10d9136e0b984da8c1f0c542af8c6b0d8118265d082b11491181e20f82cf005e1b321efc3df1f6916de27d84f7099616da01dc03b1d3600fc16b45ff94e228722fbc5a30092090a2f9ca9d16a917b6000806a8bd728343ad45e7801222a2233cdb10ef6119a2f0c3ff095115f6284834e8aef15f42bb434f83121782003c541000d0ca61a1834e834f0bdc0d340fd805e03f2089c185022504a6094832880cb087c032402180420da217bc2f706d107760ee8368821b3c1408641d189ee07420e7c2f7039d17862f085150a260f4a2f0c5490ce21d8c47645df99a2217a2e8cd451469172e08d821480e3113c2a180708b830c5400445b780da00922d9c33d06a505ee00086c10abe05ec0a58dec8b0300042c04215842a1d0a2c9c973132e0abc4bc457f801222b22bbc3cf0c9502ce2fa80b30539019605c8065004902962cd8a1e80ef00042af407180e201dc052407180b601c2054c417015111ee42d885507b6215a237c47b08dd15c661185a10c3d15760ac89b117ea2f52122c2451e6914e62d180ce87270e4c433437f897a150c1bf44978b4615721bfc48b0912168c22880ce8657117c60342ab8b8e0eea0cac349066233e207ec587083e0652073c245018d021e07e88b5010e23344a380e71bca1f8a073c947128a1a3c04386131199021e45a89471062079c04384d301ee13143348b4102a6012c0b6888d128a390c48d818501ce249c20e86e90dd6188c1a68d7117aa0efc1bf8539071a125c22583330a5a13fc280842303fe037c17640e7916a20c44a28e431236075c3348b4107b2134c0a98541000211ac6a8893101a6039c1558d410fb90aae0eb80011ae20efc1bf853902ce0ccc1e0845f0655039e15580e6822b0aac08a456985562bc22b0c2ab161d15761558c5a87730aac1dc455b855638321cecd11073912c6258839c8ab30aac2c942f385560bca2aac2ab1b75153e155869e8a970aac68945399c8a0e72292c2ab1cc10436086839c840f081c1ce41cd839a0e7224cc4990739125e24b839c8927124c1ce451d8556374228ccd870739143e1558ac089e70aac70544ed85561f12274c2ab1a69139e1558afc89c70aac39e41a585560692236c2ab08d90926155824889bb0aac32040d985560362002c2ab0009136615589b284530aac11444d785562d8224ac2ab0cb902be15580ae89230aac67541cf8556073a1f8c2ab18350f7e15588d2876b0aac68e438f9bce0e721bfcee507390d4e1558ea286370aac7234235855608d2180c2ab1bfd0b4e1558dbc859b0aac60e42c785563062162c61707390b0e169839c85830b1c1ce424184820e72128c2ab04a10aee161839c856f0b141ce42a9859a0e72072c0e507390a86160839c853f0adc1ce424d85760e72122c2a10739037e06f839c847708ec1ce42438556093211fc2ab0551056e30c839c82af09141ce40e184860e72067c2ab0c39021e0ad893f03ce22d400480cf128e251434788b502ae021a067c947128a1a3c45a85390a861524446815901c2033c48d81cb0f661bda067c11b0a86251c4a2888d01c2154c1098507116a20cc417845b0986152433881850602351c5f789390c5a18bc11f83b319160e7c329878b0dd21bbc63a878118e6)) (q (ReplayFast.packedGroup 6 0x1ac0228179042a305410d890c842b05e402282150002153c79f86c10bcd08560bc80450a9e3cfc00488a9147a01da0bcc04500d61602022c009000201ac1a983df1452140402282351abd01161c98179008a08521a9c52500020d4c2a78f4100122134454406b80021d6c16c800906c222a41b2836d0d82157c51e854f00d50db63ad82d911520d94035836b8b3e0d521b2c0bd022a152c14886830d810d8616e8001046a0afc483804886b7034452b43558bfa033a1a4c8b9078e226219fcd6d19b21b9a0e7ce1f13ba18d40e78ace8053161c01442ab89ee1324155431b9d7a1a4c48e419393b609ac0c94319989e15c2180c11b0eb5048e2e58122820304040e5836a8203040444c42ed8b3631a2168cecd10950b0e347860b06b50aee211845c8053107c01440d781a6035a14bcb8f055a296a10dc47f0d7d022e33f8d5e8093218442280490bbe2122029c0131d3e0092024c04910b6014c0454113841a0d12045c04910b6218442f808b0435012608980f710ba217c420804904370c0418c411380122112024c861009238c43358541098a1f9c42f868f0586214c0eb855109a611ac0b688550a222164234849f0455022e42e820d099a044c045884b1082211428384c310be061410d82970b8a3b1c17842978d1e19c42a487dd0ea6351c3d483ff0c4a36ac42c421b8d1e215c18d865f10b1044e422820d1082216c42f868f0ce2152428384c3030a322c37486230f02351c1ff862510ba1ea442c8d23063501264308857009221645a5885e8093083402482d110a612cc2a088450fce170442883c9022e3b8410d4049908221143f388550a120a5c3ef89ed11f2044c428884b09a619a41c082bb02da05d4176804910a50a5e42b8cb110a6217c0eb85410c16309414b431b90ae218442e884515ca214c338860b0d1e216c64a8841030a056418d86a71a1618941df8117183e2fa4223853510a90c6e42d87dd0fbe176c4f689bd01fe0f64769847a8633215c430885d15ca214c34788611ce61614079885908ca318c3d4430190ba210442f88610d1e0c02029c4c3108a217c2e0885110c21a3c3f38319070621740298edb19b2216442a87a9080214143ef8d97196e21240f8806f19460d142e7884a80a72174422885f0632218442b8ae510a61e9c0294319908a217c430820d00a50c0676d8cd906d90aee3ee834d0c4621140e582bb10bd0b4642082c390c221140e5885f19621f74311834d05773c1c652885a850f14f4069843b1a52054c3b28d668453128411442778026377a114cfb71089011602284e904523dc2137c407129108563048b80839f09b413089e6834b26e41378acc833702ac10a80028327099413789ce805316c42eb841f0f421e8c3a586cb059e03540144179842604da0b0cb5517762f3455987151e45051609c86e482570c6475b40d78c161342045c37b108101fe4c18979063a25aa029ccd110910126280844a8077022c012403782c6012401b828302663dbc31940378002012415b8977008a00dc01d8a2114660b4c30e403b809225dc50b803b006e13140b186e7131a255c46c8993083e224a024c053007600dc26281630dce149c28f848f125e01fc024893f01ae28844458551175e182c4a040d78a3e012426281630dce00dc01d80530a4e123c497807f050604f405585511cfd01260a2803709f2012414183910d15012602484c502c61b9c01b803b00a6149c28f848f125e01fc10e84cb025604fc26080130a4e014c28f84c502c61b9c247803b125e01fc260821d09ee12ac17282df01ad051626281630dce00dc01d80530a4e147c247892f00fe0514260813d027e0584024812a82c313140b186e7006e00ec029851f0a4e123c497807f028a130409f8683027a000415d41458a5213140b186e7006e00ec029859d050a310c00085270a3e123c497807f043a14ac26584f7096e12ac16e82e7022e004c1d6803f009238dc510884312b101fe3ec896080a7014c01b807580022612029c053007613140b186e700ea01fc0a2819b12da107c4924145806e1ddc510803b098a222a03fc0010eee255a03ac7770002255c0298001132600dc3bb8a21058200ec26281630dce149c28f828512ee2af43ad850f111612240cd813f12cd014e160803709f217dc1698a2a8077000403f8145007601d41608161058e014a0b0c03b028a36cc03f803700ea13242658360828b00ec16084c502c61b9c293851f0586122435f407f828a0b7c03f4145807613dc27c807f098e39642fe84e3058101fe03a84c502c61b9c2958529075e11343cf407580761ddc01b84c50996012403a807f058217dc13a828504b60b443bb84c502c61b9c50b81350dca065c22d898d12ae264c4be80550c0d04ae26284cb00ff0edc0bc4075843a00ec3bb8049058217dc13a807f01ae0b9c01d821d009201d4168898b0a56132c27d845d1c6d035e295852701ad01fe13a828509ee13e426382df0b8d01d61608353067a0b4429585291c9e396a01dc4c5099600ec03a807e81af031c2db407f807613140b186e7000201fc19f879e80ff132c264830f007501d6024833d02f900ee000899700ea01fc01d8275072200dc0b18a230b7e2af201dc0010a4e147c26281630dce123c01b803b01ae257a01dc2d904ea00dc0b1803b04ee04ec73f40d7898a) (ReplayFast.packedGroup 6 0x2214168891303361544739858501e6248c7ac82f10dae048a168c8ad039632c43ee8623069a3c1c652892484ef24ac2bf801f118a22b44948c9515a6244c0a987be833b249c00f88c512521c4c489887d033a24aa114c929115a007c462800912561a3c13b892704523cac44287cb192a188c658891284532154494892704522b9c0a981591f52249213bc92b003e231449488ad0e2613c443e891306ca06765728920803f24a44958cd11159005647388e911ca067400a84b3097223847c788de802b23a40ce889b11ce170446a88e50d1e005400f88e11f1e237c3dd88e30c561ea43ee87df0bb627b40bcc1850986141c4de80ff19b6357200fc19d002a065c0bc827719b2007c5f542779136239c47281791096211c46f419d82f200540cb80ab1096067400182418aa2157a0d6c5510b0900564728873035a23a400a8cd9041a22f43c78cd9041a22f43c984ac802b237c3c684d111c2090445e820d031a0052120c89b11be05e4425824111b62adc4734241913607140bc884b08ce237c26888e1081614f4168878d11d21ff40a883f112de0f4c31287650a2e360c5f382771d8a18146fb8241071a0b5a3c6c4b30972238446f84d191d23e3c47344678012226a0d6c87308ce226c0bc88e709a2154c2a182d103591346474889b041a1e32233c89b02f221cc3ca82d10aa206b646f88dd11ce182c2e088d501ee0e0c47181ad07b613442338b2b146219340a9897103d51e5644d88e911ce170446a86bb11c61a3c25788e10c5623741f88671075222f444a8ebb11b51e4e31283f08f1f238431583f082f323a444d88e702f2150c25e878f0aa505e647388e911be23947c788e109e205e445e478f841e1e3666888bc82f3226c0bc88e888c3118420f8718859708ec165478b83160c3a2f2c1eb138e1d322c0c13f07ad15b61b585e506a915960c5816903790d8e1b383630b010d6e2b2856c800300041ad4783800223aa0d9c00103651dfe0008f7e80ff000403f409180020242386c0010e19058600081608efb0004549429780020a5a3bdc0011035164e00085928ef3000443c4775800220b22f9c0010be51dc60008a4e86530004194460f8002183a3b6c00110551dae00088068a33000428c4769800224020bbc00102ed0e6e000839a8ec30004484424b8002092a1cec0010739059e00081668eaf00044ce41d38002074a3a9c001120d0436000810c8e9b00044e6474980022ba23a1c0011f751d060008f68880b0004202473f80022e6239ec0011f2d1b0600086c08e770004782473580021e32095c00102551cbe0008b7e8e57000460647298002263a393c00114811c960008b3a8e3b00044be47198002295238bc00113251c560008b728e2300045aa470b8002296a384c00116f11c0e0008b6c8e03000452846fb80022a0237bc00117351bce0008bb08dbf00044fe46d980022e1236ac00117251b460008b168d9b00045dd46c980022dba361c00117711af60008a828d6700045df46af80022f12354c00114091a960008bca8d3f000452c469380022eda340c001174519be0008b1e8cd700045bb4665800225e2330c00116b1197e0008a3a8cbb00045a8465b80022d3a16bc00105ad196600089d28cab00045a34653800225aa328c001155d19060008a468c6700045cb463180022e52317c001176518b60008a648c4300044da461f800227ba30ec001156118660008956875b00041d643ab80020eaa309c00113f518260008a008c0f00045e645ff80022e7a2fbc001140d177e0008b5a8baf00045b845cb8002294a2e3c001134916de0008a2e8b4f00045a9459f80022aca2c4c00114e916060008b648af7000456d457180022d9a2b0c00113c1157e00089c28ab700045ce455780022a1229ac00114fd14960008a1c874f00041d344e980022e1a26bc00115d5131e0008b62898300045c444ab800227aa250c001135d127e0008a7a89230004536447b80022922237c00113e511a6306829888cb00045e0444d800217fa225c00103ae0f241d644418002209a21dc0011631108e0008b8a874b000414c83a5138a2022203c00114250f5e000890c80cb374c10f806507ad0fc644d88f111d10f86000897487bf00043bc43c7800229ba1afc50506bd0da61b4838305ed0ec60c882e71ba5066e178819a875f16241308c668077054401d43a5800220121c9c00114820ac45b1436d85020db21bfc80104850db63ad82b6826704cc15b40d981b2139c68483a518410d9600085450d7e265434e891b128a24c449c81cb0d2236043e58dc08453000411486e50d7e15ea1b0c545107d0d4e2ab83a3074a11ba193c00113fd0aae27c82aa862700044bc898d12ca2664586897c84db0004309423f80022642028c32700a108d60008b1a826f000409b4227862615d411f41938326276c11389df13a1089e1368814842b2c441d889c083cf271c0be413382661d6a0bcccd111cd011603e8cfe8053011400488a90052079c0bc82150a8a1a240008683179d085671286830d1205ea0f3c4b7097a046c0f380010a8a2d5c11382f5113a227c4518f8f114905e616f821480530114000849106fe0fc416c82350a8a2dd45018a57177a2f241338028808b05e43ad82df050a0a040228551042b00047cb808682f301ac2a885ec80d7000440940458002)))) (q (q (q (ReplayFast.packedGroup 6 0xa2028c02b06320b5a018c13f0b6d00be38082b30cb900ae02b8063005600c4017832700a21a243b44051850a0052018c02b000a015c39380630e021d6c12d82850e32085c20f85b10b0e389a017c2250062181401582b50e5a1eb400280570e4e01540318701005e046c097852504921c6407e841f04ce020c3638c3b1c6618e2015c00500ae00c409b802b050a1d6c02880b300290146097813f092100ae031832700561e4c028812f0f65014603180490eb601f403d80cd01a2035414082190d9a050c2ab85ff09820bac17387950bea38e438d830d053a0e243be85b3058e167c02886068433018c3ad8281083e1bec37b82e706ce1bca015c2190eb60a043ad825b0092035401586c90b121c542c382eb059e19ac63a85af0bb100ae3ad825b0092033402a82310286155c2ff84c105d60b9c35285f51c721c6c38f830d0d960a74015877d0b66167a118c0550eb6096c02480d5019a085c4e2871b0e3e090c37d86f7061a1b2c36c82eb05ce00ac35986f30ca217d42d9829d07161b5210cc11b025e1bec2ab8b230b1104de002805700c604740248137064e04fc10c857b023a08c411a42198432012209bc005023a01240188285049204dc00a4249850a09241ad8538849312ec35f4137800a015c059c5d704c61a242ad403180c604dc19380b30062007c25f8318806304dc059800500c600c438082190487012408e82dd0df508660318327027e1f0a018c05700c604dc3c984ed01660a64002841f08c21c640a18031125e0bd40ce82630bfe09242b4871c8287012408e82dd0aad04de142875b0532018c0a140b381661c3414281370eb5050e01885448167018c14c80b300ae0e4c0028143043102ce38082b10db1015e13a82d90eb6015c0598137827e04da10cc4c105621c62059c27500c60c9c2ce837e80af09d42d182430016018c02b82750b46090c00582190eb604fc00a8087097602cc00f42198a1e0962059c5cf0baa08d202bce4b064d001617c80050ee21d6c13a82810ac211bc02b80b189420b9c1284057800a1dc43ad82850c1209d42b085b100c61b7c2c3828108de096c2e3804901aa12ac05882190f060f340198c1300ae1c6c35a80b30d520ba4128c3670c2502ce3a5830d0432018c36f83cd0bea02cc3c483890606187c2d982c70c4231542fb400580c61b7c2e380330c320db416e85fd0942094400282df05b21aa42b082f90eb6096c142828d0006196423785951c7e0c9419183170bee18841a9861e84a3018c193825105ea0b74024875300c61544193436d8b8e018c14c82d90ac20db4304837904b60b7c16e87c50942015c2c1437980c6171c14c836d064e0946128875a86db0acc32c82850eb60be60018251827e157a031c2f900c6172c2a885b680c7018c17c82510633012416e87530aa20c72031c06305320ac417c8af50aa21c3217cc31904a20be423c804700c6300c3b5431985f211e42d4837904a20db44bb8063010e1cf414a85d705d20d9c31742f984a21b92166c73d05be1daa128c7a104a2018c03582bd827e17b20a2c69f05661982031c063028a0af4166858108450b36031825185ea0b32031c0630d7e0f940a2804908ee10ec2d080cf0bf20fcc24082bd098a0c641eb81fb0846084c17c825087af11dc18e43d58aa20f5a15ec1450b420b7415e847707aa0c7402443d585b20bd416683d480c705142d080630dce0fd423b842305ba0b6418e804905ea0f5600a83d508810c7618e800287ab1e5c00a431d874a1af215fc4c7055a1c9a031c06308ee1afa0b0c049027315443a94063828a16840b084810272018c26882bf002a0c7416c8665189d0afe17a84810b4204e40a2875b063a313c11085fd057d0dce16e842280c705142d0806305a70d5421140638b4205841f4814504860a141b9849706aa12b416982f5018214ac21d81fb00c50b4e24b828506e60a0413a82f500921d4c17781fd0426110c6b982d30cf50e9608e85ca827314a409c431d89a2101c62742bf89ee13241ea844282c305142d082bd1ada108a0a2c4830d7d04e6298851c815f046c37240438272139c0a2847108fa116c3c88299015e0afc16f8c03004e010c0b087c5010d058622086090e2e1c5435287110b3e058471c858f0e361c3c11b8315063a18cc3d28c20857f1db41d28778843704e415b821b057e1f3e2a881368f8b18d4354866b02861aca3e1c55f046a107c36840fd8e0203f438c433586960cd23d9c557083e1bea3d1c4cf0d851e8609a813908751e7e0c684d48e3b167c36684cf0c0d1806300888c8e0b1c1446646658cca186412f871c8f33336460a8ec88f2f1a2412547958d521acc20f86a48f271584364841f0e2913560c884d48f1f305419f429b898a393211ec025047a0a6a047c08f003d1e36160848a8817102c00f4713975609745bd457d8afa14ec34e88ae8673102c6fb83388daf22dc499809f111d19265968f1d02de0092321c20d0aa515fe03e86088afb1a3c7358d468a2f0c241d344d1989e058e26281630dcd119e04e801e888b190c32481ec864f0c9c1f8c445003d0286050801e878b336400f436587fe15f213fc27f19dd0b462e7823484ef154400142298b9e11920cec2f50029066e305829882470bc400a401b90060f1400d401f8452007c4628929124e067442a892b04ee) (ReplayFast.packedGroup 6 0x12003c945004600c4003805705d62f942908625116e252460480628063001c01884b300ae0bac11988b71266012406985cb06721f340744057800e12cc45b8031126632ac5f48d85119e03cc084852d0a5e071402480d318220b7417383ad016d00c60038031119e36840118944806325140188023804624ea018c007129222dc1ac84ac800f007c45b8031111e142402b893b000e13c446784b712920424478834f0c4a1782018c0571276001c278826f00ae24ec00384b70422154c290801f1c1e250428284c309e2233c4a485490212345c252862507fe19c40c48164800f252400388cf08ea22dc00388cf038a015c49d801f1292152441b891d00623b6c1098671031223b447883d30c4a144c3468dab07fe07443b181710a0a2502018c8b7000e233c02489490d3a24cc069803100ba01c607b800880bb07144eb896f07a61d9443a4031809222dc49980d3000e007c447821300f60d8401889a305e202aa018c8b7003e012436b8941000e233c0e28949085a00c2003c01f0092015c49d811700e2017448e8c950b0a0f2444786d7191201ec4a08501000e09da02ec057127601c44a486d300b901c6024801f0a8612bc321888f00e230da02ec8b70396142c0244057928a008e45b8009116e252401180490bf6233c41b8057123a0c6c0e58cb107861f743ef87e10bb627b43b9805d0a8601d435d86430226250425c8015003e240c1af4075929218ac45b888f0a22007c25c81790f76250202ec62b0d3a24cc67484eb0415015e45b8949004601242fd88cf192a075c44780570a321a343d485110fbe1f8400f89ed0dba22dc4478185009220dc178801506f601e46458e11128211ac4994057916e252401180490bf6233c64a888f079218ac068805708961a343d485110fc2007c36e87b103ee0494741863b01e601bc49985c9191212e46624057916e01242fd88cf0792015c16e8bdc80af0a9445b804901a217ec4678c95111e06141e481d70ce218ac41b82bb00ae1ea428887e1003e1b743d881f7024a3a0c31d80f300de24cc2e48bed1911015e0eb83c9054a20dc45b804901a2059c64a888f0a8e1434289868d00ba1dfc499830900ae007c2008c6d0a121ef202bc49b0eb5008e4a4862b116e008c10780628047252402b888f1c4a24cc03a818d020a008c66683bf097e27dc00f40759c4a24cc4a48671119e09bc6c48e771aca007c07983ff097e02743cc814080af252431588b700ae0524031c8f1119d015e48e831b039632c428887dd003e336476c89331612250202ac7bb003d0146259801e80870844024403b8a0e03ac654403591a22244270893480631504197402f8b7a16e4254402b870606fa014c09500750016014800500c625dc10d8326805300a4172802b00520b7c26c802d8f9e1daa015c00500c600b2014c02b05b200a2015c00500c600ac016c043064d00ae0028029017a018c01a875b04b60a3413e802b0dbe1964354846f0ac200e42ca82dd094238fc191854b0c4100ae01a875b04fa0a34014800500c60b6c01586810cd60d9c349402b8eb60a3413e82db0056195439283670cb500ae3ad825b051a09f416e802b0f220a64016857b1c721c6c3878f0d017a152c3a4402d8eb6096c146827d05ba00ac3c882990b1e00b405e854b005e00c41898e3f0eb60a3416d827d0ae21c0c3ad827d0dca155423e836309ce02f43d28226806302f42a583150d8204ac32280510646194c01840518c8a01d4018c4e701b20e8c188402f805a1bec2c4849f0c5a165471c83231cad00ae05e854b0e821b0c2d385d70d5e1af430e8595078e38fa014c005005e00a401581350cdd00ae372847f0d5d00a60178029000a018c018802b00c61b7c01c85950c320014028875b0dca096c146827d090a11bc2b084e30bf213cc31083231c7e02c2028c005026a157a018c02900c600c41938051006a00b43ad825b051a09f42ad83230d86175c2ca80551c5e31c47844051805e018c0188327000a00d411f861d0a961b9405d848509b900d63d08004806300bc3c88004805f00a43e78299055e13a2014c0290ed6154401a402980520012015c791064d00a63c885a6800b00ac00a82f500a200c4014802f000a012408e82d905b6162424f83670a6901460188029005e0014031805100921d6c121811d01aa0a3413c8589138a155a028c19d005700c401582d904961a242204031805e0014014802b089a04740248423027e1d0a014c02f00520014031802b134e0b7417182eb05ce06cc3ab8031025e01243ad80d504b6014415682bf0db2271471c859503a61c6c146870f0e9602440ec823707c60a5c18a8317099a0e14397405181aa197439289c503a60a341b38090806300ac1b9402f805e1494171802f0a4a018c380802b0cbe0014393825f00a21c6420f82eb0d3e00c471c4051800a00ac32f872704be0154017852500c61c042ca89a705d61a7c2da82550e361c3c11b80570eb60a3423d81d900a1015e09785ca80a30c8c18b870b10f60cec320402f800a00bc08d83a501e60582018c7210e8a0eba017c04900620124002802b0cbe018c19382f5002a09a4344847a805300ac035802b000a00a415e82d70092047416e877480530a64031802b005e163400289a700a204bc3ba865f05ae0a6416c82df0e4e051412f8e3f062a)) (q (ReplayFast.packedGroup 6 0xc1c28c852d0a520e3428b8821030a075c29f8549103e208c496849305e2238403c837b0266126433a8135004e38c449b84c3076603fc1cf85910c9e1ba43778c1710c61e1436e88f3016a102209ac3c903ae117424e84ff03fd04ce0e682d7067a3ea2092c93d1962072c3ee8623069a3c1c6528936820b24f4043820f020a39cc49d803b15ca09d44964115801204541c18821041a07c40858ad3007a1e7c0468383104205bc08a820d03e2042c7cc8345014e14ac47087c7010e19f416841159192044649e8cd11275042e1c1820d0222042c0f88ad3024a185205fc28b03d5015e0028135015e021c2a8854300ae0c040998115051e09ec1458495003a02fc05d818315e6002416688a90a9e0bcc79f86c08307060c29981b509fa19cc33a8677094a30040f482a307420bba0dac007010e1834534851d0531060e27c859314d209b4067416d8b460d54150416980ce04620a3c5b9072904c609b87c7003d04960b4818b037502a63e380a88207052c0da8333137502f60a282488127054c32684cf02490226059855280e3113c118403b800e22ac01d891f0d1e02240388915108e021a038c087123e01c405984af0b15022645585c111fe14fc0f980710112193433483511231022645581f30076000c04385c111fe247c3478071032e02245a0891902b22b9c049809f042624541c0823b06421792049c8ab03e600ec00180891682246403881590b8223fc0498071115607cc00180891682246428384c3123e1a3c0fe83ff0816051c6ae409380e2065c05e86890cfa005419080a31c2e1f1c1bd896881130f6429f81f3123e01c40c28cd11186022448c850702b230ac07f408980e2065c01d8041010e170447f891f0d1e2034269815302da2b9c0b5808902f205940e989151696245c252822b08aa0caa044c2f1042500ee01d8919123e021c112800704f2150409d8552807708940988093011200ec00381f90a6e247c3478087101a040c107810515de135448a84ff045607f448b85c90585040e03888ab02b2141c26181f3123e152446181010306067c37486eb0f0a0d341ae844703c22454064890e80770894098809303ea001c29b84cd03e601c41ec81031ada31142b3866705460dd40c2803b02b222aa081c00703f22bbc10788c3000e040c48f4131844a001c0fc84cd040224542a18aef041e04c414b8489091a01042d0820a852f001c29b84c3123e1a3c0438447089e245c3158293820208e2100c22508b6001c1ed81f9099a0804149820f079638dc5e8429387b607e459342018082081a0fcc087123e02dc10d8219122a21c448b41f5923e01c40fa88fe83e701bc0f9822483eb340c00341f380e201e400a806f0323001417841138d7e0a62027cddb02ea1f246f881f9009d026e02f80a680e3247c441809b0ce201c408985430166021c32188c31c6e07cc48b840b1b56301431280f30d5a2f7c0fa411380e224540898051010e0a5c48b411382260a4c4414071910601c40c8820d182a2bbc48c891507b62c9c1568206832301c4089c3cb1c6e18ba038c191122e021c44188ab101a026c2fd88c3031a08340388919000e14142e088f711fe1d5408982ff00290646441880d013612bc043891511560abc0c6820d1b3a045c0c882010a9a14bc1588015194e0a7448c8e9700a50ac6441880d02260022157c8831156026c1a388c2855b01040258b2c853b220c1748f54852f3e3c0034293841a10ea146c07d04ed09fe3e38503014e05e20cec40b033a12a213cc2190436245c5a589148137026c112c0050161010e02182748137026c112801504f209fc48a826f0432021c48b80fd123d0a06618800684ff086c13cc13b087509d610d8aee84df173c04342678b4a082a131c1370a0509561ff8ce50815038607081610b55094620581fc849304bc0fe42438b9207f211bc40b095108ce00f8e7b03f508c620584a48237046c68740a78236029a113c11b0f39028e08d80a28233046c08c4213823628920d9c11b042501260d98048833b0674024409381260122044c08900910896233804881c7038c024421b897a012210cc4b7009104d609a8048827704ec024413d827a0122084c109009104160828048841f083c024421785ea0122083c107009104c60988048825b04b4024405d80ba283a06dc2b101b505ee18a817a842319cc2bb4133850604ca053c417014d082e20b83fa840f105c1fb401f8886007a0fec43d003d07ee21f801e83f30fb400f41f7886a007a0ecc437003d074e1f2801e83a30fa400f41b38976007a0cec4b5003d024e049801e82f310bc00f41718856007a04cc099003d05961f5801e82c30f9c00f414987de007a0a2c5dd003d050e219801e8283178c00f413f8872007a044c089003d0236046801e812f025c00f4137881e007a097c40d003d04ae2848292824b07ac7d8823a81fb0b0c00340eb81ae2454443815904fd03a627b8eb481b309dc3a940d5925e2adc48c40cd8c9a081c00a40bd8bd2007a05bc01f097e012204dc09b009102ce25c801e816317bc02440ab9512297408e8a08813b0f7c30e40958e262d7a03bc07702ee35e2048c41f0005020e0fc81fb03fa0ef203ac28b0009018e27d8dc480bb017459e82630d122d2202ec26904be1a245b44057817a04540024031800a04f430b40238506) (ReplayFast.packedGroup 6 0xd602c8021038a009c44889431ab2054c003808701ae329c06640278042000402a8027013e00d44658059128500d60108055004e134c0a980d4804f008402a80d30a7a116c0008197036601cc0138449000e021c01a8cd50d1e1cc43b2407380a210ea02ac0210002065c0d9807300aa3b6c04380270002001c0638c7f11a1031e01085fb01ea26fa02ac00100a902be109855e80e70004010819703660f1402ac421118d014e2278cdd02b61224020820a8043089409d80208057102c11940218056086c010402b95de008601580b08003000401080b0809f083c2a98521020e129427f8ccc80430084015c5450225008610782748003008401585450d7e02bc000402b800e0084075893500e624bc347802b1c8600ea015c053004201cc075892f0a82013c0158887126a206404381d7079214641c680e705e214b4183801500aa05ac15d8079125a031c3d480c919261f82075c08700e6014c0698007156e00ec07584d30a321a5c34a83c901ce1cec7578341168205940d38145078103ae305853d12861464338868f0a5a366402a893680e700ac0108073110e05640c28053010e24d4003868f0f7e00ec28c852d00aa24b40da8d370f5101ce0438847000d0156028832c80a7021c029864d00aa008401580eb098601cc5688887126a061403d812b01fe100437480270c46045c658803b0a321a342968d6281d724bc445850901aa054c1658015034627a46e140d580f6061420e86ef0dba3842039c15302b20b2c4438ca700290156029864d010e008401585410e9e2d040ba854107f21ccc17880150426173c2bf4053804200ac04380530076015400380eb01a901562a080070d3a1a4402a82990d4630943ea86fd0cd21ce202ac69d039618040c2850900f61b3c0bf405385e200840158015042601f400181ad044d00860158053004201cc043800700aa0bc4077c00501a2057477340ed807a046a073c3c90739015601580530042193402a82f100e70054036c2130519015600280d100de084c628838105060b22010c021026602cc003802b010e0154039806d07b2058407381d7079214640b3873b0d2a0f0422f81450269039e07386f50df2188c1fe89bd03ca2242073c03b039602cc652889101ce174c65880270d621f8c3e5818280db021c0158007004204cc02a8073098602cc29f80ed00763af40e580ef194a078c3f587a300d903be2a180b30a7e1bd437f87d70d4218146608487004e111c2a3811e80e70014068806f01de1a3c039889081df001403780d101de3caa076c1d7016602f42a180e1058a056c10883c90219038607684870e6a1144201814101c104ce0e98b4080ab02cc00380871052250c073868f126e18ac3d48c5f0fba1f843f1834d0b8a1ec40c1803b03ae0f2428c839d0a5a01541c68d2d0265060e34785490a8602cc29f81cb1b4e3cec39480c90c0a3bc43c340218166001c01580870c9a00840c1803b0d2233bc3e5862301ce19a401387a91285060e05980070056021c0eb86670cc619dc34183c9026a059c30683b50531008632680b3000e00ac26686670cc61a1433b8683004201b40ac855d112e00ec09ac1d7079214640868529017a04bc09881d105e20376051801e80db02cc003853f0056021c44880e70d1e22243d4862b0fba317c2e28cef0d3600ec5f1860503ae14641ce88f500ab0c1c249405380562bbc2578027010e00ac2a18089000e014c26983571c62054c02a87eb112212741df8be30d623c1a02ac3d90a86022403d80dd0abe1be41098bd505e1014e043802b00a601ec02a85c90b9e00541c0806d0d1e18ac62f82f080db14fc4a1818502b21ee4676803b0c9a39b43e0405580f6142420084270ebe1b140368055128501b6284807b0eb1014e44588910ce21a3c1d48c3f1d2200ea015c20d00a62bbc0598087040614ac0368345002a173c015816f15a500ae10682030a5601b41d8818d1b3a009401587c70cfa08d2036c20d1db62bbc059818d003215cc20a85030cee0da2029c18d041a3674029856b0022087411085791c6a186c16b4053831a08346ce805300da002c04b864880db0ec40c68d9d093a00940b582e1011a04dc036410b811a0092029c20d031a36741c18ad31f3a042c371816f1f323334297822705d2014a092c38d0075041616e82d681cf045c03840cb8996149c29580e7004902d60c7826280b333440034055830a03fa013c889001224ec08888c9020a021c49e868f024a00ec0eb83c902ce009c1ba81b50c1a2b9c14c81530a720ed40f54027822223240828087060a044446481250076075c49e868f020a021c2a180270c1a2b9c14c815905e624da013c0550392071c28a8821024a00ec0c2893d0ce2044446483c903ae04142a48087103e208c1c68519073a145c294852d05f60c1c24982f10266238424c80790b5a19d409a80271c6224dc28383b301fe0e7c2c8864f0dd21cdc311878106de351c02c80ca80ab061449e86710d1e04444648105010e30f405a8d470fbe27b40da8183191631844968055126d02d608888c9020a24f43478087187a02d40c181b586f6048a0c1c08702222324082860b08b6049401d83c9127a1a3c61e838d0a2e0e741c7818503ae1bb449b84d3184a3abc74540b5927a021c3148627024a00ec08888c9079204143478c3d073a))) (q (q (ReplayFast.packedGroup 6 0x7c6b680f7003e35b411d8541066a0a5400a837b00e5007e2d4804d047601bc069820b01660cfc759801f0092058c33f86890262014c198821d036606540418371004a12c412240538076014c054800680df01bc05840a980e6015402c80ab0036102c28d406f803e01bc11d801503a6012401d807300fe0cdc02c406f8b52013400f823b02c601bc1ca85bb01520054058824700fa0902055c07300aa008400d805880df16a4026820b0cd2021c00f823b002a173c03782130afd01be2d4854301c6086c160848d08a2069a029c21b041e1e3a021c42509ca10a200fc5a9009a01bc00f85430b5201240b1821d03b20f140bc8643036e1ffc0d886750086111424c80528087087433b81ed0c8e12641dd84510a66123406f814e803f150c024823b01a2010c05a83c50166004c00f84fd1f460e445354043809a16a4037804d01aa010c0b1821d01662cb41c18fa3017a0f2c2b2818f083602ac061802481ab058c0b980d5067d034615b80d081ab06a46da867d05d903462d4804d00de02cc06840b58b5201340374053856e23d2024c54301aa0544024816303b6087402685a900a6009c037c6bb0415014e06a81510092058c0ed821d009a009414f82c1056e16a4037820b039a014c05a40d788be1f1a06ac049016208ec06a80150a3206cc2af807900e5035605880490476084c0ec813f056e0b0414f88ef075a021c174873c81a73a84759879a80df063c6298173069606f2024c23b009a16a40b1821d0a4614c41e080d303a604bc06a80e3009223d40b683c50086083c00a81d5028a140c00f8131030201bc0968f35180a009418383a7077e008402c805500e601fc2838e6506f63ce206ac0d50b5208741e080d3025e14c4291823b009a058c1e281d5028a04c4281801301b9035605980d38b52013410580d304763ea47598669002a035403e824101e10356071821b01a1034e11d85a9009a082c06986bb0425034e09e80e301a30b0447a40cf80be028a000c00101b5033600083488193000430840c7800219e205fc00106ed02f60008750815f00043a3408980021fca042c0011161020600088ae80ff000445940738002219a02cc001117101560008898808b1684067403783a607f201ac035010d00be043802f006b11a4003402f8002038c07280151152158c1278675005e05142de86830d121b0402281c30c1d00be33a80150ac6021c2b78229025e02f400f81d30cda1a2c1c381b715dd00860008084801300044548f5f00fd0006004802100020344002800700de021c306829901de314432683010eee054c05f4027812e042a009c4ff035e007a008ceab045a023400f4001804e004c008802100020454003808100b22344015cf8f010d009e009802700aa221a009c013006a00840008543011202cc0b081b3005605e40d881b7035e0774017803705820adc281848d00a7114422f402f8042000401a8543011206cc01581af036e06c4009813f05e200540e880b303d619dc13f897b131209ac4cf402b8042000401a8543011206cc1c182f1002600bc1be824d01be0aa400a8021000200d42a18089036607440b080b30022159401587f9000612c402e8137031e0b9412b801f0c063122017c021000200d42a180890366004c0e881610166014c2b2802f043a00dc160848d08a2114c012845f0169014e0108001006a150c0448383036500be17880150042000401a80870166004401788c90006017417182e511a203ec3158a62805f008400080350a8602240d982f1002a02cc008802b822a03e400180fb05c60172008c03500e2004c0298d6d006a102c02880730056007c0088047029202bc2528237005e115416f83bb1d4a0b5a057c2eb05ba128c04fc47305ad01ce6b68a2700e637d408240738816014425282370a42115c16f855312160b5a009c035004e01cc04f8051081607ec0fe8071110e206404b8013094a148429385530cfa1ffa009c0130996062c62440718816014403882eb1b55027e0398087006a008400080070102150c04481b3022a027c03980870042000401a80070102150c04481b3022a02cc05e853f00a61fe446588d109861a3c31580af05521ae4243844708a208e41e780e1020102be01a80b3017a150c000848b09120b140ad844708060a4a04fc021016603e405787070dba027c1cc85c900de0fc2057c9530041027e36e87b1024231e431e4081810e008400088c7125a07141cb893480e7000404080731192021c00080071f1e2342039c021006a01ca040c03500420164039c051081607ec0fe806f1c221b843db85c9010e18f4305800680b30084040811080ab00d40138021000206cc437808100e62222029c035004e0084000854100a6136c0d9886f182a0f143008051110e18fc4444053806a009c010800103a603dc0d9886f110e30541438051111100d61788021002a01f401a800100a605cc0d980ae80a7134c01ac123000e021c2e78021000200d44658505004e21bc46880530f561ed4311875d05fe3c9417e811507fe13bc1ed8d470a36231a029c00111a2021c01085cf00fa096c013886f0c7a18ec30287050c5604542578d491b22000c07280a6806b008401a808700b224d44a185430a0a015408884af1b220bc400a807d0006029c072805280ab00840c4840101f234c465b82ff0245) (ReplayFast.packedGroup 6 0x1f1c03380f10d7a09a4104801504fa175a014c00100510036000805f001a00a6341839b0ab5003603b800d0bce000402f82c50b2e0174577867d0d0606cc17b808300e206a401d802900b636d203bc00100be0034162859700ba19f434182f70a86190c0bd85e7007607a403b814505f600541098da2805312642dc802e801b0004245801f024a0b5a000c001001a00a400a80e500ba02cc043807d0aa202ac053855e8157005403e855f002a173c11a83e1189500ee201803a814b0e2411e409f87120ca204dc389018d025628c803a8117161401d4077830e00ea03ac389017901c6325803a80cb0e2423640498f4e00ea01fc405007500d61ee803a80670a9c01d4031875a00ea016c3ab00750096183803a803b0f2401d40018002003400e80870166056c02e82dd05ae0bc42ce8157002a01f42e7809b0c1100062a8800d003a056c00082d70096057c02e8543095e123c22380250b322d04003808500fe130c29b82db071a081401d810100aa1a440d04025801a00740ad808700020b5c16f80488003154400e800d0096056c14f845b0da216dc14c84d70066000200ec02900ba02cc01684af003a154400a807d004a051c04386a90ec20322012c087002a173c27a401d80ba021c00a80b30b9e00b42578543001a012c012863d0c0a057c2478d8b0a4e11442a8875304060072012c05d0a8602cc01680310f5e1c8c04380150b9e01f4006804b0aa2022c01a8375017e06fc1db85e7031e062c0b789c90d063ddc1b480251b160b041254035802a11bc13886891d6617ca018c7af0e46021c00a85cf00fa15440e0837501521a2434282730e562862016c02d001a0f44178800d058a00643028087095e02cc2a1805d002a173c31e87b50eba021417f8505014e1f2403f40198032035a016c05d0166150c006804b091e149c0168029006a1544018403585aa1a24341818f0356020c01f80a68063021c1688014805b02cc02e821300530034178401d823205a400c845e801b00c400e847f001a0f5200ec02d001b00d416c805d060211dc1b5800d00760a942578b4100ea17f4271836b0ab2088404182910ada00f421884f9008e01dc01485e6801b0dac2a7805d06020e24002846d0516003400e80830546079a02fc01f0f19017610b80b1000a04ec2f5405b8a3e149c24440478e9a020a021c441002900be1788015012a02c4023805f005e0b740218161078a007c02d82d7058a019409f8a35036206dc0d781dd08be0aac13f405b812a02c4178805f005e010c03883c5003e012c15480b900ba016c2e8820d0231026e02d80a68087021c07983d9002a23cc36d807d0b9e32dc0214095805e0b74023804b003e02541fc82070b42169460a82d70252285204ac02f05ba017c02382f10162012c00f8095002a026c716805b014637d416b8f13182a1504612820d0182046204dc015027e017204ac02f05ba011c058804b003e043c20584a31c6a027a034c5cf01290196025805f05e201a2017c05f008e0bc4058804b003e00bc07484a9082213fc27e82ed04fe38b400a402f803e012c178805f002a0174055806505e2012c04382a901621cf42cd813f13ca2dac10983950d7600ba032c2f10096005402f8065016a026c53b825f04ba09840018a7d014a2a2a05aca4304be097413080031496297c052c0a513ca2dac343879a81370194178804b00be011c058811d000610ec1068213014604fc04d801480cb0bc4025801500be011c058801f14e628fc08e80030876083410980a3027e0192055c0b1009602140108a8d00a9026e0558713133e026a055c26b04c225fc5b4809b8cfe1f1a032cb5f12f62cf413287c70cfe2d2202fc047010e0bc4058804b00be0aa4032809b027e1cf2032c04b00be0bc41548003010e007c00a873d0b4e1a24134855a80bf011c17880b10096017c04d806480bf0b8c025821f008e0bc4058806500be05e406580cf00be09642e187ff08750196171831d0161011e02580b100ca011c02082e3063901a600f805d0029019600f804b05e20054020805d80ba000a029c6830105012e091805303ee076400f804b05ca1102025c053010e154405a81f703b2007c0e7855107c21544170801f016a0b6416b804700ca096c025805303ee05c40ec80b713aa3a4c1c386850cfe140c03480ab1b7e07ba05bc55105c2007c05a82d905ae011c0328053009607dc0b881d91c6e0e9c05585030cfe157c10a8269034902d6178801500a602dc0fb81d9003e0aa422082e3027102b604080851f1e0162055c0690299012611a80490531012e1788053016607dc0ec801f0aa2012c0568015032606fc0e08d5f1eea158c05540ad8d0a154402981d9016a06e4059804b016e014400f80a907061cfc2a6830b0f160e3434a85751d4a02b416b40b580a607642a8804b02e2022c0cc404b8996131474083b7009605f418a80a8815b011c71a80bb08b102ae02581a918ba36e405681770bcd01de18a80770d8102a61c185e681071b040f585e680a7014c043406f8cd2099a029c0b1003e014c17880150b9e01f403780830c12166c1ca85bf0f2d020e00a85cf13ca08d2037c27713ca0ae2029c01f08ee11e416b82f1002a01f416e80d90aa201040538213031e00542e7823507c2166c16a404d80b202045a58084809318d4337401f8512)) (q (ReplayFast.packedGroup 6 0x403980af000e00165538038800700e400340018026000c0108085000213f41ff8ce90ede171400980070012011400f853b0d1e32e434d40018026000c0428449004200042a88007008a007c29d868f009a172401d807f0eca00cc23183d903f9000e0008551000a02240008197001606cc08b8ddd0952129c11b801d0826115c03d809b0006084c076811b0702003c052400b800a0004107810900aa12a41b2819c800b004c31280010016001c004801f0a761a3c002820f0212015400d800d0a120a043ee87e10ece17143d8869b003219342e4868b09fa12941a7844708310036009868f0a76007c2058231088e14b429780110d560efc018800d0249004600987dd0fc21d9c3d8846300320f6412140058026001c29d801f0002065c0d98117000a08c4223852d006e02543388cb1006a1f742e487671d820942002c013032e001c347801f0a1201ec0018213030a19c435380430fbe1f8432689ed0f6234ac0cf802d000a179a005c5510003004c00080cd000e35c402d87dc8003004c044819700020044005811700ea19c4003801f0a76342c004804701361f743ef87670bb6171465b86f10c9a005c284807b0046012c5a0807f1b620f6c049803f0029008e08b8ccd00060c84115401780a2154c290823080230214003802b0025002e10c804e8003022c00080068013002402980068013010416080090c0a001c00980110f5a171401c8058801300242f3800b0c4a1a240208381005e00541378007000201441284009800e002432b8685002e002c31280248017002c02085a1004600ba012c041005d002e34480090c0a001c342805d002600943da875d0052002c2f380a9004e0e045a08073002a01fc283807904de000412a81fc80171a140038605001200a432b807f0016137a014c0290bce195c00b4029804e0e0400a826f00a20002013c0590ce200d200bcb4100fd002e3448009064e169c081831f0c610026004801500820bc2004c0130d121a1400480410c0e1c2416082610bbd002612d80270052001c00482530a7601043028375000201cc02c868f0d361f443e987230f6200f4028840b00ad00261c182590016005c756830f001219fc7ba405380a6004a02ec0410161016e2e2803880af007c01280110c4a172401781fc8003021c00080ac80a7066c043404d8002013404340478002044a022c0fd010d010e000857c8083000435f403f85fa021a01ec155010d00ee398808680732b1c043403799c2021a01ac6b7010d00ce2f88086805b3a0c043402980021a62013c0011d490096683808680470004710401f8c16021a00cc637010d004e0008080802318f4043400d8002021c35f8468800b054c165400180020014012805f005200640008aef004e007c050800d00260094011805b002100a600c801f004e028400a800115de06dc006877a804700640008aef004e06c40db81dd0106007c0468097014200340098025000a017401180cb0cee09fa013c01f000a003400083f1005e0bc41728042803f0004577800500ba007c1468122803f007c000801915de06c40db8083013a179c013804100dd009e00f801900022bbc0db81b1010602742f381df0c8a07740d78025000a122c02d849905e208bc0138014803f0004012800500bd006600f8018804f021c006800100d1007e0028027003e00bc178801505ca0034220802700022bbc00282f1002a083401481d1003e009401782df05ae0b140ad82eb05d2018c019805c804f00140008aef041a0bc400a8027005301b402e4027800200942a18489089e14bc02d80271b5e000401086ae804b001415480870052001415b802500020b94178801515de003401681b70ef500b60068440804b001400080870552003439e801905d2009200cc00100320172012c005004a0adc006806305e20b9400a8441000a0adc072800d00020174051821300c204c401b867f0cee011a014c001001a1cf2012c2e3000a0adc006800105e200540938e2c80470bac0174005800a015c012400580520ee4011805d06020014047809905060a2c000842305a60b6c1b585a1184e00e401a803f005a052c0414039800200a402e8301000a0a0c16985a1184e108c1b58023013202841458065018a0a6c02340298002017418080050506021c00682cc804701741808023001a00042328001007200a4211403980ba0c04000803b012209ec14580870b9a096c00682dd05be169c2eb86bd0e7a1abc2ad80391c7e0dac1cd403b80760b7c043800d00021b0c39e85fd008900ee00084230ed6120c3614027801a00040fe400d8d120032012c001087500660d9843a801b0004006800303220054000855b004a09a42d3400d851e000402e8025001a084c341808303622bba006c05d06020094000813f02860064006805b0916165c162868305ee020c22f8b7c801b04fc00c805d0602009400680df0d060bdc013809f0686179a00cc05d0602009400c80e50d06271c023401980ba0c04012800100b6122c2cb82c50032028c01e8052806700640514025800201744bb82850602017a006c00d004a000402e8301050a00cc271806b0053015c21d402580ba0c0414280010846015c577400d801a0adc01485e7004a1a0c0f44025801a088c15b80290bce009425882a90532000411f85a70ab6093427486830cfa) (ReplayFast.packedGroup 1 0x59000236a400180128003001c00980090002012400280548003000403940098026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27953 : (runProg 6 (evenMask 217) (s27953,get4 s27953 0) p27953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h40 h64 h78 h87 h88 h91 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have good : Claims4 f s27953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4330 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u111 111),(R Z6851 u30 30),(R Z772 u111 111),(R Z772 u111 111)⟩,(R u43 Z1789 43),(R u113 Z2719 113)⟩,⟨⟨Z162,(R Z4989 u126 126),Z162,Z162⟩,⟨(R u88 Z1026 88),(R Z7138 u30 30),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1986,(R u124 Z3087 124)⟩,⟨⟨Z331,(R (R Z5608 u32 32) u96 96),Z331,Z331⟩,⟨(R u27 Z1267 27),(R (R Z7347 u16 16) u40 40),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u107 Z2240 107),Z3460⟩,⟨⟨Z512,(R Z6426 u40 40),Z512,Z512⟩,⟨(R u124 Z1454 124),(R Z7588 u30 30),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2522,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4562 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6908 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1858 u40 40),(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z187,(R Z5082 u78 78),Z187,Z187⟩,⟨(R u87 Z1071 87),(R Z7185 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2035,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z5753 u32 32) u96 96),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1317,(R (R Z7368 u16 16) u30 30),Z1317,Z1317⟩,(R u109 Z2315 109),Z3506⟩,⟨⟨(R Z588 u16 16),(R Z6658 u40 40),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1505,(R Z7737 u30 30),Z1505,Z1505⟩,(R u113 Z2554 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4741 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z6950 u30 30),Z926,Z926⟩,(R Z1887 u108 108),(R u49 Z2902 49)⟩,⟨⟨(R u65 Z231 65),(R (R Z5237 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R Z7296 u16 16),Z1128,Z1128⟩,(R Z2098 u120 120),Z3327⟩,⟨⟨Z401,(R (R (R Z5777 u32 32) u96 96) u126 126),Z401,Z401⟩,⟨Z1343,Z7408,Z1343,Z1343⟩,(R u112 (R u109 Z2356 109) 112),Z3591⟩,⟨⟨(R Z617 u108 108),(R Z6769 u16 16),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1584 27),(R (R Z7782 u30 30) u40 40),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2613 113),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4867 u32 32) u96 96) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R Z7023 u40 40),Z993,Z993⟩,Z1962,(R u124 Z2975 124)⟩,⟨⟨Z286,(R (R Z5375 u32 32) u96 96),Z286,Z286⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z7315 u16 16),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,Z2206,Z3399⟩,⟨⟨Z481,(R Z6078 u40 40),Z481,Z481⟩,⟨Z1359,Z7480,Z1359,Z1359⟩,(R u49 Z2505 49),Z3665⟩,⟨⟨(R Z693 u16 16),(R Z6797 u30 30),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1755,Z2664,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4432 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z776 u111 111),(R Z6857 u40 40),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1807,Z2745⟩,⟨⟨Z174,(R (R Z5014 u32 32) u96 96),Z174,Z174⟩,⟨Z1031,(R Z7146 u40 40),Z1031,Z1031⟩,Z1991,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u87 Z336 87),(R (R (R Z5613 u32 32) u96 96) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1287,(R (R Z7353 u16 16) u30 30),Z1287,Z1287⟩,(R u43 Z2251 43),Z3465⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6546 u40 40),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1466,(R Z7600 u30 30),Z1466,Z1466⟩,(R u49 Z2526 49),Z3724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4566 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R Z6919 u16 16),Z895,Z895⟩,(R Z1863 u40 40),Z2792⟩,⟨⟨Z191,(R (R (R Z5117 u32 32) u78 78) u96 96),Z191,Z191⟩,⟨Z1093,(R Z7239 u30 30),Z1093,Z1093⟩,(R Z2047 u111 111),(R Z3234 u64 64)⟩,⟨⟨Z381,(R (R (R Z5759 u32 32) u96 96) u126 126),Z381,Z381⟩,⟨Z1327,(R Z7378 u16 16),Z1327,Z1327⟩,(R u109 Z2323 109),Z3521⟩,⟨⟨Z592,(R Z6725 u40 40),Z592,Z592⟩,⟨Z1514,(R Z7748 u40 40),Z1514,Z1514⟩,(R u113 Z2558 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4774 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,(R Z6992 u30 30),Z930,Z930⟩,(R u45 Z1892 45),(R u113 Z2937 113)⟩,⟨⟨Z247,(R (R Z5270 u32 32) u96 96),Z247,Z247⟩,⟨(R u88 Z1135 88),(R Z7300 u16 16),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u109 (R u107 Z2140 107) 109),Z3352⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5788 u32 32) u96 96) u126 126) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1347,(R Z7447 u40 40),Z1347,Z1347⟩,(R u45 (R u43 Z2394 43) 45),Z3632⟩,⟨⟨(R u45 Z627 45),(R Z6774 u16 16),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u87 Z1612 87),(R Z7787 u30 30),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2628,Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4913 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1003,(R Z7054 u16 16),Z1003,Z1003⟩,(R Z1967 u40 40),(R u124 Z2988 124)⟩,⟨⟨(R Z295 u78 78),(R (R (R Z5381 u32 32) u96 96) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z7322 u16 16),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u43 Z2214 43),Z3432⟩,⟨⟨Z488,Z6194,Z488,Z488⟩,⟨(R u27 Z1367 27),(R Z7525 u40 40),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u113 Z2509 113),Z3675⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6803,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1770,(R u124 Z2674 124),(R (R Z4012 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4516 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z821 112),(R Z6870 u40 40),(R u112 Z821 112),(R u112 Z821 112)⟩,(R u107 Z1827 107),Z2754⟩,⟨⟨Z178,(R (R (R Z5020 u32 32) u96 96) u127 127),Z178,Z178⟩,⟨Z1039,(R Z7174 u16 16),Z1039,Z1039⟩,Z1995,(R u45 Z3115 45)⟩,⟨⟨(R u87 Z343 87),Z5619,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1305,(R Z7357 u16 16),Z1305,Z1305⟩,(R u45 Z2306 45),Z3491⟩,⟨⟨(R u107 Z551 107),(R (R Z6578 u30 30) u40 40),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1492,(R Z7688 u30 30),Z1492,Z1492⟩,(R u49 Z2530 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,(R Z6925 u16 16),Z904,Z904⟩,Z1870,(R u87 Z2832 87)⟩,⟨⟨(R u1 Z200 1),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,(R (R Z7259 u30 30) u40 40),Z1105,Z1105⟩,Z2079,Z3317⟩,⟨⟨Z390,(R (R (R Z5764 u32 32) u96 96) u120 120),Z390,Z390⟩,⟨Z1335,(R (R Z7384 u16 16) u40 40),Z1335,Z1335⟩,(R u109 Z2327 109),Z3553⟩,⟨⟨Z602,(R Z6742 u40 40),Z602,Z602⟩,⟨Z1550,(R Z7769 u30 30),Z1550,Z1550⟩,(R u49 Z2579 49),Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4828 u32 32) u96 96),Z88,Z88⟩,⟨Z934,(R Z7002 u30 30),Z934,Z934⟩,(R u109 Z1924 109),Z2953⟩,⟨⟨Z261,(R (R (R Z5276 u32 32) u96 96) u127 127),Z261,Z261⟩,⟨Z1139,(R Z7304 u16 16),Z1139,Z1139⟩,Z2176,Z3375⟩,⟨⟨Z455,(R Z5965 u16 16),Z455,Z455⟩,⟨Z1351,(R Z7454 u30 30),Z1351,Z1351⟩,(R u128 (R u112 Z2481 112) 128),Z3641⟩,⟨⟨(R u45 Z638 45),Z6783,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7797 u40 40),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2649 u60 60),Z3876⟩⟩,⟨⟨⟨Z146,Z4939,Z146,Z146⟩,⟨(R Z1014 u24 24),(R Z7073 u30 30),(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1973,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z299 u78 78),(R (R Z5464 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z7326 u16 16) u40 40),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u43 Z2223 43),Z3437⟩,⟨⟨Z500,(R Z6234 u16 16),Z500,Z500⟩,⟨(R u27 Z1385 27),(R (R Z7533 u30 30) u40 40),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u113 Z2513 113),Z3683⟩,⟨⟨(R Z747 u16 16),(R Z6833 u40 40),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1774,(R u49 Z2687 49),(R (R (R Z4149 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4558 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6876,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1840,Z2779⟩,⟨⟨Z183,(R (R (R Z5063 u32 32) u78 78) u96 96),Z183,Z183⟩,⟨(R Z1065 u23 23),(R (R Z7179 u16 16) u30 30),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R Z2018 u40 40),(R (R Z3153 u126 126) u127 127)⟩,⟨⟨Z348,(R (R Z5711 u32 32) u96 96),Z348,Z348⟩,⟨Z1310,(R (R (R Z7364 u16 16) u30 30) u40 40),Z1310,Z1310⟩,(R u45 Z2310 45),Z3498⟩,⟨⟨Z568,(R Z6590 u30 30),Z568,Z568⟩,⟨Z1497,(R Z7703 u30 30),Z1497,Z1497⟩,(R u113 Z2550 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4584 u32 32) u96 96) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z6930 u16 16),Z908,Z908⟩,Z1879,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5156 u32 32) u78 78) u96 96) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1123 88),(R Z7279 u40 40),(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u112 Z2086 112),Z3322⟩,⟨⟨(R u88 Z395 88),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1339,Z7401,Z1339,Z1339⟩,(R u45 Z2336 45),Z3574⟩,⟨⟨(R Z613 u108 108),(R Z6764 u16 16),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z7776 u30 30) u40 40),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u113 Z2602 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4861 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u91 91),(R Z7006 u30 30),(R Z986 u91 91),(R Z986 u91 91)⟩,Z1939,(R Z2968 u60 60)⟩,⟨⟨Z270,Z5346,Z270,Z270⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z7310 u16 16),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R Z2202 u108 108),Z3393⟩,⟨⟨Z472,Z5998,Z472,Z472⟩,⟨Z1355,(R Z7458 u30 30),Z1355,Z1355⟩,(R u49 Z2492 49),Z3654⟩,⟨⟨(R u109 Z663 109),(R Z6787 u40 40),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1731,(R Z2653 u60 60),Z3880⟩⟩,⟨⟨⟨Z158,(R (R Z4981 u32 32) u96 96),Z158,Z158⟩,⟨(R u88 Z1020 88),(R Z7098 u30 30),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1982,(R u124 Z3080 124)⟩,⟨⟨Z309,(R (R (R Z5469 u32 32) u96 96) u120 120),Z309,Z309⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R Z7330 u16 16),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,(R u107 Z2233 107),Z3454⟩,⟨⟨(R Z507 u78 78),(R Z6314 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1416 27),(R Z7537 u30 30),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u113 Z2517 113),Z3710⟩,⟨⟨Z751,Z6844,Z751,Z751⟩,Z1780,(R u113 Z2712 113),(R (R Z4214 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4332 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z773 u111 111),(R Z6852 u30 30),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u43 Z1793 43),Z2731⟩,⟨⟨Z164,(R (R Z5002 u32 32) u96 96),Z164,Z164⟩,⟨(R u88 Z1027 88),(R (R Z7139 u30 30) u40 40),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1988,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z333,(R (R Z5609 u32 32) u96 96),Z333,Z333⟩,⟨Z1273,(R Z7348 u16 16),Z1273,Z1273⟩,(R (R (R u107 Z2241 107) u108 108) u111 111),Z3462⟩,⟨⟨(R u43 Z519 43),(R Z6498 u30 30),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u124 Z1455 124),(R Z7597 u30 30),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2523 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4563 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6911 u40 40),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1859 u40 40),(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z188,(R (R Z5086 u78 78) u126 126),Z188,Z188⟩,⟨Z1077,(R Z7186 u16 16),Z1077,Z1077⟩,(R Z2043 u111 111),(R Z3183 u30 30)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z5754 u32 32) u96 96),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1321,(R Z7370 u16 16),Z1321,Z1321⟩,(R u109 Z2316 109),Z3510⟩,⟨⟨Z589,(R Z6715 u16 16),Z589,Z589⟩,⟨Z1509,(R Z7738 u30 30),Z1509,Z1509⟩,(R u113 Z2555 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z6953 u40 40),Z927,Z927⟩,(R Z1888 u108 108),(R u113 Z2924 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z5258 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1132 88),(R Z7297 u16 16),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u45 (R u43 Z2103 43) 45),Z3328⟩,⟨⟨Z406,(R (R (R Z5778 u32 32) u96 96) u127 127),Z406,Z406⟩,⟨Z1344,(R Z7414 u30 30),Z1344,Z1344⟩,(R u112 (R u109 Z2357 109) 112),Z3596⟩,⟨⟨Z618,(R (R Z6770 u16 16) u30 30),Z618,Z618⟩,⟨(R u27 Z1585 27),(R (R Z7783 u30 30) u40 40),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2616 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4870,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,(R Z7024 u40 40),Z997,Z997⟩,(R Z1964 u40 40),(R u124 Z2976 124)⟩,⟨⟨Z289,(R (R Z5376 u32 32) u96 96),Z289,Z289⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z7316 u16 16),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u43 Z2210 43),Z3412⟩,⟨⟨Z483,(R Z6133 u30 30),Z483,Z483⟩,⟨(R u27 Z1361 27),(R Z7492 u30 30),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u113 Z2506 113),Z3668⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z6800 u40 40),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1756,(R u124 Z2668 124),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4513 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z6858,Z808,Z808⟩,(R u107 Z1815 107),Z2748⟩,⟨⟨Z175,(R (R Z5015 u32 32) u96 96),Z175,Z175⟩,⟨(R u88 Z1032 88),(R Z7158 u40 40),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1992,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u87 Z340 87),(R (R (R Z5615 u32 32) u96 96) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1301 u91 91),(R Z7354 u16 16),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u45 Z2299 45),Z3467⟩,⟨⟨(R u107 Z542 107),(R Z6570 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R Z7601 u30 30),Z1477,Z1477⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4567 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z896,(R Z6921 u16 16),Z896,Z896⟩,Z1864,Z2795⟩,⟨⟨Z192,(R (R (R Z5138 u32 32) u78 78) u96 96),Z192,Z192⟩,⟨Z1095,(R Z7248 u30 30),Z1095,Z1095⟩,(R Z2048 u111 111),(R Z3235 u64 64)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5760 u32 32) u96 96) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1330 u30 30),(R Z7379 u16 16),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 Z2324 109),Z3524⟩,⟨⟨Z593,Z6727,Z593,Z593⟩,⟨Z1515,(R Z7754 u40 40),Z1515,Z1515⟩,Z2574,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z931,(R Z6995 u40 40),Z931,Z931⟩,(R u45 Z1904 45),Z2942⟩,⟨⟨Z249,(R (R Z5271 u32 32) u96 96),Z249,Z249⟩,⟨(R u88 Z1136 88),(R (R Z7301 u16 16) u40 40),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u109 (R u107 Z2141 107) 109),Z3357⟩,⟨⟨(R u65 Z440 65),(R (R Z5862 u126 126) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z7448,Z1348,Z1348⟩,(R u45 (R u43 Z2395 43) 45),Z3633⟩,⟨⟨(R u45 Z628 45),(R Z6775 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),(R Z7788 u30 30),(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,Z2634,Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4914 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,(R Z7055 u16 16),Z1004,Z1004⟩,Z1968,Z2992⟩,⟨⟨Z296,Z5384,Z296,Z296⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z7323 u16 16) u30 30),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u43 Z2216 43),Z3433⟩,⟨⟨Z489,(R Z6198 u30 30),Z489,Z489⟩,⟨(R u27 Z1371 27),Z7526,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u113 Z2510 113),Z3677⟩,⟨⟨Z724,(R Z6809 u30 30),Z724,Z724⟩,Z1771,(R Z2677 u120 120),(R (R Z4082 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4554 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z6871 u40 40),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,(R u107 Z1828 107),Z2757⟩,⟨⟨Z180,Z5023,Z180,Z180⟩,⟨Z1042,(R Z7175 u16 16),Z1042,Z1042⟩,Z2012,(R u45 Z3121 45)⟩,⟨⟨Z344,(R (R Z5708 u32 32) u96 96),Z344,Z344⟩,⟨(R Z1306 u91 91),(R Z7358 u16 16),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u45 Z2307 45),Z3493⟩,⟨⟨(R u107 Z556 107),(R Z6582 u30 30),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1493,(R Z7698 u30 30),Z1493,Z1493⟩,(R u49 Z2531 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4575 u32 32) u96 96) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z905,(R (R Z6926 u16 16) u40 40),Z905,Z905⟩,Z1873,(R (R Z2834 u120 120) u127 127)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z7260 u30 30),Z1114,Z1114⟩,(R u112 Z2080 112),Z3318⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5766 u32 32) u96 96) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1336,(R Z7388 u16 16),Z1336,Z1336⟩,(R (R u109 Z2328 109) u111 111),Z3557⟩,⟨⟨Z603,(R Z6748 u16 16),Z603,Z603⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z7770 u30 30) u40 40),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u49 Z2587 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4849 u32 32) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z7003 u30 30) u40 40),Z936,Z936⟩,(R u109 Z1925 109),Z2963⟩,⟨⟨Z262,(R (R Z5317 u32 32) u96 96),Z262,Z262⟩,⟨Z1140,(R Z7305 u16 16),Z1140,Z1140⟩,Z2177,Z3378⟩,⟨⟨Z459,(R Z5967 u16 16),Z459,Z459⟩,⟨Z1352,(R (R Z7455 u30 30) u40 40),Z1352,Z1352⟩,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3644⟩,⟨⟨(R u109 Z657 109),(R Z6784 u30 30),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7803 u40 40),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2650 u60 60),Z3877⟩⟩,⟨⟨⟨Z149,(R (R Z4942 u32 32) u96 96),Z149,Z149⟩,⟨(R Z1015 u24 24),(R Z7076 u40 40),(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1975,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z300,(R (R Z5465 u32 32) u96 96),Z300,Z300⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z7327 u16 16),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u43 Z2224 43),Z3439⟩,⟨⟨Z501,(R Z6242 u16 16),Z501,Z501⟩,⟨(R u27 Z1386 27),(R Z7534 u30 30),(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u113 Z2514 113),Z3684⟩,⟨⟨(R Z748 u16 16),(R Z6839 u30 30),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1775,(R u49 Z2688 49),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4559 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6885 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1841,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z184,(R (R (R Z5078 u32 32) u78 78) u96 96),Z184,Z184⟩,⟨Z1067,(R Z7181 u16 16),Z1067,Z1067⟩,(R Z2020 u40 40),(R Z3179 u64 64)⟩,⟨⟨Z353,(R (R (R Z5713 u32 32) u96 96) u120 120),Z353,Z353⟩,⟨Z1311,(R (R Z7365 u16 16) u30 30),Z1311,Z1311⟩,(R u45 Z2311 45),Z3500⟩,⟨⟨Z579,(R Z6594 u30 30),Z579,Z579⟩,⟨Z1498,(R Z7734 u30 30),Z1498,Z1498⟩,(R u113 Z2551 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4586 u32 32) u96 96) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z6937 u30 30),Z920,Z920⟩,Z1882,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z5159 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1124 88),(R Z7280 u40 40),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2088,Z3324⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5772 u32 32) u96 96) u126 126),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1340,(R Z7402 u30 30),Z1340,Z1340⟩,(R u45 Z2337 45),Z3575⟩,⟨⟨(R Z614 u108 108),(R Z6765 u16 16),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z7777 u30 30),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2603 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4862 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z7007 u30 30),Z989,Z989⟩,Z1943,(R Z2970 u60 60)⟩,⟨⟨Z272,(R (R Z5363 u32 32) u96 96),Z272,Z272⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z7311 u16 16) u30 30),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R Z2203 u108 108),Z3394⟩,⟨⟨Z474,(R Z6006 u40 40),Z474,Z474⟩,⟨Z1356,(R Z7459 u30 30),Z1356,Z1356⟩,(R u49 Z2493 49),Z3656⟩,⟨⟨(R u109 Z664 109),Z6788,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1742,(R Z2654 u60 60),Z3881⟩⟩,⟨⟨⟨Z159,Z4982,Z159,Z159⟩,⟨(R u88 Z1021 88),(R Z7128 u30 30),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1983,(R u124 Z3082 124)⟩,⟨⟨(R Z321 u23 23),(R (R (R Z5471 u32 32) u96 96) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,(R Z7343 u16 16),Z1254,Z1254⟩,(R u107 Z2234 107),Z3455⟩,⟨⟨(R Z508 u78 78),(R Z6326 u40 40),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1421 27),(R Z7552 u40 40),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u113 Z2518 113),Z3712⟩,⟨⟨Z752,(R Z6848 u30 30),Z752,Z752⟩,Z1781,(R u113 Z2713 113),(R (R Z4216 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4429 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z774 u111 111),(R Z6853 u30 30),(R Z774 u111 111),(R Z774 u111 111)⟩,(R u43 Z1801 43),Z2734⟩,⟨⟨Z165,(R (R Z5012 u32 32) u96 96),Z165,Z165⟩,⟨(R u88 Z1028 88),(R Z7140 u30 30),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1989,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u87 Z334 87),(R (R Z5610 u32 32) u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1279,(R Z7349 u16 16),Z1279,Z1279⟩,(R u43 Z2244 43),Z3463⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z6534 u30 30),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u124 Z1459 124),(R Z7598 u30 30),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2524 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4564 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R Z6917 u16 16),Z883,Z883⟩,(R Z1860 u40 40),Z2787⟩,⟨⟨Z189,(R (R Z5087 u78 78) u127 127),Z189,Z189⟩,⟨(R u87 Z1082 87),(R Z7193 u30 30),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R Z2044 u111 111),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z5755 u32 32) u96 96),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1322,(R Z7375 u16 16),Z1322,Z1322⟩,(R u109 Z2317 109),Z3517⟩,⟨⟨(R Z590 u16 16),(R Z6722 u30 30),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1510,(R Z7739 u30 30),Z1510,Z1510⟩,(R u113 Z2556 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R Z6962 u30 30),Z928,Z928⟩,(R Z1889 u108 108),(R u113 Z2928 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z5268 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1133 88),(R (R Z7298 u16 16) u30 30),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 (R u107 Z2129 107) 109),Z3339⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5784 u32 32) u96 96) u120 120) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1345,(R Z7435 u30 30),Z1345,Z1345⟩,(R u109 Z2360 109),Z3613⟩,⟨⟨(R u45 Z622 45),(R Z6772 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,(R (R Z7784 u30 30) u40 40),Z1588,Z1588⟩,(R u113 Z2617 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4888 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,(R Z7044 u30 30),Z998,Z998⟩,(R Z1965 u40 40),(R u124 Z2986 124)⟩,⟨⟨Z292,(R (R (R Z5378 u32 32) u96 96) u120 120),Z292,Z292⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z7318 u16 16),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u43 Z2212 43),Z3417⟩,⟨⟨Z484,(R Z6134 u30 30),Z484,Z484⟩,⟨(R u27 Z1362 27),(R Z7513 u30 30),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u113 Z2507 113),Z3671⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6801,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1768,(R u124 Z2669 124),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4514 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z810 112),(R Z6863 u40 40),(R u112 Z810 112),(R u112 Z810 112)⟩,(R u107 Z1818 107),Z2749⟩,⟨⟨Z176,(R (R (R Z5017 u32 32) u96 96) u120 120),Z176,Z176⟩,⟨(R u88 Z1033 88),(R Z7160 u40 40),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1993,Z3105⟩,⟨⟨Z341,(R (R (R Z5616 u32 32) u96 96) u127 127),Z341,Z341⟩,⟨(R Z1302 u91 91),(R Z7355 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u45 Z2300 45),Z3488⟩,⟨⟨(R u107 Z545 107),(R Z6574 u30 30),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1489 u30 30),(R Z7602 u30 30),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4568 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z898,(R Z6922 u16 16),Z898,Z898⟩,Z1866,Z2801⟩,⟨⟨Z193,(R (R (R Z5148 u32 32) u78 78) u96 96),Z193,Z193⟩,⟨Z1101,Z7253,Z1101,Z1101⟩,Z2076,(R Z3236 u64 64)⟩,⟨⟨Z384,(R (R Z5761 u32 32) u96 96),Z384,Z384⟩,⟨(R Z1333 u30 30),(R Z7381 u16 16),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u109 Z2325 109),Z3528⟩,⟨⟨Z594,(R Z6732 u16 16),Z594,Z594⟩,⟨Z1516,(R Z7755 u40 40),Z1516,Z1516⟩,Z2575,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z6997,Z932,Z932⟩,Z1913,Z2946⟩,⟨⟨Z250,(R (R (R Z5273 u32 32) u96 96) u120 120),Z250,Z250⟩,⟨(R u88 Z1137 88),(R Z7302 u16 16),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2155,Z3359⟩,⟨⟨(R u65 Z446 65),Z5954,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z7449,Z1349,Z1349⟩,(R u128 (R u112 Z2475 112) 128),Z3637⟩,⟨⟨(R u45 Z634 45),(R Z6777 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7789 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2640,Z3874⟩⟩,⟨⟨⟨Z139,(R (R Z4920 u78 78) u127 127),Z139,Z139⟩,⟨Z1005,(R (R Z7059 u16 16) u30 30),Z1005,Z1005⟩,(R Z1969 u40 40),(R Z2997 u126 126)⟩,⟨⟨(R Z297 u78 78),(R (R Z5433 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1194 87),(R Z7324 u16 16),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2217 43),Z3434⟩,⟨⟨Z495,Z6206,Z495,Z495⟩,⟨(R u27 Z1383 27),(R Z7531 u30 30),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u113 Z2511 113),Z3680⟩,⟨⟨Z738,(R Z6812 u40 40),Z738,Z738⟩,Z1772,Z2681,(R (R Z4083 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4556 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6872 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1833,Z2759⟩,⟨⟨Z181,(R Z5043 u120 120),Z181,Z181⟩,⟨(R Z1063 u23 23),(R Z7177 u16 16),(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2015,(R u109 Z3150 109)⟩,⟨⟨(R u87 Z345 87),(R (R Z5709 u32 32) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1307,(R Z7360 u16 16),Z1307,Z1307⟩,(R u45 Z2308 45),Z3495⟩,⟨⟨(R Z559 u91 91),(R Z6585 u30 30),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1495,(R (R Z7699 u30 30) u40 40),Z1495,Z1495⟩,(R u49 Z2532 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z906,(R Z6927 u16 16),Z906,Z906⟩,Z1875,Z2841⟩,⟨⟨(R u1 Z207 1),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z7261 u30 30),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,Z2082,Z3319⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5767 u32 32) u96 96) u127 127),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1337,(R Z7390 u16 16),Z1337,Z1337⟩,(R u45 Z2334 45),Z3566⟩,⟨⟨Z605,(R Z6755 u30 30),Z605,Z605⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z7771 u30 30),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,(R u49 Z2588 49),Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4859 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z959 u23 23),(R Z7004 u30 30),(R Z959 u23 23),(R Z959 u23 23)⟩,(R u109 Z1930 109),Z2964⟩,⟨⟨Z263,(R (R Z5342 u32 32) u96 96),Z263,Z263⟩,⟨Z1141,(R Z7307 u16 16),Z1141,Z1141⟩,Z2178,Z3388⟩,⟨⟨Z463,Z5990,Z463,Z463⟩,⟨Z1353,(R Z7456 u30 30),Z1353,Z1353⟩,(R u49 Z2490 49),Z3652⟩,⟨⟨(R u109 Z659 109),Z6785,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u113 (R u65 Z1720 65) 113),Z2651,Z3878⟩⟩,⟨⟨⟨Z151,Z4946,Z151,Z151⟩,⟨(R u88 Z1016 88),(R Z7086 u30 30),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1979,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z304,(R (R Z5466 u32 32) u96 96),Z304,Z304⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z7328 u16 16),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u43 Z2225 43),Z3451⟩,⟨⟨Z505,(R (R Z6258 u16 16) u30 30),Z505,Z505⟩,⟨Z1413,(R Z7535 u30 30),Z1413,Z1413⟩,(R u113 Z2515 113),Z3707⟩,⟨⟨(R Z749 u16 16),(R Z6842 u40 40),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1778,(R u49 Z2694 49),(R (R (R Z4151 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4560 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z6892 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1851,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z185,(R Z5080 u78 78),Z185,Z185⟩,⟨(R Z1068 u23 23),(R Z7183 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R Z2021 u40 40),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z354,(R (R (R Z5715 u32 32) u96 96) u126 126),Z354,Z354⟩,⟨Z1315,(R (R Z7366 u16 16) u30 30),Z1315,Z1315⟩,(R u45 Z2312 45),Z3501⟩,⟨⟨(R Z586 u16 16),(R Z6630 u40 40),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1499,(R (R Z7735 u30 30) u40 40),Z1499,Z1499⟩,(R u113 Z2552 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4588 u32 32) u96 96) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,Z6939,Z923,Z923⟩,(R Z1884 u108 108),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z5198 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1125 88),(R Z7293 u16 16),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u112 Z2090 112),Z3325⟩,⟨⟨(R u88 Z398 88),(R (R (R Z5773 u32 32) u96 96) u127 127),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1341,(R Z7405 u40 40),Z1341,Z1341⟩,(R u45 Z2338 45),Z3579⟩,⟨⟨(R Z615 u108 108),(R Z6766 u16 16),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z7778 u30 30),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u113 Z2604 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,(R Z7010 u40 40),Z991,Z991⟩,Z1949,Z2971⟩,⟨⟨Z277,(R (R Z5373 u32 32) u96 96),Z277,Z277⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z7313 u16 16),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R Z2204 u108 108),Z3395⟩,⟨⟨Z475,(R Z6037 u16 16),Z475,Z475⟩,⟨Z1357,Z7463,Z1357,Z1357⟩,(R u49 Z2495 49),Z3658⟩,⟨⟨(R Z665 u78 78),Z6790,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1746,(R u124 Z2662 124),Z3882⟩⟩,⟨⟨⟨Z160,Z4985,Z160,Z160⟩,⟨(R u88 Z1022 88),(R Z7131 u40 40),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1984,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z328,(R (R (R Z5472 u32 32) u96 96) u127 127),Z328,Z328⟩,⟨(R u27 Z1255 27),(R (R Z7344 u16 16) u30 30),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u107 Z2238 107),Z3456⟩,⟨⟨(R Z510 u78 78),(R Z6366 u30 30),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,Z7558,Z1427,Z1427⟩,(R u113 Z2519 113),Z3713⟩,⟨⟨Z753,(R Z6849 u30 30),Z753,Z753⟩,Z1782,(R u113 Z2714 113),(R (R Z4274 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4430 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z775 u111 111),(R Z6854 u30 30),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u43 Z1802 43),Z2736⟩,⟨⟨Z172,(R (R Z5013 u32 32) u96 96),Z172,Z172⟩,⟨Z1029,(R Z7141 u30 30),Z1029,Z1029⟩,Z1990,(R u124 Z3093 124)⟩,⟨⟨Z335,(R (R Z5611 u32 32) u96 96),Z335,Z335⟩,⟨Z1286,(R Z7351 u16 16),Z1286,Z1286⟩,(R u43 Z2246 43),Z3464⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z6537,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z7599 u30 30) u40 40),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R u49 Z2525 49),Z3722⟩⟩,⟨⟨⟨Z35,(R (R Z4565 u32 32) u96 96),Z35,Z35⟩,⟨Z894,(R Z6918 u16 16),Z894,Z894⟩,(R Z1862 u40 40),Z2789⟩,⟨⟨Z190,(R (R (R Z5092 u32 32) u78 78) u96 96),Z190,Z190⟩,⟨(R u87 Z1083 87),(R Z7218 u30 30),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R Z2046 u111 111),(R Z3232 u64 64)⟩,⟨⟨Z380,(R (R (R Z5757 u32 32) u96 96) u120 120),Z380,Z380⟩,⟨Z1323,(R (R Z7377 u16 16) u40 40),Z1323,Z1323⟩,(R u109 Z2322 109),Z3519⟩,⟨⟨(R Z591 u16 16),Z6724,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1513,(R Z7742 u40 40),Z1513,Z1513⟩,(R u113 Z2557 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4766 u78 78) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z929,(R Z6983 u30 30),Z929,Z929⟩,Z1890,(R u113 Z2934 113)⟩,⟨⟨Z244,(R (R Z5269 u32 32) u96 96),Z244,Z244⟩,⟨(R u88 Z1134 88),(R Z7299 u16 16),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 (R u107 Z2139 107) 109),Z3351⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5785 u32 32) u96 96) u120 120) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1346,(R Z7444 u30 30),Z1346,Z1346⟩,(R u45 (R u43 Z2393 43) 45),Z3620⟩,⟨⟨(R u45 Z625 45),(R (R Z6773 u16 16) u40 40),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1591 27),(R (R Z7785 u30 30) u40 40),(R u27 Z1591 27),(R u27 Z1591 27)⟩,Z2626,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R Z7053 u16 16),Z999,Z999⟩,(R Z1966 u40 40),(R u124 Z2987 124)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5380 u32 32) u96 96) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z7321 u16 16),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u43 Z2213 43),Z3418⟩,⟨⟨Z485,(R Z6170 u16 16),Z485,Z485⟩,⟨(R u27 Z1365 27),(R Z7522 u30 30),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u113 Z2508 113),Z3672⟩,⟨⟨(R Z696 u30 30),Z6802,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1769,Z2670,(R (R Z4010 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4515 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z812 112),(R Z6869 u40 40),(R u112 Z812 112),(R u112 Z812 112)⟩,(R u107 Z1819 107),Z2750⟩,⟨⟨Z177,(R (R (R Z5019 u32 32) u96 96) u126 126),Z177,Z177⟩,⟨(R u88 Z1034 88),(R Z7173 u16 16),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1994,(R u45 Z3108 45)⟩,⟨⟨(R u87 Z342 87),Z5617,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1304 u91 91),(R (R Z7356 u16 16) u40 40),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2301 45),Z3489⟩,⟨⟨(R u107 Z547 107),(R (R Z6577 u30 30) u40 40),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1490 u30 30),(R Z7603 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2529 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4573 u32 32) u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,(R (R Z6923 u16 16) u30 30),Z899,Z899⟩,Z1867,Z2804⟩,⟨⟨Z194,(R (R (R Z5149 u32 32) u78 78) u96 96),Z194,Z194⟩,⟨Z1102,(R Z7258 u30 30),Z1102,Z1102⟩,(R u112 Z2077 112),Z3237⟩,⟨⟨(R u88 Z389 88),(R (R Z5762 u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1334,(R (R Z7383 u16 16) u40 40),Z1334,Z1334⟩,(R u109 Z2326 109),Z3531⟩,⟨⟨Z596,(R Z6739 u30 30),Z596,Z596⟩,⟨Z1517,Z7759,Z1517,Z1517⟩,(R u49 Z2576 49),Z3828⟩⟩,⟨⟨⟨Z87,(R (R Z4803 u32 32) u96 96),Z87,Z87⟩,⟨Z933,(R Z7001 u30 30),Z933,Z933⟩,(R u109 Z1918 109),Z2952⟩,⟨⟨Z258,(R (R (R Z5275 u32 32) u96 96) u126 126),Z258,Z258⟩,⟨Z1138,(R Z7303 u16 16),Z1138,Z1138⟩,Z2175,Z3372⟩,⟨⟨(R u65 Z449 65),Z5962,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,(R Z7453 u30 30),Z1350,Z1350⟩,(R u128 (R u112 Z2477 112) 128),Z3639⟩,⟨⟨(R u45 Z637 45),Z6779,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7792 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2647,Z3875⟩⟩,⟨⟨⟨Z141,(R (R Z4927 u32 32) u96 96),Z141,Z141⟩,⟨Z1009,(R Z7065 u16 16),Z1009,Z1009⟩,Z1972,Z2999⟩,⟨⟨(R Z298 u78 78),(R (R Z5454 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1200 87),(R Z7325 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2222 43),Z3436⟩,⟨⟨Z499,(R Z6209 u40 40),Z499,Z499⟩,⟨(R u27 Z1384 27),(R Z7532 u30 30),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u113 Z2512 113),Z3682⟩,⟨⟨(R Z746 u16 16),(R Z6830 u30 30),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1773,(R u49 Z2682 49),(R (R Z4084 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4557 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6875,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1837,Z2770⟩,⟨⟨Z182,(R Z5045 u126 126),Z182,Z182⟩,⟨(R Z1064 u23 23),(R Z7178 u16 16),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R Z2017 u40 40),(R u109 Z3151 109)⟩,⟨⟨(R u87 Z346 87),(R (R Z5710 u32 32) u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1309,(R (R Z7363 u16 16) u30 30),Z1309,Z1309⟩,(R u45 Z2309 45),Z3496⟩,⟨⟨Z565,(R Z6586 u30 30),Z565,Z565⟩,⟨Z1496,(R Z7700 u30 30),Z1496,Z1496⟩,(R u113 Z2549 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4582 u32 32) u96 96) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R Z6928 u16 16),Z907,Z907⟩,Z1876,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z5155 u32 32) u78 78) u96 96) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1122 88),(R Z7263 u30 30),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u112 Z2084 112),Z3321⟩,⟨⟨Z394,(R (R Z5768 u32 32) u96 96),Z394,Z394⟩,⟨Z1338,(R Z7393 u16 16),Z1338,Z1338⟩,(R u45 Z2335 45),Z3572⟩,⟨⟨Z608,(R Z6758 u40 40),Z608,Z608⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z7773 u30 30),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u49 Z2591 49),Z3832⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4860 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z981 87),(R Z7005 u30 30),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u109 Z1931 109),Z2965⟩,⟨⟨Z267,Z5344,Z267,Z267⟩,⟨Z1146,(R Z7309 u16 16),Z1146,Z1146⟩,Z2201,Z3392⟩,⟨⟨Z471,(R Z5994 u30 30),Z471,Z471⟩,⟨Z1354,(R Z7457 u30 30),Z1354,Z1354⟩,(R u49 Z2491 49),Z3653⟩,⟨⟨(R u109 Z660 109),Z6786,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2652 u60 60),Z3879⟩⟩,⟨⟨⟨Z152,(R (R Z4956 u32 32) u96 96),Z152,Z152⟩,⟨Z1018,(R Z7089 u40 40),Z1018,Z1018⟩,Z1981,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z307,(R (R Z5467 u32 32) u96 96),Z307,Z307⟩,⟨(R u88 Z1239 88),(R Z7329 u16 16),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u107 Z2232 107),Z3452⟩,⟨⟨(R Z506 u78 78),(R Z6278 u16 16),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1415 27),(R Z7536 u30 30),(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u113 Z2516 113),Z3708⟩,⟨⟨Z750,Z6843,Z750,Z750⟩,Z1779,(R u113 Z2708 113),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4561 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z6901 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1853,(R Z2783 u120 120)⟩,⟨⟨Z186,(R Z5081 u78 78),Z186,Z186⟩,⟨(R u87 Z1070 87),(R Z7184 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2022,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R (R Z5716 u32 32) u96 96) u127 127),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1316,(R (R Z7367 u16 16) u30 30),Z1316,Z1316⟩,(R u109 Z2314 109),Z3505⟩,⟨⟨(R Z587 u16 16),(R Z6654 u40 40),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1503,(R Z7736 u30 30),Z1503,Z1503⟩,(R u113 Z2553 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4733 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,(R Z6940 u40 40),Z924,Z924⟩,(R Z1885 u108 108),Z2893⟩,⟨⟨(R u65 Z227 65),(R (R Z5212 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z7294 u16 16),Z1127,Z1127⟩,(R u112 Z2093 112),Z3326⟩,⟨⟨(R u88 Z399 88),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1342,Z7406,Z1342,Z1342⟩,(R u45 Z2339 45),Z3589⟩,⟨⟨(R Z616 u108 108),(R Z6768 u16 16),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1572,(R Z7779 u30 30),Z1572,Z1572⟩,(R u113 Z2605 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4866 u32 32) u96 96) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z7022 u40 40),Z992,Z992⟩,Z1950,(R Z2972 u60 60)⟩,⟨⟨Z283,(R (R Z5374 u32 32) u96 96),Z283,Z283⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z7314 u16 16) u40 40),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R Z2205 u108 108),Z3397⟩,⟨⟨Z478,(R Z6066 u30 30),Z478,Z478⟩,⟨Z1358,(R Z7474 u40 40),Z1358,Z1358⟩,(R u49 Z2496 49),Z3660⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6796,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1754,(R u124 Z2663 124),Z3883⟩⟩,⟨⟨⟨Z161,(R Z4987 u120 120),Z161,Z161⟩,⟨Z1025,(R Z7137 u30 30),Z1025,Z1025⟩,Z1985,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z330,(R (R Z5598 u32 32) u96 96),Z330,Z330⟩,⟨(R u27 Z1266 27),(R Z7346 u16 16),(R u27 Z1266 27),(R u27 Z1266 27)⟩,(R u107 Z2239 107),Z3458⟩,⟨⟨(R Z511 u78 78),(R Z6378 u40 40),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1453,(R Z7579 u30 30),Z1453,Z1453⟩,(R u113 Z2521 113),Z3715⟩,⟨⟨Z755,(R (R Z6850 u30 30) u40 40),Z755,Z755⟩,Z1784,(R u113 Z2718 113),(R (R Z4276 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27953 ok27953)
