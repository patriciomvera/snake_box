import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 9445831941913494585394) (lf 57349)) (node (lf 59927477723179) (lf 102266258800686) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 1080987067548958766) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 1044909887320457224) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812293645844612) (lf 3162479) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 13691224140) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53331750412365) (lf 1008908579166224442) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558232961156) (lf 131954482855966) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136309) (lf 7600923336363444011038) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 131955623395412) (lf 8120967257) (lf 8120967257)) (node (lf 16577880247) (lf 1071946878650122276) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005338427527) (lf 131955624009812) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823216672799) (lf 918826691282436136) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876163) (lf 134154579509308) (lf 1876163) (lf 1876163)) (node (lf 141304358904001) (lf 114354578489386) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1335431) (lf 3342661) (lf 9003074058645175894072) (lf 1335431)) (node (lf 26941189316623) (lf 15033172020) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 1008908577555300404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 9445669789237164769288) (lf 15906726091) (lf 15906726091))) (node (node (lf 1679493) (lf 3506553) (lf 1679493) (lf 1679493)) (node (lf 1089973376418857106) (lf 1966200) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353741) (lf 918839885421969472) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347177) (lf 936830091722719252) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627467) (lf 1008901984982138926) (lf 12550627467) (lf 12550627467)) (node (lf 12886417590) (lf 8265096195010743402526) (lf 12886417590) (lf 12886417590)) (node (lf 2056415) (lf 1004399483054063624) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 9445831934216913190948) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241161) (lf 139651063988344) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 7600842279266732589100) (lf 4362575921) (lf 4362575921)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 1062977062656868394) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 1071971067906097212) (lf 10000343173)) (node (lf 131403519221927) (lf 105565599039546) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458500) (lf 1144037459110920244) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 132507057873069) (lf 1044913185855193102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 13087522846) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 774706005379743774) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1144019866925105216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 90164114571300) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 35738222026797) (lf 7527055300772736909352) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 122606552842276) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658419772) (lf 9002839861568947552294) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121824393) (lf 10604216350) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 900814491527741484) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8707610875103090622472) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1071953475719888944) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 1153035862406725694) (lf 11208302727)) (node (lf 3288703017) (lf 12885884992) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1008906380142968886) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 1071934784022216718) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1204243) (lf 15033172003) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 86869740519454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 8265069198701746569292) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774711505958748292) (lf 131954483134528) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244511) (lf 7600923341861002149928) (lf 35738356244511) (lf 35738356244511)) (node (lf 106390194929471084095537232) (lf 116012436029482) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153061709118619870) (lf 96761184387114) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 7084387489496965791790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8707655911099364409352) (lf 15503777959) (lf 15503777959)) (node (lf 3326257) (lf 9003074054247129382960) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3195197) (lf 1044936275599523896) (lf 90119)) (node (lf 59927477723173) (lf 113261375242286) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107132035271) (lf 131953073258542) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 1152996279987961864) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 63225610018867) (lf 16107814990) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750395977) (lf 1144046259230720058) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762097385646) (lf 792714902304587796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546503) (lf 900827139132686376) (lf 10671546503) (lf 10671546503)) (node (lf 35737953542185) (lf 864777997927317534) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 131956428701792) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365750) (lf 7674728330355460833316) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8486322021408760414342) (lf 131956429316192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 1080980470076440616) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 140752454680636) (lf 1892547) (lf 1892547)) (node (lf 141304291786944) (lf 134148203708458) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1597579) (lf 3391821) (lf 129749620342844) (lf 1597579)) (node (lf 61026184060943) (lf 17046683700) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 105561438289972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 9003074032256896827400) (lf 1941613) (lf 1941613))) (node (node (lf 5301723143) (lf 3391869) (lf 5301723143) (lf 5301723143)) (node (lf 31339638579221) (lf 17046683768) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898670284) (lf 927847084676726848) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 141303419347121) (lf 1153002877057728532) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302559) (lf 102265520603188) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 1080987066475216926) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1004417075240370184) (lf 1728667) (lf 1728667)) (node (lf 17114816755) (lf 1062940778772643878) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833158153) (lf 95668115193886) (lf 31338833158153) (lf 31338833158153)) (node (lf 8657575993) (lf 94566321913900) (lf 8657575993) (lf 8657575993)) (node (lf 7315693605) (lf 738665109706276872) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 1153051255569743914) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3490135) (lf 1099005860212703292) (lf 1351813)) (node (lf 130853696299174) (lf 116560715481146) (lf 130853696299174) (lf 130853696299174)) (node (lf 14027432139) (lf 8322482228) (lf 14027432139) (lf 14027432139)) (node (lf 1080994218402152652) (lf 9002803819577788989454) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 927837191354310790) (lf 13087653934) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 64325524299797) (lf 7379481342685233922078) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 918844283468480584) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 1071946878649974820) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 864793393975787578) (lf 1368227) (lf 1368227)) (node (lf 68723570860077) (lf 783718702192640040) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810645) (lf 1004399485067329574) (lf 1810645) (lf 1810645)) (node (lf 114852675792886373586534460) (lf 1044926379994873894) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447402121) (lf 11274715176) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115943860034904130) (lf 1080980470344876076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 828737101985300488) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 1062946276330946608) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 9445669822222513602628) (lf 13355835527)) (node (lf 106114751783085) (lf 113263120072776) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929432590) (lf 1144014369366933558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 936826793187852302) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013707411) (lf 1966243) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9371765731446508404766) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728663) (lf 1008918474770874444) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 7231952429390097743908) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1026915284114751620) (lf 1144021520621748288) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 69823350956087) (lf 864783495753891880) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564942040) (lf 134154579509290) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 1062946276330831914) (lf 2105473) (lf 2105473))) (node (node (lf 32438747504683) (lf 102266124582956) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 7527136368864564609070) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 9002812823478508863496) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375413) (lf 9002839868166017318962) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 1153022668267028536) (lf 77978150488493595035746308)) (node (lf 15906218149) (lf 139649654702126) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 1144009971320455214) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1098953083654225928) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 16107864148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858317001) (lf 8265042170506912530496) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107217) (lf 801722101559345172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302683) (lf 131954482937896) (lf 1302683) (lf 1302683)) (node (lf 11511056563710617616424) (lf 900806794946347038) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 680011) (lf 1144037459111116896) (lf 680011) (lf 680011)) (node (lf 66528306077753) (lf 9445669804630327558180) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174565) (lf 123158389555296) (lf 31338833174565) (lf 31338833174565)) (node (lf 70922862583869) (lf 9371954888128416448552) (lf 70922862583869) (lf 70922862583869)) (node (lf 1925283) (lf 1153055653616320595) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 129749620342826) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3408207) (lf 936856480001851452) (lf 1089541)) (node (lf 34637770743823) (lf 112162400469046) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893214411) (lf 1008922871206674484) (lf 13893214411) (lf 13893214411)) (node (lf 68726792233005) (lf 666610814203101198) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325524299827) (lf 7084306415907579953182) (lf 64325524299827) (lf 64325524299827)) (node (lf 942163) (lf 1008911877701107776) (lf 942163) (lf 942163)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 122056462254230) (lf 116561319460916) (lf 122056462254230) (lf 122056462254230)) (node (lf 34638576115755) (lf 131951999549470) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956932425629850) (lf 1152999578523033614) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16846250171) (lf 7674638259462424887334) (lf 16846250171) (lf 16846250171))) (node (node (lf 57728186064937) (lf 105563719991326) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953518256) (lf 7600878308063751618604) (lf 12953518256) (lf 12953518256)) (node (lf 15906709733) (lf 8707601867903835865096) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 828759092620623920) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1153051255569743932) (lf 13221798021)) (node (lf 130853629116558) (lf 12483264570) (lf 130853629116558) (lf 130853629116558)) (node (lf 14027432133) (lf 7822257256844736544822) (lf 14027432133) (lf 14027432133)) (node (lf 1067481769849749676) (lf 7674674275065304383502) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 401423) (lf 12483584058) (lf 401423) (lf 401423)) (node (lf 93091568025198314593222676) (lf 783713204634501150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 974937) (lf 1080987069293789256) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 792723698397610020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 55528894308389) (lf 102265521111098) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723570810925) (lf 92367030222888) (lf 68723570810925) (lf 68723570810925)) (node (lf 1040479) (lf 116010288283690) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634747998) (lf 1153012772662378534) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 101716168319113) (lf 109962437656616) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747322053) (lf 1008900882853265452) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449927719) (lf 1044909887320309768) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 8560172052492199690288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3260777) (lf 9445831951809099235396) (lf 1122313)) (node (lf 132504104607919) (lf 13422755912) (lf 132504104607919) (lf 132504104607919)) (node (lf 131405532684431) (lf 864793391090106426) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 9445669792535699652622) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 983107) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 7600896314765679738910) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 112158508515404) (lf 1630359) (lf 1630359)) (node (lf 134706416615636) (lf 8781478931584518651940) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952419553314) (lf 954875284275494988) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638576148527) (lf 8265042157312772997160) (lf 34638576148527) (lf 34638576148527)) (node (lf 876645) (lf 1044957720908464176) (lf 876645) (lf 876645)) (node (lf 70927023808609) (lf 1062947375842476074) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 90068884532266470469812234) (lf 113261241024556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503777927) (lf 1080969475362652206) (lf 15503777927) (lf 15503777927)) (node (lf 108807751456828358694338600) (lf 8560117987306438590472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 1062947375842558002) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 9445615772429915291704) (lf 1335429)) (node (lf 34637904994347) (lf 13422362676) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107668971721) (lf 100063880069172) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 8560226073697495678984) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 16107962464) (lf 133603213598867) (lf 133603213598867)) (node (lf 132505178595529) (lf 9371846814931498893376) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 828743699457835028) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671579283) (lf 1144006675268616232) (lf 10671579283) (lf 10671579283)) (node (lf 11511308769138242388008) (lf 9371864810638310735902) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1810635) (lf 139654083887228) (lf 1810635) (lf 1810635)) (node (lf 113643749955258445950812216) (lf 9445777891021384646692) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26940786663433) (lf 16107724924) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862583857) (lf 92367299215400) (lf 70922862583857) (lf 70922862583857)) (node (lf 8929278100447367282850) (lf 8559928836122088685576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1153029265336860714) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 1098986069003108412) (lf 2483200005)) (node (lf 61027123585063) (lf 16107618358) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 1144030862041055284) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 7674584203072756809742) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286629) (lf 6420241643651337650206) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 131954281250880) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8781397866791225835556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 532511) (lf 10939760692) (lf 532511) (lf 532511)) (node (lf 137451504287898) (lf 6715398561528040243240) (lf 137451504287898) (lf 137451504287898)) (node (lf 8389402717) (lf 122606552694820) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558077) (lf 828753594928267302) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101716168335525) (lf 116558836432926) (lf 101716168335525) (lf 101716168335525)) (node (lf 140750441873584) (lf 819749698503360556) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443613413) (lf 6789149491433807593480) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 882802288551755824) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 1044942872669356094) (lf 2617368583)) (node (lf 35737416622121) (lf 113262583201856) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 864791192335286326) (lf 14832738501) (lf 14832738501)) (node (lf 69826438094895) (lf 882783596854083598) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 663561) (lf 13423370312) (lf 663561) (lf 663561)) (node (lf 34638441930791) (lf 954849988058710046) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 131954818089032) (lf 974871) (lf 974871)) (node (lf 64329148440629) (lf 8707655926492527198244) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 88255274414891845003001860) (lf 927847087293972544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11658900734477227950124) (lf 8264979106917989695528) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2089183) (lf 14160461866) (lf 2089183) (lf 2089183)) (node (lf 141304358985975) (lf 9445777892120896274470) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 128105521225897) (lf 123156577386536) (lf 128105521225897) (lf 128105521225897)) (node (lf 125908377247941) (lf 94566322470956) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 792708305234821128) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 8707800048277673082928) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205152082650513412) (lf 3195245) (lf 9445795942803289505896) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 116561923440716) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125265038) (lf 927843786141843514) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 6493992585651732906004) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 17047249022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685179542) (lf 837756400431480862) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510288981) (lf 1008919574550937678) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 882795691481989156) (lf 7986896951) (lf 7986896951))) (node (node (lf 100617059377319) (lf 112163273244748) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 7600977385056530694184) (lf 69823216705583) (lf 69823216705583)) (node (lf 106994141370981130044981282) (lf 122609505796156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889590849) (lf 1062950674377408554) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 33538393350187) (lf 11543707692) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 8265069182209072152622) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 9445561702846107680776) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522871) (lf 1098976173398409266) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 101159230996536) (lf 90117)) (node (lf 33538393350181) (lf 105564793733166) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 1008901982096457774) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 1062924286098374664) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812293645844612) (lf 3211631) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564863656) (lf 139651667968076) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5436465229) (lf 1008908579434659898) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017710) (lf 9445471637450629873684) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691241495) (lf 92369915904040) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558569) (lf 7822284265248361283614) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901705) (lf 131955623428180) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 1098968476816998436) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715398561535624495238) (lf 116561319755860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216607263) (lf 9371864816135868874792) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876131) (lf 140746078969916) (lf 1876131) (lf 1876131)) (node (lf 141304358772929) (lf 127550328635434) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597575) (lf 3408201) (lf 9445795916415010439224) (lf 1597575)) (node (lf 61026184060967) (lf 1966132) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 102262903357492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 8707908112678497615880) (lf 16846282987) (lf 16846282987))) (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 8929061901273685835922) (lf 1966204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 9371864829330008408128) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1044916484390223892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269909) (lf 131954482987054) (lf 1269909) (lf 1269909)) (node (lf 12416630952) (lf 1080980469405351966) (lf 12416630952) (lf 12416630952)) (node (lf 1826971) (lf 116007604027400) (lf 1826971) (lf 1826971)) (node (lf 8523849851) (lf 792724797103882278) (lf 8523849851) (lf 8523849851))) (node (node (lf 31339370061861) (lf 139651063988348) (lf 31339370061861) (lf 31339370061861)) (node (lf 8657575997) (lf 837764092583641132) (lf 8657575997) (lf 8657575997)) (node (lf 7047258149) (lf 738665108498317320) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 1153049056546455594) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 1153035862406725692) (lf 11074084997)) (node (lf 131403519221903) (lf 109963645616186) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124497688531386436) (lf 16107110452) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057823949) (lf 1062927584633110542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927828394254614662) (lf 13087604776) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 6715398556030482104350) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 8265060189303468556360) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 936838887815594020) (lf 7852679219) (lf 7852679219))) (node (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 68723839311931) (lf 7600842277067709333544) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305037) (lf 1044957720103157796) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658288700) (lf 91263626346534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289447) (lf 139648580960286) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 1080976072298299436) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 8781397851398063046664) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1098975073886765104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1099008059235991614) (lf 13355786375)) (node (lf 4362477613) (lf 12885917760) (lf 4362477613) (lf 4362477613)) (node (lf 61028331806735) (lf 1008906380411404342) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503584176538181550126) (lf 1098956382189092878) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 6863008537417445982238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777815) (lf 1080977173957427276) (lf 1777815) (lf 1777815)) (node (lf 112434676557187077582389300) (lf 9445534696641506197540) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026915284316102818) (lf 107215269593152) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 69823350956091) (lf 8265006128515753967656) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345441489) (lf 127557509644330) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153061709118554334) (lf 882802288551657514) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 8560118005452542083208) (lf 95669054717996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 8264979110216524578862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 9002803816279254106120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 9445795912016963928112) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3244349) (lf 1062950674377441336) (lf 155655)) (node (lf 11879686309) (lf 123156980039726) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614601) (lf 131953073291310) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 882780298319216648) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 63225878470707) (lf 13825409102) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436448841) (lf 102262903865402) (lf 5436448841) (lf 5436448841)) (node (lf 9372022478413690945710) (lf 792714902438805524) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12282224791) (lf 918841537642201128) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023605) (lf 864777998195752990) (lf 66524816023605) (lf 66524816023605)) (node (lf 761931) (lf 131956428734560) (lf 761931) (lf 761931)) (node (lf 66528440393833) (lf 8560172045895129923620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8486322024707295297670) (lf 123156242038880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356260921) (lf 1080987067146305576) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892515) (lf 140746078969918) (lf 1892515) (lf 1892515)) (node (lf 141304291655872) (lf 140746078781482) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1335443) (lf 3457357) (lf 130849266188348) (lf 1335443)) (node (lf 34637770743847) (lf 102266795671606) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 131954817695796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792478797) (lf 9445795890026731372552) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3154370575) (lf 3416479) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864371) (lf 17046683772) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898670280) (lf 954868682172563520) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 1098959680723992596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228112407) (lf 105564055535668) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399027) (lf 1008893186003435550) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 1044957718224109576) (lf 2056395) (lf 2056395)) (node (lf 17114816747) (lf 6789194543922755797030) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728185999397) (lf 10603626526) (lf 57728185999397) (lf 57728185999397)) (node (lf 8657575985) (lf 6863008545114027376684) (lf 8657575985) (lf 8657575985)) (node (lf 7852564549) (lf 7231862342004387381256) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 1153055653616320554) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1613957) (lf 3359067) (lf 1153049056546455612) (lf 1613957)) (node (lf 1071953480082833550) (lf 123157785346106) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130305886871749) (lf 139646433427508) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218402152620) (lf 801718803024461838) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 122889) (lf 1335348) (lf 122889) (lf 122889)) (node (lf 64324987297813) (lf 7527055295275178770462) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 8265069196502723313736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 1098968476816850980) (lf 16443662515) (lf 16443662515))) (node (node (lf 1466531) (lf 878307492936286266) (lf 1466531) (lf 1466531)) (node (lf 35738221977645) (lf 783718702461075496) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810637) (lf 116009617293350) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 1062940778772791334) (lf 2089087) (lf 2089087))) (node (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 954857687056285740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986815079) (lf 74770817564680) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 1098975073886781488) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8707908145663846449220) (lf 11208417415)) (node (lf 132503030849709) (lf 116561655005256) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644899552838074382) (lf 1144014369366966326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 1044913185855356942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 1966275) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 7084387480700872769566) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827015) (lf 1008918475039309900) (lf 1827015) (lf 1827015)) (node (lf 16443654372) (lf 7674674287159932289060) (lf 16443654372) (lf 16443654372))) (node (node (lf 1368103) (lf 1008916280780783688) (lf 1368103) (lf 1368103)) (node (lf 35738356146207) (lf 9371810772940340330536) (lf 35738356146207) (lf 35738356146207)) (node (lf 1153045214564942032) (lf 140751649374250) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841401) (lf 1098975073886666794) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 90067113590792198824411146) (lf 105564659515436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512007) (lf 7600923345159537033262) (lf 13490512007) (lf 13490512007)) (node (lf 13282196222757368004680) (lf 828737102253850632) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391797) (lf 97860696113202) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1044936275599540280) (lf 1106053)) (node (lf 129754184655012) (lf 12214255668) (lf 129754184655012) (lf 129754184655012)) (node (lf 114912455598217) (lf 837769590141796404) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7674728314962298044424) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3309941) (lf 1171595) (lf 1171595)) (node (lf 102816619585683) (lf 14228062292) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573325) (lf 1080973874617188416) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107185) (lf 9002812830075578630164) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 107213658980392) (lf 1269907) (lf 1269907)) (node (lf 94300641436780481776877608) (lf 9371846796239801221150) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007691) (lf 1144037459111149664) (lf 1007691) (lf 1007691)) (node (lf 70926621024313) (lf 8707908128071660404772) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 131952670605352) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 639585916695986184) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 936856480001851434) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1044942872669356092) (lf 1409359877)) (node (lf 61027123585067) (lf 113261912113206) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772278987) (lf 131955623100468) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590604) (lf 6125057700878335901710) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 96217938911371) (lf 3383707) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 8264898036627138740254) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 1008911877969543232) (lf 1745107) (lf 1745107)) (node (lf 141303419117745) (lf 747687702123823140) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 122056462254222) (lf 123156241842228) (lf 122056462254222) (lf 122056462254222)) (node (lf 94905178124558541550665754) (lf 1144046257351671838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 116008409186324) (lf 1810525) (lf 1810525)) (node (lf 1144052310303654074) (lf 8560081975002093977638) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 57727649128457) (lf 109961766567966) (lf 57727649128457) (lf 57727649128457)) (node (lf 140750441873584) (lf 7822239236948668891180) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443580645) (lf 8781388844198808289288) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 8560118009296671146032) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1153052355081388092) (lf 1105927)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (node (lf 14832771277) (lf 8264979114614571089974) (lf 14832771277) (lf 14832771277)) (node (lf 1080994217999302828) (lf 8707691943194918322190) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 663567) (lf 13087752250) (lf 663567) (lf 663567)) (node (lf 1499191) (lf 783713204902936606) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 1008916275747618888) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 792723698531827748) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 102265521143866) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11658630518499585720364) (lf 92367298658344) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 778271) (lf 122607358050346) (lf 778271) (lf 778271)) (node (lf 115457138711704186634616894) (lf 9445615762534310641702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160357) (lf 112161460944936) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 9371954890327439704108) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1062924286098227208) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 8707746005082144538672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899020807) (lf 3309929) (lf 8707908152260916215888) (lf 4899020807)) (node (lf 106114751766697) (lf 13422788680) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297862) (lf 864793391358541882) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 9003056021156922195982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801122323) (lf 1597560) (lf 46732801122323) (lf 46732801122323)) (node (lf 828762948696850582) (lf 7822257243650597011486) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023575) (lf 1144026463994871884) (lf 2023575) (lf 2023575)) (node (lf 16443539668) (lf 9002839860469435924516) (lf 16443539668) (lf 16443539668))) (node (node (lf 88859811084653856798556166) (lf 1008918477656555596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148511) (lf 900812292504485928) (lf 34638576148511) (lf 34638576148511)) (node (lf 942181) (lf 1153037514895786032) (lf 942181) (lf 942181)) (node (lf 70927023808577) (lf 101159096746026) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646665) (lf 864786794020339758) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 8707691939896383438856) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408183) (lf 1098976173398392882) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 8707908139066776682552) (lf 1597573)) (node (lf 26941189349391) (lf 13690830900) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311039013001) (lf 1144014369366392884) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891))) (node (node (lf 1417355) (lf 3424633) (lf 1417355) (lf 1417355)) (node (lf 837769598262853778) (lf 15033368672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132506252353743) (lf 8265060184905422045248) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363537) (lf 9002839851673342902292) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671579275) (lf 1144021519011135528) (lf 10671579275) (lf 10671579275)) (node (lf 106115288719529) (lf 927828392710619166) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 139646433460344) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 8781713118765142343716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 57727649128487) (lf 139654084452478) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738222010417) (lf 1144006672785539112) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876069) (lf 9002650693891923230728) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1044949469739221034) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 1153029265336860732) (lf 4630683653)) (node (lf 61026049777679) (lf 12214796342) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 131956428505140) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 8707601871202370748430) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 33538930286613) (lf 774706000816341022) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1144046259633373248) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 792723697592254500) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 794655) (lf 13087244340) (lf 794655) (lf 794655)) (node (lf 16778748058) (lf 6862972514117985091624) (lf 16778748058) (lf 16778748058)) (node (lf 6241820749) (lf 950356289404665892) (lf 6241820749) (lf 6241820749)) (node (lf 70926889492541) (lf 828753595062485030) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 92919941079177) (lf 123155906297886) (lf 92919941079177) (lf 92919941079177)) (node (lf 140750441873584) (lf 1080966176693501996) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676933) (lf 747672308961034248) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 936845484885508144) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 1098986069003108414) (lf 4765048839)) (node (lf 3288719401) (lf 116561118134336) (lf 3288719401) (lf 3288719401)) (node (lf 15906480325) (lf 9371810780636921724982) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182222) (lf 936826793187835918) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5436219401) (lf 13691805772) (lf 5436219401) (lf 5436219401)) (node (lf 31339772698647) (lf 1008893184392462366) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038938879508502) (lf 131954818121800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867093) (lf 9445525689442251440164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658900736126696718380) (lf 9371783751342576058408) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1826975) (lf 14965768234) (lf 1826975) (lf 1826975)) (node (lf 141304358985967) (lf 9003074048749571244070) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128104984289417) (lf 16107503656) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 6863008546213539004462) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257831) (lf 7231916385199915925512) (lf 15638257831) (lf 15638257831)) (node (lf 3178801) (lf 9445669811227397324848) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261111943) (lf 3244397) (lf 9445804950002544263272) (lf 110512261111943)) (node (lf 864788446912544936) (lf 123158993305676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8781650092016033906830) (lf 8265096210403906191418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 6567779561946705330196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981059645083369476) (lf 89620801290270) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 9371783745845017919518) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 131955220742222) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 936838887815741476) (lf 8523800631) (lf 8523800631))) (node (node (lf 127005338443943) (lf 112163273277516) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 8265060171711282511912) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892581) (lf 127557509644348) (lf 1892581) (lf 1892581)) (node (lf 70926889394241) (lf 1153022668266995754) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 59926672416811) (lf 11543740460) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 927837188803641390) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 74770951929864) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211577) (lf 9002893911361545863218) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 882806686598266936) (lf 155653)) (node (lf 59926672416805) (lf 109962840309806) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 1008901982364893230) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1071931485487333384) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109962438189190) (lf 3244399) (lf 109962438189190) (lf 109962438189190)) (node (lf 1466419) (lf 116562057658446) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 9371954898024021098554) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 792714901499232276) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546515) (lf 864783498371137576) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 8265006123018195828766) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272277) (lf 1144046260975550548) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 1153011673150750756) (lf 17114783927) (lf 17114783927))) (node (node (lf 8486322024707362447522) (lf 116561319788628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 96111964126363120197550110) (lf 8265069178910537269288) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1925351) (lf 140751649374268) (lf 1925351) (lf 1925351)) (node (lf 141303419248833) (lf 129749620326442) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1204363) (lf 3424585) (lf 114354578505788) (lf 1204363)) (node (lf 34637904994319) (lf 983092) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560226109437932765320) (lf 954868679756480564) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 8781695088973470040072) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729888388) (lf 3219847) (lf 112161729888388) (lf 112161729888388)) (node (lf 33538930286643) (lf 17047617662) (lf 33538930286643) (lf 33538930286643)) (node (lf 1008921229322191048) (lf 8265069192104676802624) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507057856689) (lf 1062930883168141332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1810581) (lf 95668451344430) (lf 1810581) (lf 1810581)) (node (lf 105565532897448) (lf 954849990743326750) (lf 105565532897448) (lf 105565532897448)) (node (lf 1728715) (lf 122604673794056) (lf 1728715) (lf 1728715)) (node (lf 8389615675) (lf 828753594659717158) (lf 8389615675) (lf 8389615675))) (node (node (lf 26940786647049) (lf 92369580261406) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362543153) (lf 864785690750517292) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 1071986461069115434) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 1062977062656868412) (lf 13221568645)) (node (lf 131403384938639) (lf 112162668904506) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285802504266) (lf 16107143220) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057823917) (lf 792711603769704462) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927837190347636870) (lf 11544059948) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538661720085) (lf 6862972508620426952734) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 1080976074177347656) (lf 134704470204565) (lf 134704470204565)) (node (lf 111830139851395719213236274) (lf 1044925280483098660) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 417827) (lf 100066497855542) (lf 417827) (lf 417827)) (node (lf 33539064504365) (lf 8264925063722461151272) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843421) (lf 1062965521542905892) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672121417788) (lf 882796790993616934) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335497) (lf 94569274638376) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 918828890037256236) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 9445480638052814864392) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 1153018270220517424) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 1153055653616320574) (lf 10134610055)) (node (lf 4362477609) (lf 139650862661696) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465414) (lf 9371954895824997842998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735787) (lf 1152999578522845198) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3422724115) (lf 15033172035) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7084369466302363254814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 954875279242330188) (lf 1728711) (lf 1728711)) (node (lf 112434528969722038816768052) (lf 828752495416639524) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8412490009117514285188) (lf 105564056027200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211759) (lf 1080969474959999016) (lf 35738356211759) (lf 35738356211759)) (node (lf 9445746397716005191888) (lf 129756532932650) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1153061708850118878) (lf 936845484885409834) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8560118009301034123400) (lf 11543150636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302198343) (lf 9371783754641110941742) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 801715504489578504) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 9445831940813982957616) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548871) (lf 3277117) (lf 1071957873766400056) (lf 548871)) (node (lf 130304007577765) (lf 16107552814) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 95665834098734) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110232232) (lf 936823494652968968) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 92484965266054652776169490) (lf 13825441870) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223437) (lf 1144016568390221882) (lf 6510223437) (lf 6510223437)) (node (lf 132507192107241) (lf 9002803822876323872788) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 954870334661230632) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 9371810767442782191646) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007709) (lf 1144046261780856928) (lf 1007709) (lf 1007709)) (node (lf 70926621122665) (lf 8560226089090658467876) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1384489) (lf 123158389522528) (lf 1384489) (lf 1384489)) (node (lf 35738356260913) (lf 1008898683561574440) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990891) (lf 1153051261139943532) (lf 1990891) (lf 1990891)) (node (lf 1157564758318907584) (lf 114354578505770) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1597587) (lf 3490125) (lf 134148203724860) (lf 1597587)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 109959484866612) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478765) (lf 9445804897225986129928) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301854223) (lf 3441021) (lf 5301854223) (lf 5301854223)) (node (lf 33538661834789) (lf 6420223629252828135454) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080987069898653896) (lf 954868682440998976) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314385) (lf 9003056024455457079316) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4228112399) (lf 109962102112308) (lf 4228112399) (lf 4228112399)) (node (lf 34638710399019) (lf 9371954882630858309662) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 116008006533134) (lf 1663131) (lf 1663131)) (node (lf 17114816699) (lf 792724797909237798) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112224777) (lf 100066161770526) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228421268288241712) (lf 7379517379178834346028) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564517) (lf 7674584199774221926408) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 801737494722134064) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1071986461069115452) (lf 11074183301)) (node (lf 130853696299150) (lf 16107651130) (lf 130853696299150) (lf 130853696299150)) (node (lf 13758980293) (lf 139646433460276) (lf 13758980293) (lf 13758980293)) (node (lf 8855504637150434525356) (lf 828740400788733966) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288457225) (lf 1597492) (lf 3288457225) (lf 3288457225)) (node (lf 93091568025198314593337380) (lf 8264925058224903012382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1080977173688991816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1153011673150603300) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 1008908582051905594) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 9371729708147047514152) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 122606687060006) (lf 794719) (lf 794719)) (node (lf 70927023726655) (lf 1071947978161750054) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 97318121808009) (lf 102265856147496) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 1080987067414741036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 882780298319052808) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 1153018270220533808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 9445795923012080205892) (lf 13356032135)) (node (lf 106114751783081) (lf 123158724870216) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405666967695) (lf 8265006138411358617658) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 1152999578522861582) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013756563) (lf 983075) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7379535385880762466334) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 9371954907919625748556) (lf 2023647) (lf 2023647)) (node (lf 16443654356) (lf 8560118002699601379364) (lf 16443654356) (lf 16443654356))) (node (node (lf 30239724216359) (lf 131954818703432) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823350956079) (lf 7527172394363048755240) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564909264) (lf 116010288382000) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023841377) (lf 1153018270220419114) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 90068884532267570048622626) (lf 109962706092076) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503843527) (lf 7822284274044454305838) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 7231952413996934955016) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424565) (lf 882803388063383602) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1062950674377457720) (lf 1138821)) (node (lf 1433647) (lf 12482723892) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 954863182198259764) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 8560172030501967134728) (lf 7315742795) (lf 7315742795))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 133603213631667) (lf 14228095060) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595533) (lf 900825486644019264) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 9445534687845413175316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 92369916493864) (lf 1269899) (lf 1269899)) (node (lf 11511308765289750364200) (lf 7600977379558972555294) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 104576584825608356753915930) (lf 16107143288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643749955258445950943320) (lf 8781695104366632828964) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592313) (lf 131952670638120) (lf 4362592313) (lf 4362592313)) (node (lf 1990819) (lf 639585917903945736) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 1044942872669356074) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 1062957271447273532) (lf 2483101701)) (node (lf 61026049810447) (lf 116560447045686) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 116556286296116) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 738668407033200654) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 113810124955787) (lf 3408255) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412517) (lf 1080956280149180446) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 8560036937906308562980) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 122056462221454) (lf 10939727924) (lf 122056462221454) (lf 122056462221454)) (node (lf 12550815898) (lf 86869741076510) (lf 12550815898) (lf 12550815898)) (node (lf 6510321749) (lf 1004393987374891044) (lf 6510321749) (lf 6510321749)) (node (lf 68727732084845) (lf 801731997163995174) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57728185999369) (lf 112160789856286) (lf 57728185999369) (lf 57728185999369)) (node (lf 17181450424) (lf 8264961094718503436332) (lf 17181450424) (lf 17181450424)) (node (lf 15638241477) (lf 9445471630853560107016) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 8707691961886615994416) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1153055653616320572) (lf 1006706695)) (node (lf 35737416622125) (lf 109964048269376) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 9371783759039157452854) (lf 15906513101) (lf 15906513101)) (node (lf 1957999) (lf 9445561706144642564110) (lf 1957999) (lf 1957999))) (node (node (lf 5436219407) (lf 12886237248) (lf 5436219407) (lf 5436219407)) (node (lf 34638441930803) (lf 9371729702649489375262) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 1008916276016054344) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 7674638258362913259556) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88255274414894044227608610) (lf 900827140743299136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 95509714830349899919687724) (lf 6863008542915004121128) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1843423) (lf 116010422517802) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186097745982) (lf 8560226090190170095654) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447385737) (lf 113260972589096) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377215173) (lf 131952939040812) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 1152996279987814408) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 9002893910262034235440) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899020805) (lf 3342697) (lf 9445777915210640457808) (lf 4899020805)) (node (lf 132503030833321) (lf 139651399532616) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191291231262545068174) (lf 9371810782835944980538) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 9003074035555431710734) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801122309) (lf 1597564) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986675685277862) (lf 8264979101420431556638) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002143725928598) (lf 1080987069696442446) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 9445561718239270469668) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216705591) (lf 900812292772921384) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 1153044111965552688) (lf 876647) (lf 876647)) (node (lf 70927023611969) (lf 936849882931986474) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 864786794288775214) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757233557544) (lf 8781478916191355863048) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424567) (lf 1153019369732145202) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 9003056044246666379320) (lf 1138823)) (node (lf 61026184060971) (lf 13825065012) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107132035209) (lf 864793387331960884) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8781587002582412951560) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679499) (lf 3449251) (lf 1679499) (lf 1679499)) (node (lf 1089973376620322978) (lf 15033401440) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085556937) (lf 1080976073640476736) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363505) (lf 81368021696532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550660251) (lf 131954482970668) (lf 12550660251) (lf 12550660251)) (node (lf 105565532897448) (lf 927828392979054622) (lf 105565532897448) (lf 105565532897448)) (node (lf 1810587) (lf 1004392885984198664) (lf 1810587) (lf 1810587)) (node (lf 113643749955258445145505848) (lf 9003074047650059616292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31338833174537) (lf 10939760760) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362575929) (lf 1144006672785571880) (lf 4362575929) (lf 4362575929)) (node (lf 7315726437) (lf 666607515668217864) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 1062963868517138474) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 1044949469739221052) (lf 4630814725)) (node (lf 61027123585039) (lf 12214829110) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928820162629) (lf 123153356161076) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944442740780) (lf 747675607495917582) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 113811198697607) (lf 3539327) (lf 113811198697607) (lf 113811198697607)) (node (lf 64325524332597) (lf 7600833264370896437278) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 105561438748736) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 828752495148089380) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 794689) (lf 918841538581725238) (lf 794689) (lf 794689)) (node (lf 137451504287898) (lf 7084333443002902364200) (lf 137451504287898) (lf 137451504287898)) (node (lf 8389369941) (lf 1004399484933111844) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 8560118003799113007142) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402149) (lf 16107421726) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 837764096744439852) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 1044931877553012784) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1044949469739221054) (lf 9597689991)) (node (lf 4362477615) (lf 123158187999296) (lf 4362477615) (lf 4362477615)) (node (lf 15906611405) (lf 8265042165009354391606) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538450182190) (lf 1044913185855340558) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 663601) (lf 13826023502) (lf 663601) (lf 663601)) (node (lf 65424767508519) (lf 131951998959646) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777875) (lf 109959485259848) (lf 1777875) (lf 1777875)) (node (lf 68727597867061) (lf 6789203550022498926628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95119098552453) (lf 1008911880586788928) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356244535) (lf 7379562412976084877352) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 14160478250) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 828759092217905194) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 128105521160329) (lf 11275272232) (lf 128105521160329) (lf 128105521160329)) (node (lf 7822338331541218279556) (lf 7084369475098456277038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 7674638242969750470664) (lf 16040911015) (lf 16040911015)) (node (lf 3211569) (lf 8707908134668730171440) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368171745412) (lf 3309933) (lf 9445831971600308535400) (lf 92368171745412)) (node (lf 1080961229026328744) (lf 16107798604) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712209) (lf 1080980471284400186) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 6789140490831622602772) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295408787) (lf 1008895937332641822) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 7379562407478526738462) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901717) (lf 113258020143182) (lf 8120901717) (lf 8120901717)) (node (lf 7986798647) (lf 1044925280483246116) (lf 7986798647) (lf 7986798647))) (node (node (lf 100617059360903) (lf 1144026468625399884) (lf 100617059360903) (lf 100617059360903)) (node (lf 34638307647519) (lf 1080976072029863976) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 129756532932668) (lf 1925349) (lf 1925349)) (node (lf 70926620958785) (lf 4161241130) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 33538124898341) (lf 139649520484396) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 927837189072076846) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 882780298319200264) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277113) (lf 8560226096787239862322) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 936849882932019256) (lf 548869)) (node (lf 59927477755949) (lf 112161863598126) (lf 59927477755949) (lf 59927477755949)) (node (lf 128106595147973) (lf 9371954891426951331886) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461608) (lf 1098953083654209544) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 109962438189188) (lf 3260783) (lf 109962438189188) (lf 109962438189188)) (node (lf 32439284441139) (lf 123159127523406) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223439) (lf 131953878564922) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762365821102) (lf 81367887331348) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282159251) (lf 900812295390167080) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1080969474288910366) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564368585) (lf 116556555026516) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 1062939679261179940) (lf 16577781943) (lf 16577781943))) (node (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96114251527134608856891438) (lf 1080977171541508136) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1990887) (lf 140746079068220) (lf 1990887) (lf 1990887)) (node (lf 141304291786976) (lf 130849266171946) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1335435) (lf 3457353) (lf 127550328651836) (lf 1335435)) (node (lf 61027123601455) (lf 1015860) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262138234951729288) (lf 105561169854516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1126030764565946570) (lf 9445777875628221857800) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1015928) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080978823360118984) (lf 927847084408291392) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347153) (lf 1098959680723976212) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14765211796) (lf 95668451377198) (lf 14765211796) (lf 14765211796)) (node (lf 12886417576) (lf 9371900839435329765406) (lf 12886417576) (lf 12886417576)) (node (lf 2056403) (lf 950373879711924232) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 91263491981350) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128485) (lf 94568603549726) (lf 57727649128485) (lf 57727649128485)) (node (lf 70922862534705) (lf 131952938483756) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 6789140484234552836104) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 1099008059235991594) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1220741) (lf 3473751) (lf 1071984262045827132) (lf 1220741)) (node (lf 96768768655502) (lf 113262180548666) (lf 96768768655502) (lf 96768768655502)) (node (lf 12249124504285802504260) (lf 139654083887156) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 132507057627309) (lf 792711603903922190) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354310794) (lf 13087637548) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325524299813) (lf 7084333437505344225310) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 918844283200045128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1062939679261016100) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 107214598537270) (lf 1351843) (lf 1351843)) (node (lf 68723570860085) (lf 1080959579355201576) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832804045) (lf 116009617145894) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 936839987327369254) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 128105521160359) (lf 95668786282536) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 927836089292013612) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 792708304429465608) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 936845484885524528) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 8707800059272789360708) (lf 11208351879)) (node (lf 11215908654132681343016) (lf 112163608428616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100948774286038799349235726) (lf 100063880609846) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192090831) (lf 882783596854099982) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8264961087021922041886) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 1080987069562224716) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 828752495550857252) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1026913085091496068) (lf 107215269625920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356211743) (lf 864783495485456424) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976714764496) (lf 130856044576810) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 1044931877552914474) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 8560118009301034107016) (lf 100067101294636) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893181639) (lf 7379562416274619760686) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 7674647250169005228040) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277107) (lf 828760191998033970) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3211583) (lf 1098979471933276216) (lf 548883)) (node (lf 15906250925) (lf 11677925422) (lf 15906250925) (lf 15906250925)) (node (lf 119311039013061) (lf 1144009971320422446) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992018976014504) (lf 1044909887320473608) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2885902347) (lf 3359091) (lf 2885902347) (lf 2885902347)) (node (lf 92487031319406406334308386) (lf 123159530176596) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223433) (lf 7600959383852160712768) (lf 6510223433) (lf 6510223433)) (node (lf 141303419363565) (lf 6789203541226405904404) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3959676955) (lf 1008898686447255592) (lf 3959676955) (lf 3959676955)) (node (lf 66524816023593) (lf 1080973872335487006) (lf 66524816023593) (lf 66524816023593)) (node (lf 761883) (lf 123153624793184) (lf 761883) (lf 761883)) (node (lf 70926621122617) (lf 8707800041680603316260) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 26940786663461) (lf 123156242071648) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592317) (lf 1008898683830009896) (lf 4362592317) (lf 4362592317)) (node (lf 1925315) (lf 1153051261945249900) (lf 1925315) (lf 1925315)) (node (lf 141303352131776) (lf 127550328651818) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 140746078797884) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 109963377180726) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996939) (lf 131955086164020) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429645) (lf 9445831918823750402056) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834773) (lf 6862945487022662680606) (lf 33538661834773) (lf 33538661834773)) (node (lf 696403) (lf 1080987068756918336) (lf 696403) (lf 696403)) (node (lf 141303419314353) (lf 747687700915863588) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 86441664369572064459407374) (lf 113260637044788) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064487979) (lf 131951999516702) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 16846315707) (lf 792724798043455526) (lf 16846315707) (lf 16846315707))) (node (node (lf 31339370061833) (lf 102265185058846) (lf 31339370061833) (lf 31339370061833)) (node (lf 141300197695665) (lf 7527091331768779194412) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 8560027915313891016712) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 828759092486406192) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1099008059235991612) (lf 13221666949)) (node (lf 1071953480082833550) (lf 12483231802) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906480331) (lf 7084387493895012302902) (lf 15906480331) (lf 15906480331)) (node (lf 1080994218401956012) (lf 828740400922951694) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5435940873) (lf 12215148598) (lf 5435940873) (lf 5435940873)) (node (lf 93091568025198314593337364) (lf 1080959578684112926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729159) (lf 9371873840927309676616) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 6789194542823244169252) (lf 16846315699) (lf 16846315699))) (node (node (lf 29140078370853) (lf 131954483085370) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311917) (lf 131952670048296) (lf 68723839311917) (lf 68723839311917)) (node (lf 778319) (lf 1044957720237375526) (lf 778319) (lf 778319)) (node (lf 69826975227967) (lf 1098969576328626214) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 128104984289445) (lf 105564391079976) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681115943859833552900) (lf 1008900882584829996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 936823494652805128) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7674728336952530599984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 9445804930211334963268) (lf 7305658333200028598407)) (node (lf 132503030849705) (lf 16107765832) (lf 132503030849705) (lf 132503030849705)) (node (lf 131405532717199) (lf 1080969476167958586) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 8707800029585975410702) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1335416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7527109338470707314718) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 131955086524492) (lf 2023623) (lf 2023623)) (node (lf 134706416615636) (lf 8707691955289546227748) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88858040197222780681601030) (lf 1144024269602144328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956063) (lf 7600959370658021179432) (lf 69823350956063) (lf 69823350956063)) (node (lf 843877) (lf 122607358148656) (lf 843877) (lf 843877)) (node (lf 70927023841345) (lf 97860561813546) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 90068884478223274941366282) (lf 112161729380396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893165191) (lf 8265006131814288850990) (lf 13893165191) (lf 13893165191)) (node (lf 13282128667113555558440) (lf 7674674271766769500168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522869) (lf 1044932977064640562) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1098979471933292600) (lf 1204357)) (node (lf 26941189349415) (lf 12885426228) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1008906378532012084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8707745983091911983112) (lf 7315742763) (lf 7315742763))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 133602945163411) (lf 139652204838996) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573321) (lf 900825486912454720) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 828743699323617300) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1532059) (lf 107213659013160) (lf 1532059) (lf 1532059)) (node (lf 11511308769138242404392) (lf 1080976071358775326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1810643) (lf 139654083887224) (lf 1810643) (lf 1810643)) (node (lf 113643749955258445950943288) (lf 9003056033251550101540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31339370061863) (lf 16107724920) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592305) (lf 1144046258022760488) (lf 4362592305) (lf 4362592305)) (node (lf 1597603) (lf 7674485120582419595272) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 1062957271447273514) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 1071964470836232252) (lf 4630585349)) (node (lf 34637770711055) (lf 123157516910646) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 116556554731572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429720636300764741676) (lf 738668408241160206) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113811198697611) (lf 3441023) (lf 113811198697611) (lf 113811198697611)) (node (lf 64324987412501) (lf 9371702681051725103134) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 131954281218112) (lf 1990867) (lf 1990867)) (node (lf 9445818464107210014896) (lf 8707610890496253411364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 999886538786652302) (lf 13087211572) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16778748082) (lf 774711498374479912) (lf 16778748082) (lf 16778748082)) (node (lf 6510321741) (lf 116009482928164) (lf 6510321741) (lf 6510321741)) (node (lf 70926889558125) (lf 801731997298212902) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 97318121824421) (lf 113260301500446) (lf 97318121824421) (lf 97318121824421)) (node (lf 17181450416) (lf 819749698234925100) (lf 17181450416) (lf 17181450416)) (node (lf 15638241445) (lf 6494001586253917896712) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 96761184485424) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 936856480001851454) (lf 2617319431)) (node (lf 3288719405) (lf 112163071557696) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 78069486813198) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 401417) (lf 13087801408) (lf 401417) (lf 401417)) (node (lf 31339772796967) (lf 927828389891833886) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 9371954905720602493000) (lf 581655) (lf 581655)) (node (lf 66528306159669) (lf 8560081973902582349860) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88255274378863047984037892) (lf 918841539252813888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11658900736126696767532) (lf 9371765736944066543656) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1827023) (lf 116010825220138) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 8781695105466144456742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101716705222793) (lf 116559507521576) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111478853765) (lf 1144046258291195948) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 6789194527430081380360) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 8560226095687728234544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899282953) (lf 3178861) (lf 9445831958406169002064) (lf 4899282953)) (node (lf 132504104607917) (lf 113263388508236) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092566125297806) (lf 900822188377571386) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 9445831922122285285390) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1243022085866012676) (lf 17046986878) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1107986675685277846) (lf 1080966175753977886) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 1008919574282502222) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 90164114718756) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811120685952352403462) (lf 131955087138892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576082975) (lf 9371846801737359360040) (lf 34638576082975) (lf 34638576082975)) (node (lf 942183) (lf 116012436029500) (lf 942183) (lf 942183)) (node (lf 70926889590881) (lf 1044936275599491114) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 26941055131685) (lf 16107536428) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 9371810776238875213870) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 9002839845076273135624) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506487) (lf 1062947375842574386) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 9445777902016500924472) (lf 1204359)) (node (lf 34637904994343) (lf 14227767348) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906121) (lf 954865381221548084) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846266603) (lf 9002947931467330224136) (lf 16846266603) (lf 16846266603))) (node (node (lf 1417349) (lf 3473785) (lf 1417349) (lf 1417349)) (node (lf 1089971177395601554) (lf 139653010145376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178579145) (lf 918839885153534016) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 882786895388966932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550627475) (lf 95668450787374) (lf 12550627475) (lf 12550627475)) (node (lf 105565532897448) (lf 9371873817837565493278) (lf 105565532897448) (lf 105565532897448)) (node (lf 1827019) (lf 116007603879944) (lf 1827019) (lf 1827019)) (node (lf 113643749955257345633878072) (lf 9445795905419894161444) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57728185999399) (lf 13087244408) (lf 57728185999399) (lf 57728185999399)) (node (lf 70922862567481) (lf 783720896652492844) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 1153035862406725674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3490133) (lf 1062963868517138492) (lf 1122437)) (node (lf 97318524477583) (lf 139650191573046) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 123153624596532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 78069352448014) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113811198828687) (lf 10940039198) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638464533) (lf 1080958479172468766) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1144019866925072448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 90163980353572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 303139) (lf 954870335600754742) (lf 303139) (lf 303139)) (node (lf 137451504287898) (lf 7379481348182792060968) (lf 137451504287898) (lf 137451504287898)) (node (lf 8389369933) (lf 116009483075620) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658419804) (lf 8707691956389057855526) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716705222823) (lf 10604183582) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1062946276330930224) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 1062963868517138494) (lf 10134560903)) (node (lf 35737416605737) (lf 16107700288) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898132676) (lf 8265096208204882935862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 1062927584633257998) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1225023082331226120) (lf 14228676692) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638307680295) (lf 86869472083998) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 1144024264971616328) (lf 1777863) (lf 1777863)) (node (lf 66528305913909) (lf 801730897652367396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 7527136365566029725736) (lf 35738356244527) (lf 35738356244527)) (node (lf 8657838161) (lf 116011630624810) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106334) (lf 96761050169386) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8560118009301034123428) (lf 11275305000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 8264961095818015064110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 8560081958509419560968) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 9003056039848619868208) (lf 3244337) (lf 3244337)))) (node (node (node (lf 109960357789828) (lf 3342701) (lf 9445831973799331790956) (lf 109960357789828)) (node (lf 1080969475564880044) (lf 13691191372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535523156041) (lf 1080987068354265146) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773255855) (lf 738671706776043540) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295408773) (lf 1008913529518686238) (lf 14295408773) (lf 14295408773)) (node (lf 31339772813353) (lf 7527136360068471586846) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 1008922873085821012) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 1062939679261163556) (lf 17114783987) (lf 17114783987))) (node (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216672815) (lf 918826691014000680) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990885) (lf 129757338239036) (lf 1990885) (lf 1990885)) (node (lf 141304358904033) (lf 107756703416362) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 59926403964965) (lf 11677368366) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 9371873826633658515502) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388457) (lf 936823494652952584) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 9003074055346641010738) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p32123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b0489a47938c2e43f20b4c7ad1bde03e48658dbd1b9e050c006818d1c1a0b640b887c50f261f440b4911d065a37fa8afc5b7220945760a187c30f9e05cc00481ee8f5b37bc6de87ad001a05a46de80f92196373c0a1818d22ba00240b787c50f2637fc3e8912b2239457600685751bde03e48658dcf028644940c68ddd03de1f3c3c887db1c1a0e4c1334169809203e4006814703ca16dc0b4515b8fa61e5c06451358d8644d28acc6191c39089e1138266a2af1b2c70f51559bfe0e341335153912a21ea8a8c1f52209453e25d84bd1c2645361df914788b60f8a843c3bd0b5612f41e74457828e421a225c457089614c2006c0490019224e45187e28f3b0cb41a946e78dce03ec3ce8892985b1b9c21c914682cf051c2db8166801b37fc8708e1f001a051c87281670b6e16f470c84251c361cf45a98c2d0bd231225a8c71116a1452e0a38166a2931f3c3c8880706a5451e25d84bd07c6384a8a2c3bf07c5450e4448890a283019c0c3513f8bb63862871c5c102c7051c0b150d9828e438a2d2c14721b100362d2800d227b373c89dcdff22570cb4706487f81d243ca3cfc79f10fd447e45187c28b4b050c6e74161828e0582006c147001a16940b0c1f502c1169600681470b4a16f40b3804d1bfe367c16482af1c3e2ea46f345a5801a438470f91131b9e386c2d280f91bfe1cf484d887722561e443e7911ca1cb051c02885c302cd43860a385c10092059a404c5d50c0d00364048de721c244f489281d31c3206e46de85cf21ca20246f3818d1b9e447c88e82890fa21e4c3e28173001a44fc70d859d227544fe108913d809220246f3814702d2170470f82b11bfd1e5e3cb87c6a27744dc30b87d9227315e43cf8868a24b03e46ee814703ea44946e750e59012379c07c90cb037243866f782a51bfd202607c8ddd028e43946cf804d21c205a42de85c11c36387c89691392256202289cc2071bfd20260c682670fba1e4c4048dff0e7a0d5a89bc61703d944b607c8ddd1bfe0e3470650e1a1ca367c074804d031a03e40a38dcf21c244b46f781b903a6447c6de90cb1c320b4c88e85cf21061f442c9872f0f261f140b98053005e048419d51358dd6387a899c6492263187c3108530a25b373c07c912b223a1f3c3c887db225a37fa897c7891c4144b60fa818d01f237741cd8266a23b07d488e512b9b9e44a68948ddca1c343946cf80e9028e43cc14d8e1f05a6447c8708deea2530864706511f9b9e07d40c680f9223d449e13391218f86228c3ed50e5a2424394882512583f643f670d804921f9448e0a385c10d9605a400b829ea243057c6ff82c921e1447e0dc81d31b7a432c70c85cf02e21f143c987d1223b07b4888c6170422386a878ce1f17531b2c37540f9828e082c8788def1752367c07c82c32221446e3e29119914a1f4207cc0f9222f06dc88ac20b2227051c0b0c04902c1444670f85c12205443e072828ca21b08ac6e7510b8d52192a884c5c12209441e0a3816881f303e470f85c1041644160a39103809205a207ccdbd01f2082c8788def0f5b0b6470647a9877e01442e183de8f330efc02885c307c103e66de80f9039e38642e7820b21e237bc388859f031a1ea43fe879910e217b23d4c3151bdd03e65d48d9f041643c46f790ed1c2616ac01d84bd2206386438885cf033e03e4215c7c30f2221ac2f640f99bde067c2e781411b3e10ac00585ed10da1e4c3d480f88f3b1e743d65103841644060a385b702c543fe45187ce9753082c0a3804d1752386c87ec5bd02d12ea6026820b21e237bc0a381690b82387c6e790e11c3e37fc39e8201175143ee27182f8a1f3141c87bc549099543d644a881ca1e71b2c15050f18092072c877c14702c143b60a380510b860592875c87b21d322543dd50e78b5200e40ad50e58b82387c1648dfea1c7170436582a1002e05a2870c2bd1bfd437e3cb88650af1437631b90db8f9e228c43b50d985360a7400b857f02d1194e2a085050acd193e327857d0ca503260a18059045a05ca063c0c7003a032267dcb2f015a33ea868cdad1bfe0b146cf4ccda1a233142418ccca1af0c3c18289caa1ab1dac3bc8cbaa1a7052c089811705414346245848519c5433638690cca19f015c2e78172a19b1cdc68a4b0f88da031a307c60f161d227e44f8827911a209a865cdbd1bba432610b8dce8c1f2ad42f48b2e8c1b183c2bd860ca18f1acc14050c58aaa12cc28284f4a187066c0c78daea1831554249843108e9428e2ab90a2a17f050409f81431d5d42f620a840709e942ee19e90b98e621cbc2cc50b7823600ba215c5cf02e9109621584df084942d61df84c50b7e0f8a859c1470b8605a2857c215015642ba858c6250c4614c2857c9a9015e26da856c113022a00ba855c8570beb22ac41c45f38bea15bc2f950a99156215a220c42d0881429e21a847aa14b155c1f38431092211d2851c3e708f142861f38555092e11d284fc72d0ec542762aa849d0a861592344c43108bd1a1e6db8dd7033e377a19bc6890b0a1a1a19ac3370a5e0cd284dc6170c6942662e486190cbd425e33b867901894256122818aa12704740985091850e0b8a847d08f027a04e4595508f961204ec658508d822204c2845ca6114760bf45125089812a025c2985087809a05a2842c14304660cb40f6508381d20a7a840c13f02ad) (ReplayFast.packedGroup 6 0x1bbc303860d0986176421150f1853a0b9c6de8031052a1f1c6ff800d1b5a082470682d3065204fc6948dcf229e1f3c4518807022e0cec396838f06a60d5c163873b1c3e38843c586530dd9349e02380a50126365c1c7812d07090d6e8788e18853b00346d68d271c360a741048dfe853b349c70d800d1b5a0d6c8b88e1f0b5a00c4194813f1bfe45b439e829d1a4e386c6e7861706b645c470f8dff0e7a45b40068dad0b5a00c4194813f000607c43e987cf112a228c3dd880702aa0d540c68389063d459e87f87b69a4f00c48b381171a4d45c60a586cb053d459e1ad814b0d9e0a7a693cd271a522e7c8b3481f90a6207a8b3c0ed041e459a8b6c14b001a36b41639157053d45a688f87b682d300346d685a3027e05a21acc14b0afe0a7a14ec15b0f762254405835882d3056c0ab81690539459e1ad814b053e43ce2bf858d0ca10d6e8b2835aa1a300348b08dac973f113c22e85308dcb0fa4214435b81d2003486880ed06420c8c0df826d04e638346de910d173d0a760ca8dbc824b16e43754031a2ca03b40068dad00620e241d78e0d1bfe38840928e1903b20a7417482eb05ce36f488e8e1f058e0d6a1f1c5b30dd50d6e0068dad027e349c69485ad0e720d6c4058807112a228c3dd888102b645b401e860d217a384a14ecdff029600346d6829d05361b0436580e101d2387c6cf90d10b5a1ce401c83e30dcd04960768031075e38846ff916502960034092829d05361b2c0748e1f1b3e434438686e4824b00346d685a31bfe38348b282d305ce36f40ca81250f6e228c8794125801a36b409f8155024a055a879c00d1b5a04fc3e187cf229e373a018d165001a36b409f832105a60b9c7068dbd006204948798e190b46173c0ca815722ce1eda879c0ed21e307641934125829600346d680391b3e03a48798dff058e387a018c32105ce36f470682eb05d20b4c8b280ed029600346d6813f1a4e34a487882a121e615fc2c986cf1c3e16b48b4815b02aa00c401e8039032a384c6cf8e19217a049409183df22df11342985169801a36b409f87b711461f0c8b487b7114622042c3857f03b2181c8b6c6990d4a1abc70e8e1b1c421744309823922d71d3432e50f186420b9c6de8e0d05d60ba41699165001a36b409f8017005a038407482971b3e00e48b58e1f22da1bc425d80fb0f5622243de90f102b545b60068dad027e166c2d9815b1c321edc2e7819522cf228c3e19166a2d700346d68039027e16b40ad87b70f7a228c44487c30f5603ec25d84bd1c2645ac2da9168a2d700346d6813f1a4e34a41f090bd22d338642e7819522cf44340b85165801a36b46e781fd1bfd45860fe8dcea29f08ac19681ed03d615d4004817687c7373c25e8e13001a36b409f85ad0072056c3dd8895101621ec1f185bb1c361cf4895835887c712f470984bb005a005c0068dad0b5a0f8c8a784391c361cf430b863a91230fac01746e58d8216342bf800d1b5a04fc2d6803902b61ef444488910dc61b9439c873d097a388470d8e130d52116c3245125877a12f41e640ed9bba00346d680ed031e36f40c682e7064543260a5801f053d421630c908481db377407682e7219200346d68e0d1bfe080c892838d0895432610a814b2192062c0338d970436373a864c5dd1c3a08746e740ed9bba36f48648ddd01da228c3db8dff224b00346d6813f040630b470f86cb224a386c2d4815502ae434401e8e13228f16fc26286eea24b052c3659125001a36b409f8d271a5216e4896815302ae43442d785a32106384c70c82eb077e013c26290bd07c144b62dc800d1b5a00c401e80391c26367c1df84c5228d30b609f85ad058e0552076cdbd1bba30b407651298c2618d2616c7c3001a36b409f82d3225205bc2b78e0d000245940ab87b9114a1f748aa40ed9bba052c0068dad01da0a7c3658e1f22c600346d685ad027e38346ff838d058e0554225c7b9114a1f7413340ed9bba052c0068dad027e005c01680e101da03a46cf8039225a458414e857f0d821b3c3658e1f0b5a0b2c0ac87bb0f7a2254444887b0f5622448b28dff001a36b416585ad0896386c39e8c2d0c75112e0068dad059600e46938d2901f612ec25e8e1308960f8a8b2c00d22c636b28b0c00d1b5a45848b1c2031bfd4586194800d1b5a367c01c813f1c1a37fc868838d22ba054a896c00d1b5a1f3c3e18dbd027e15d40b98009225945763dd913b912a44d64058352a25b37740068dad027e373c0fb913b03d544a60068dad027e0b4c1738dbd031e05c2892c2e901d60a7a88ec5b31751444628384f4a1e300346d6859b0b5a43c2881c5db029200346d6813f02b6054c2cd85a90b5a16bc0c68e1b1c3e384c36583bf0b32190430350b59c261314379479380da06223c8c04f216905a60a4800d1b5a37fc86882ad058e379c70f82e701f31b2c841400d81f23774006818d224a373c0a18169037237bc3c991031bfe0e6c706832d0f224472881cdcf01f244a2865c09301811e4e6e781470f26432c6ff50fd8fbe21be44a886e82431874325411f8242047c01750cb81f237740068169037237bc1cd8dcf028644940c68e0d04320cb40f687918f9e1e443ed826682d300340c691251b9e36f407c90cb02d2074c70c85cf21fa45743c887db1bba44b413350fd9b9e185c70d85bd028e440c8888dce8f5b)) (q (ReplayFast.packedGroup 6 0x8fc2258e1d1b2e022c0f987d3112a1eec3f2886505220014007815b0af207fc2e48e1b10fe38620a8cdcf0062379c0038e1f0d8600346d682b51c1a085409f82df051e1f9c44487c90faa05446cb82431c3a18642e8835682a3022c02c916d03e5001e0f580071c1a08540188de7001a36b46e783310c22365c11f8dbd0f3a0b7c3e9889502a11e7670680311bce0cc410a91731bfd05462b9856f027e1f1c3f2817102a20a3a308c611001a36b40f580070b4638642d48e1b014e21fc128461183d6001c2b78e0d042a00c46f3800d1b5a04fc12082431b9e36f46cb833105be01640458177223607ca0f5ce0d042a00c46f3800d1b5a04fc3088575089636f416f88691c3a090c3ce8dcf1b2e386c1988059011616e434981770f8a22943e881eb03ea192a434c6191b9d112e12091591b9d001e70680311bce001c2e3844b05a60b7c16a8dbd1bde09040df8e1d0b9238642d9860704e20c7a225c5c71c1a08540188de7001a36b409f844b1c3a09041218dcf1b7a365c19885cf00b2022c70c81f30b661a643e988950f8e05bc0c68606889715dc70682150062379c0068dad027e17446de823f1b9e365c198808b03e61f4c44a87e50f9e0a3a003ce0d042a00c46f3800d1b5a112c70d800710d2204c3ec8aba8f3b383410a80311bce00346d6813f0482090c6e78dbd1b2e1e7416f80590fa61e5c0bb4abb8f3a373a405c32b1bfd1f3e1568dfe8f3b04fc19881ff226d07b62c386ea800f00346d6813f1bfe07b4003803d007215e47098d9f0d82451a0f6c00d03da36b2225d12d001a36b46ff81eda2c200c46f3800d1b5a0ab4706832b042a04fc0ad87b711461f3c0f68dce87271634375435782ee00240f9435385a60c7a07cc5ad1c3e166c2d790b4806338340188def01f237741c983530f3a00346d681a31b9e07dc10c835686a700c46f7800d1b5a03e46ee83291c1a0e4c6ff82b9040645741a940ed85b217440764357889600c46f7800d1b5a03e46ee81a321790d4e0188def001a36b407c8ddd03460ae440340f9a2ca00c46f7800d1b5a425c84280f9174a0e241948e0d06ae00c46f7814b001a36b469481171bfe0d4c40588950f7642f40c881ab1b7a38641788c2d1b2e04dc0968aba81f32e948428b37031a0e2419480f9217a1eec44a91351bfd03e60188def0296003407c8dac966f2e941ab90d1006237bc0a5800d1b5a03e459b50d1806237bc0a5800d1b5a06440d58dbd1c32176c0c2818904e2007c14f857f0c0d42f64038dfe81f30afc16080f91b3d2e960068dad1c1a0d5c0188def072a2e9484bc2b91bfd421670683571b9e37fc868832d13d121fe35285b10bb6070c303479d806237bc0068dad057e0b046cf8e1f070f052c43f435b8c3208d404581ee86af0e1c6de835700ce08fc1ad8dcf03ea00c46f7800d1b5a37fc15c88070f7622544058e0d07161e72616c23f0bb6070c8a0435b806237bc0a5800d1b5a06340d5913f030d0d5e6e78d9706ae08c470643579b9e022c0188def001a36b46ff82b906ae0d6a403c00d1b5a04fc616435b83ea00346d6813f1c1a0cb40f587d3112a1eec0aa85a9041e386a1abc0311bde00346d68dff05720e1c6de835b1b9e07d40a5813f035638642ed8e0d07160cb40f587d30f9e225445187bb100e0d5c1aa803d041e384c70d83bf0b6a1cf48ab8598870f373c01883871bdd349e02c822d027e349c0b9856f0aea05548b384c29a4f04fc3e187c5114622943db87d102aa15c42614387801a36b40c881f5070d30b60aa8c2d02a616a470f912d1c35203e060806509e903e607c8e1e901b222440644cb81d20a6e0a5829a8987022c11681ee86b707d46e7835b1b7a00c46f7800d1b5a06441c3c13f041e386c2d48dff057205543db88a30f861f3c70682d9229d0d6e0188def001a36b46ff82b9041e386c2d486111b9e07d409f835b02b6000c706838b065a45240f8435b9bfe07d43db88a30f9e0d6c3dd889510161edc45187cf006237bc0068dad1bfe0ae41078e1b0b0a07d40a580890116365c033823f030e09cc13a8e0d0716421419683551c3a1cec84b912e86b718440068dad027e44ac0f8435783ea00c46f7800d1b5a04fc0ad81530b46064470c91031b790a762a084ca82d342f430240ed827e064411c8170806303b40b4835b22ca0a7401883af1c420e246ff82e71b7a0b4c1948dcf1c1a00346d6813f22ea228c403820f1c361cec1ab435ba2ca0a7401880ed02d20ebc71083891bfe0b9c6de8e0d05a60ca48868dcf13c645cc3e888a5101e0e141c3812d0e9a365c1218e1c82d30a741738dbd1c1a0b4c076835b1b9e00346d68d9f007237fc09f81fd22ea228c3db816886b703b4878820f1bfe00346d68dcf03fa03b401890f10986384c6e7829d05ce36f4706910d1bfe0b4c194800d1b5a04fc8ba88a30f6e349c0b4c16906b5349e0068dad027e000c0f587d108b622944078d26898743c46ff829d05ce36f47068031052a0b4c076800d1b5a04fc1e285af007a373c0fe84c30f6e228c8bac7c30f9e453a261cdff001a36b409f815b02ae05a4163818d1c32387c35285b1098545ce0068dad03fa04fc84281eb1c3a022c1218d96a1e343c470d516d8aea05da878cdff001a36b4104829d05ce36f47068031065204fc87888950fa6373c11591368987) (ReplayFast.packedGroup 6 0x51488748678342433a42ec143226d205e09f90e682df05040b7454f82924252147c145051d0a360a2828c82e705040b94177828205da0b8c14102e107be0a181ee83e3050c0f841f3828607ca1e5c3bd07950f361de83cc87930ef41e443cf877a0f3a0aac13f02a9056e09f815a88cf153c23344c1895e130225fc4af097d15862a685608ea715443a9412f8aa604ba3aac5510ea91d462a887508eaf15443ab446b8a9e11aa234c54f08d111962a7846482b304fc0ac4153827e054a3f7c8170fdd212e42e884a8f2b21743ca4011912a0042426c8a51099206e452881a8f7322943dc4863914a21e2415c88d1055211644e884490c3227444d47ed913a1fb2423c8ab108d20a645588288fd722ac3f546c591661b12424c8b310911ffe45987fe9027204c4454853902621d2410c81310411e8e42987a29023222440847fd91121ff23d5c8890f5515e6451857890a3228c44046c5911e1b122bcc8610af1213e4338578909b218c2bc4515909e1452425c8510a2921264258514908f213428a44db908e136a422c84509b51e5642484da80231e5400851918b9e05d60a0817487a3141c2a383d08237156c08d4571896615c2843c03b210d0d6e0a1835aa28305248a0509f8ab2427a853c557214d0f6e1df83da87c30efc1f046d1896e1b42077c4b901dd05960a38164831305240c4418b8292062a2b5c5550ad5159e2aa85668acb15542b241878292061a0c2c1490309060e0a48182899b12cc26644c98966132221bc3c3086d0f761df83dc87bf0efc1ef44758aae11d22b6c5550ad911de2ab847688e7155c23944798aae11e223dc55708f51d9e2ac87668ebf15643af47638ab21d8a6d6c00d1b590a860a582a08547052c151429f82960a7a841c14b210504d62ad81348263156c09847618ab21d823b2c5590ec9454e2849152985b0524616509d8a1242728c7c5450ad315542848568a31b15142aa85090946159a8c5c10b026f156c09b508d8ab642328c4c51b024d461e00f8100a30b0474099c55b0265460e8818718a26b156489a5181807e01f28bfc5870c0d459629c87230dea45928bec5d70c1545ee16182cb1dc945b620684f4a2a715548b6481da2a620728bcc8af105b21744165177907e22ba8bac5b70c1145ce0b68f50a2db150c24e8566a2cb14043bb9164a2cf150c249845ea2cb22a43a14825913a20928b1c655049122c6459855111621d4a8b0c7270aa20dd437d8752a2bb0c1c37b871c8063156c0184de78aaa15a23cdc01110a61e6a07cc55901f136d60da8db49b870f9c6f3483f90ba20fa3d3c8170f4d36ce7128db3032a370a417c8b3105d0f4625983d0880717a4281807707ca121420146879e6606d434351598932428a454c71905eb0bd44545157a2761c628aac6730f1d0bd6455889885e70bcc27982f4a29f1c9436e9149868e1d0a8a3c7810769135626a8714a27f12bc36d84c08f8f156c3e3513d88da031a89dc5f5113144d6085908ca25f0c2c896c6df0e3143e625990f8a2570b8c3f9c3330fe620064558800a23712bc1e384be8fcf1c8c3f347f191661fc233cc67921ed4436049802ea207202c44b48439166210c26d50f78dfe1c0c2cc50f18ab2367c2798760a1a312cc87b50bd8aaa128c2848564a16b22e441ac88d106942a636e8718a1231bdc1809090a12f42e419d5093822220e2842c4b70a6139a62ed86089c3f02cc01744d589aa100a70ec55b2125384e27684f321250a76259829c9bdf0b1c77147f5913a1fd26f3c67108e536f62ac87610a5e04c26cfc559211934a639587290b312e9611a8fc0898f1564396876687a30f442634b378b62192a55dc4b3098d216e42e885a910f15643398764810f0fac27a4085810a004c04348698cf219f42cc48658e4a0d0c3a148398ab6042c09847f9902e1fe2329c34d0ca51ed63da883890772154405c8b31161201e2a886fb06d21d4a3fdc11d0ab6424c19c810502160a7a3f3c5510df60e043a947e587ce10a23f1c8ab11511f5614382ce8fa320e445588228f9f227441d47c78216424a3e1c5510e461dbc32987530f7722a43dac8ab11691eb685488a88f3b21743da479390b6217445046538ede184639187428ae71554329411b823604c20abc03d02ad15c628385490991112e21a90a086af086c73442918bc2177c27a40f98e5a00c63828760800f05242f08792800b00346d680071bba458c22580071bba00346d680051c32069c85e87b9114a1f74706821522a90016225800d1b5a04fc3ce80050b3616d40ad803d1c250016225879d227a0d5c6cf85710062379c0068dad027e15cc148800501f2056a2b9c0310f5a379a2b8c0071bba112c7068dff071a44f489d87e486af112c3ce83571b7a18446f781c70bb644f470682150062379c0068dad027e00e407290e702b6386c2b785710ae60a443f388890c0e221c350868d1c4245ac70e479d889638340038ddd1bfe0e3489e915c8c2338340038ddd1bfe0e3422580311bce00346d682d50346201c3dc88a50ff60c42225c0311bce00343e78dac86af001c6ee800d1b5a063c0188de71c1a0b7c89e8215027e42f43db88a30f861f8c0b7800b051907ae2ed81518b62181a007c5b30c0d001e70680311bce202c0188de7000e387c361800d1b5a16b415a8215027e373c0a88dbd0482))) (q (q (ReplayFast.packedGroup 6 0x3c41db8279186614f436d84c1106e20bc50c8a1d13fe42bc3794c35917a1e0c60fc26d076d306e45e87830a8a379c270856b147e461c930876508da030a60cc6f72471305663d828718bd304e18d8a3b248a293c609828714491d16318874498272a9c376831b248a132c51f8a2515261b847fc8373137d28fe45e92311b3d22f6922831b147e2a9c26588bd144928fe92280f106360bec6098c15186a30643b58c1f183628fa60fc76b152d306e2a287691bce13dc29e9241098221043f787d5243d306618d92450dda304c60a8c350a8a1da46f3850909963fec551804f245a0f7260ac31b248a0bec60a8a951872289a60ad24501e20c6c17d8c1b0dea48e460a8a35143e1b743f44c178dba489260ac2fb01e21bd491c92451491304e18d924501e20bec6289273182a304c37b8c17183648dc9228c1f0dba48ca60bcc5118261bdc54a8c23191a471c6414c15863603c4922927305f6314460a8a95182e30fc68986df0e4e48ea60bc5351831305618d80f1248a49cc62882fb18361bd460b8539249248d460a91658dba0d1c8b2523585f603c418d924524e6314460d86f5182e14e492492330dba287a60bc6f5182e458445b88610e321b7436d8c30982f305c91a8c5ea4e749cc54e8771155549ce3b58777153d49c67b58f6d0e1a3d9a937c1f7040a080c7c2526d83fa07fc7df51878026461a935c04d24d317048835267a4ce0e0c1bc8ae2a4cf2b0c1bd8bdaa4cb49941ba8381158949961be837106fe2bea930c015004a0402609cc550dea304a60bcc5f0dbe305a628c50124c1304e6098c5318a231548e3c6df238d20ee41d8560a4c7040c4df526189fa2a3a92fc419081213d292ec5d90bae13d292dc5350981471e3b891c6a4b3050c0fb8156a44307f41018f6c9bdf488492c8def1fe9496615882b51e094886790922120a922c64588560a4af16f41089106a38f14d48e35177a2ee1842672c53d0a7e339292ac6dd23071c8c8c187529833306437b924e983313f460c8c6b0dbe1bd48e3525390b61582928c7190f271e4c2b0524fa38e4924926c6df144d492e37a86f7147d492636d91c6a48f26fc09d8a9a8d9b1b348415245808e0404921c0e9066949063b58a289c930d44318904e9b37392406b8d9aa47f0f1c8f5523d893615aa910c2ad200122f63768a930dc248823fcc7f9117948ee27e86f50e32225c40587531872308c1ba8c18a47313f491bc6db246b14f48e35233943e03c417d87e9149148c6082922f808e04023f4c7d522c2202c3f44c1b952e13f436d853d238e130437b87cf18363154456914e9ff71da454a8a271556294451e8771050e2a745518ffb0ad642f42508a73078e2a02916c4a10ad548ae1ba90908fab0d1c3ea5221a442289261ad227186a48a636d8a26a44f1b7c36e8a948e370fd438d4c39947a2a9c5558a510dee13f436f8c38a443488452752259152453a911c0d71fc948865548a3b06ea0a1c7fc521f94a61dac5274c39a306458261acc3518721dac61b521d87ce1264214521b89be1592903d207084148663cf8636916322c442a52178db61c6290ac01500fd484e05f847aa4231aac2b2520f893619d435e520d8cea482e24a8476a41301848c04bbf891a123c5df5207808a4512902c3c30a61480e18d827907654806339909ea3ff19c423951fd89e604da8fdcd290ebd47e637a8718a2931c948a451f784821a128fac54b0a6147ce6948760a3e3056c33dc8210f8119de33d86770b3147be2dd83de8e371bdc180871aa3db15146f351a3815a468a415c4bf1056111a8f5c53b088220ac25f48bb905a22ea8f4c4bf227744ec38a51e78e4a21228f2c845116d478e2df83daa3c31b2437551df86021c628eec4ef0851476e1f38472a3b3012c1ee51d7809647562df83e0914b0f9445251d3816602e4017454f80ce153a8aec5e922b947462a590ad024d1a2624a868889ab01dc2f484d4a2d71bec8b551cf8b8645128e6c517024d193630e864ca39701840ef51c989de11ea8d4c57b2351471e8ab84c0a38b012c1ef51c38d9e420a8e0d1770e7d119623290b50ea146fe04980a4a34b13cc098484f8932469230ac615109d144e22285130e7d46f63828766a377017403f51b98e5a1d82043c065010d136626c8718a36f117c02583e0a36b422405248958a0a22528d9c599236310cc3338472a35f18dc431886ca33f1bd439188450f2a22dc45688a1233d46b639186f50ea146ae020807ea353161c37447d18fa212fa8d3c03f014a007403f446fa16211bc21b51a587ce11d28d1c3e508cd46862f6884d10d904362dc864a820f0434083519f8ea21c5439f8655233b179431486b8a3371c8c39f5199a15612fa8cbd0b508c910fe21f882b905620f28cac7f121211d5623490b50ea9464e082802ea2f71bd48b5c7230ea544de2718134a25316fc1ef510f886211ca379c3e508d11bb6379857f0dd9439e2a28566a19f168c84050c38a6a1ddc36d856121561302859c10501dd42564218836909f1e6c4274dc38e4e1d4a587c7050ec122ce2da83de915705e417c48a5885a1192451c041008a132244ec10d1137018c27a48958a821592083c107005d223e2e4916a911b0124859488b859245ea444c4991b85055e2d781569103167489444c38282130a43cc199218521d61218b0e828b) (ReplayFast.packedGroup 6 0x1b7c51586f70e32225c44c880b0fc61bf446988d114a229343c08a5324aa1f9c308837f135e0d44500811113d202cc09946fd8a6a1da437b8c170dfa1e045514a2b8ed228ac51e8c47182d28d609d89ae81d702e404680eb0eee2a8c402c279076d1fc684684f3110d03ae18d80b9011a0b3462887fb16421bb436f80eb0dee28d451540eb8a6a1b7c18d82fb0e32225c3f88c7b147a28c440280eb200131ee17d8c1718f60edc13989e8991b03747f24c7b8eee0d4482a4c5f8a3630d2623d24b0f0228e261cc48d136930d608b833a982b1dc43bb8aaa8dfb492c37e4a978b1a1bba51ac6ed147a1ddc1a390548ff345843fc922a8ff702e454a8539011a1ddc36e82cd18a21bcc18d82fb0ff628d437b8719112e2284405885b0ac211f460a882b0a32152c4dc8a790fce12042448a97150a2a4453583e723fd305629c877718a230523fdc5390eee044409387fb182b28d452486f7182d1fee28d829b82220cea046c08d1525046608c81050261023637982cd011a2a9c37086ed1056146c2a5924714fe2a9c47788f3022e387456b87fb021204cc2bf858d012600bc04f8c1513f1023618d8aa70dda1b8417d8a3b05360232618c76d15510a6e0888a4f068e28ec1438131020a0a6c7f940b9859a02e454d4c1b813e00ba60ac6511c9102e616680b9151d304e33d83ca964b0a7c397833a81d70a6c0758119026128ce08c90b28fff1e7454e47f39ede07dc7d6479d821e0d1c39287f281730b3436f8b2114960c6c51b879d0fee26ec1b980b901560344505826d0dda3f2a3fbc11102651e76376831b0dbe2c841668a371496029c05c89bb18a21bdc84684f314660bec3ce837506e22a7c5058a9d0a7a305c3b4888715311e768468ff9020a0a6a05cc3730f3902ce05c80b3211a027c8c9479d82061ffc08787f70f3a04ba590c6f315bb045c415851b06752b667e580d71c212b5e0828e1c947f1da41db4a33946e0a1c5254a31947a0a1c5284a1d8f4621ca478c72d1c261d82476c46d0951212e2958762908304248c94805900a29423f9c28706e61fcc3ff47d589fa140c53547958f061c6c6f3874789c2138c6de471b8a3a146c8d287608df3150c91646158a12128c2b642e1817e04ca166c6f305f61c6c16686f705c213f437c86150f2a1bcc417871b059a0b8437c86150e8e1bb42a285690872476450c84fd24520f1c2b5847d23d6416c1b98add247a2b5a3a3c6f909fa1bdc17d87470f2b1da43c18785144e1b6c38c88971016458462347478a8a286c9168a228c2b0c6c379871b059a0b8436f86f909fa1bdc417854510560bec37687470f2a14ec3ea83c7097e20dc3f88615100b27043ffc10314611856143882b0c291e562a2856b050e1b7c27e84af105e20ac3ff86150dee2704540855302060dcc2499091151a1fdc1f287948e8f1da43c187470a7a30e23ffc56914ce48b453747d5850e1b7c37b8545105614ec3a385690c2a29ca3a3c4fd0ed21e0c37ecc1718711be6417854510560bec50a84fd095e1bdc36f8a51135e154c08186fd0e32225c44c880b108617d43f38a530f0615ac2b48a430df20f942498a468dfb1b7c27e84af0ed215a45268a43247a48b452386f907ca425237cc53d097e290c1e38a4485c30b3438d86f3105e1514415831b05c22b6457982870dda2c9436e8615868e049c7f9811305350b8638d86f30a8a20ac18d8a95024e044c14d8a49143e0a1c1b983471fd50b3654986f30e362894417854510560bec04640f58536044c093408d895e498c47888ed149e26fc5538287021e0dcc2a9853d0dc21c941a38333100620143ff87ed0fea1e7442588a70faa0b3417082e3025e1d1c07a80f30df21bf404680590b52185238dc31b14761c6c18d8a34905f151408881268e371bcc2a2882b06361c6c509482b822e049a3f7c53b078e20aa38dc6f306361bb451e831b14561b7c18d83470e361fbc13c8a388fdf0d1c2a2831b024e3f0c089829b1fe6035c1598e0703a23c0a38dc6df1d4d1bce379831b248a304c38d8a3518a203c451b8a130a6a1b7c26087cf115a28f429a8777229e28aa38dcc1318a228fc376831b248a132c07882fb0dee1c6c3f7882f143e2a543bb8539182e2922417cc3119fe31ec60a86dd105d1fbe37b82fb143a48e43bb8a2105f61bdc36d853d098221043f792390eee1f545254a1d946630fc64186df143928ce513853502061b7c26088370fe22944518c37321211c6e37b8c5114621c6c4e04a31964a2b645908af3117b1ddc29c8c168e371bdc29e86db247213043bb884115ea2b6c3f787d48de71bcc6098c1b147e1bb418d924509961c6c4d686dd186a26ba38dc5530de6304c60d86dd117a1e0c2a28de709ee4914078831b0e3628d451584af0a7a1c9408784c1106e212451c923d245a28cc2168a308e37154c08191870a8a22f43c1856923561bcc6098c1b0dba379c27b8a3f0dda498418d9245099603c438d8de9050e293413c923d1bc6030c0688d9a8e371bdc36e8c351492290c257853d098220dc2fa884311321c6a61ac347050e3fca60dc6f3147e304c376831b248a132c4e08a51147a489c50ec287105f0dcc7fc46f3944e306c45e87830a8a379c26f92610de643041db8273008e0292379c8bd0f0615146f384e10eca30d432a84f70ad611f42b48a3f1826)) (q (ReplayFast.packedGroup 6 0x312e0218c4a911315644444157827e055a264c50509914bbe37a87529bd311e423b83ef1bd14bae3c083b2a22312cc88851578db611be8ab84be8133026423748a98dea22a43085021877e164c2c0854925d53f667ec877b0eee258a7ecc9670efa267a4c2cf9d1fb207e481f493b9276261415e82c71ddd2616805904f05823bfa49dd0211e3a0ae48274931930a24c436d893a930b1b7c36e8984923b25dc318891ca5db22d43f1873ea2cf0efc1e191669d7314142a08aba9b670efc2c985810a0a15049754d6f9ade36cc0d081ad1d714bae3758abaa5d31ccc2984f578b02163c3258f158146192275ac6db100d38960e681649b4304ec4734d6f9c4a3d5c0c98f1490f336846b788791d6a06946df527b89161fba8e0c2770775430e08885309e670f0c1e091fe9adf36846ef8ed703263cca6adc1cf2201261e4ab83c712b525be4be896f078e261a6a9d27b0c92187c3af4d4189f21582403c53d23821302264c54109911d2626283e08e831dbc403450d8e8214343a44ba1815a02ac5d04d3d8a02430a69ccd3d1a82356c1018d389a8307e46a04d3d9ade34f40fe8d52a5cf004c972c01d0149453602585bb22994b8e2458c90a5c319bc3348598a5bf196465352b9815e2c725ced2b917394b766848d150eda345a313c6270b31219e0a088669a430d3c5ba4d1d9a3a348296dc6f30bd935060fb8d40a5b3176c0c252d78b6e075496ac04302c94b360e492cc9a87076c695c6b10505148629185210675347668e8d2b034a350a68ec1a71a394b4e2ed86a102a135c620e8080830316240c0802e9a4334f469081ad1ae14b462ed81889607018402e824a95fb2c0c1e38afca55b4ab458652cf86f6313a966c5db00c20622965c61703dd34760d98d1ca1b7436c1ad52c98bba0612963c067030531d61c18c74a58b02b45f552c38c2618da960c46321314afe3b58c029a9b35046b7818f1a994af603081869a9f01840c14d498bb6061a69acd49257a34d40d38d4ea57b066c0c78d429a9334f46b881951a914ae695c876d25771dac5c652b997321dc45c752b7968e19645c34b9b971a1db45cd52b5a2d24a7a371c5ad0d861b8a959c36f06d20d8c57152b187020dd457552af80ae4a52956c37318e94aae2ee8186a553015c0ba4d138efa1de468952a787fa17ba952c61903dd332e24684830916332a951c5a30b921bf40aa52a18b9217ba94fc05904764a5294ec22f25294a6e24088b0a53309dc3c34aad96762d341bd8aaca52f15642aa8cbb19721db465752958ba205ca949c09301854a4602c85cf02e54a3e3b88d0aa51b05cc945c5ef10a61f32944c05d01854a1e4d2813b13b14a162ee9140a5070aec15f8f02a50300d4840527fa1d618da93ec56f0aea18da747d27d1d1e0b1476e527d855e0ab473e527b8c3a192293cc66d07da11ca8bdc76b22f549de20b85b5008a0f823f7c4fb0fdd49d602285b5082e0f7a939ca2505fe2772931c30d0602272a7fdca9b060228da6dbc3f30c0936866db81a7033606cc6d04db79ff606b40ca8db69ff73fec6d25257a4ae3e0c77e81f71f79495e92b81f904063b1292bced703fa3d9a924c4750d09491607482a2a48304b4307523b832a055291bc693076d48d67d181fd1e3148ce0ca819b1da148c63468150a45b05b44e24ed39ec23b4c0fe8fb6a45728d45255001811a0c8a3c9c3d106451c763c9871c9ff706847584c4b839a43ba514cc3d19020a1c63048cd8b7a058a2a7c5dd0a9d1c262a085051bcd175e2eb8708900b123453e43d1811a0c6c17d8ffb144240045128a131356140437b88050ed20ebc08c8a230f02289c51485390e46233423e83d10da645c438c8e11112e226432a880b0fc6458439f8a150c52047419c86b90bfe4782466c80514461e045148a270e463fec5108539200226ac3b4831b1426289437b8501119a232c04688b106fe387c4ff43d1891a286c1e8848f143120164028a22989331243b68c4a8ccb1994914c7630e071d943818d288ccb19943359225a1ee47ca90fc6032439370e37a8dc2a3d714dc2b051c78b06165437551c3817602d401751a5894a465e35f846d0d6d464e0a4814703c1443602684cca207013402884c8a16f16242c78684a16715f4342509583d23e12848c5491575416e0568466a0033fec09d8a209253141c90e47b38a9220aa3d8c14b066a24a2288c7b3106a1ec42a980ad07ca211428884669ff7023428285411bce1e145114ff98232423408880ff021244340994e1f82322c848468111026603fc0848e1e9c931bac2df84c89c231dac391871922061d426f4c435005d378e28384289b7b1e041db4d9b808e012c26447578cb20f9421691970ead33fe1a48c3e89b7119c41a84da991b0cec8e1833498f7046409a8133021242da623d0f70ec92c862a4908d02320444271810902661324049804b005d28f6024925694571c943a14a01812603123fdcd290cf31d8433c87628dfb17bc379c8530f810b36088854b024d0236376808d059a1bcc18d82fb144a288450f8a13144e314429a86f70eee1b6c38c88971132228440585f50fc6216c25f8561144609e4646878114521c8c8b0873f142a10f4415854b143503ae295845e8173138c27884268167168c840916902e5023605c87fb011a0b34628831b05f62c8407587690a6a) (q (ReplayFast.packedGroup 6 0x3fdc38c44d784ee0ec2235c46b142a1d144f2446b8dba453c28689e888cb154c8dc8a3708ca2a7c3c0933d0e0a292c44387650ec22a740878a0b0caa19c4390853f06ee2a1c6c5842d0162211c3d78831025e135c2354465953a28847468a4b1d5a288436e827122c60bec99587230dea195433a8e11150e133c216848308c9458e13883b09d5b1b7439186f514160e0c05592ef116a22dc3f188610a1a27d413b83b105f60c6c268871913b217942f484f704b629b4723809b018e030402e921c9d1b288454e8e798a7e4c92455c8ab02f22aec17981df052a170c97082488a1b18c41a8850c8fff17048a545718ae20dec1c18be28ae332141bb8c0689131bd492a417d891226ec0be848923721ffc2b84c1b8a9243e498e48498b721ba23ffc807153e1ffc54e48078f02427c33986711416031c1be90af1cd91ffe51082d31ff61bdc1c092550f6631422f3cf8b1eda080c766457194961ffc510417d891205f44dd44b18a9214c2149cc4b1e0905f62448a37153a14fc2a991b9144205f454f87810e0a4cf43b28761110e292c33887211416043c8a78a8706ee229c2168d8b109105f651086dd0a7e239447091b90dea1c8c9928a4b022e0a4c0be82fb061a276413c85710dda2a3c2f38603183639e415282bb100e44fc7558e8d1d5a18bc31588370706099c40584b10fbe1d442e490de9cf31c8c308902d114e0e0c4058a0b0ea205e48b14c1b86a218c4753904f147a49b22f3ca21061a14fc9928a4b0e461bd436e843914da47a41e385e50bce12fc41b87cf101622b48bd87512336184439f838305720aec314862b1cf115c6901827908720a4c2a4857118364d2404f934a983729b424587230dea288436e853f087227d48d383510c624c1c308922f1c0622bc1fd882d088d0a4e2818c510ae229b20bed32514961bd436e88e311ce49544548e1107060d4432a8a0b13ea09c419a8249049a0a4c0be80931835053e0a78f02a1a31524724ce4921a1216e0968e768ae343e42b883d5267d200636d87ee8f5b07a47b944898a6e14043d686f7027626ac1808801136612242b0885910c21c6436e89c09003140442d871910021b4c87c89b88f5b46e43d6813b135a27042808537136612242b08859104a218442b87e31356494c4e186f5268a26e421c86dd0a26453c38c871509aa269c4d782fb0bca269413b93492397079c01f91caa69f084c0524e798caa1ae425284610cbe21443ed82671d1a39e49a6c5c1263d4d2e8e585ff267e471426653498a921ea40af933f0999472e8e581e6a68f05e412453458a0214dc36f91988f5b04ec4d687ad13814d0e0f48f8a8f5b26ac92989c30a021b749a189b921f215c41ea89ab0a6e4cfc24689af0ac21eb48a453438a6e123436e86f50a02158469e885710b21f8c430861105762002929c5010a6e1e04382933d0eca27044d786710dba45244db88af0902494a992c6dd264a4522991d323114d4d0621d88b522f54cfe08b931ea67b1e0407c47458e4a1d1299dc6410b3143ee27090faa397472c03f530da61a3e826e1c37b1b851d161a48744a6731b6c289519b8db618c48cd533784e20eda99ac13b13594cce3188444a6031264980531b891a22c28dcd319153246e455186dd1445039e088908d0266024c07351b9a1264c6c2808a390dee46e2998c17f0bc546e642d8718914313848dc485b9142216c24691eaa3bf1bdc8ef532f83821c7e030808088771f8c2fa853f09fa1b6c25f843b0e3d466624483c72332158298cd31913794cb62e086eaa6570cd41738248a65311dc23d83e709594c9e1c18a0ca64b229c1bd9323901645ea990c72d067530ce36d86dd186510ee21d873e8a271f8c414853f0c62144a98fd1e10dd60a5419c531d8f52133298dca23060228e298cc13b153111be552846f152122ae27084e311554ace1858a1898ab0d9c1b08c5495d34acc5748afaa62f0d3436e8742a62b004c00a80c0a627142424b87e4a623099413189c4a61f03f407f802ea3d3140c29d83c70dbe47a2917c7151fef0bd439f4f718bf217fc6944f69a45e049a78eced924ce3da2721cfa7209e07f478e4cad8e5a30d2612ccad0dba1b6c6124cad98521b7c6564e3b9cbe38ec0fe8e42865f3dc47c88ff7065e40a27b8d30f1f0a0cac7b8530f86620cb47f8530d9ef21c447d3530b84821d9a984c57d0b0a182a0c0c18103114c1e3508a3d03cd11be37a846e874b3ee47e184bd1d110e3e1c7839d072a0e947db438f871e3ec41d09002871f0e5c1c78fae95d30d8457453058852108c2da9144a60701748aac03f010144b68dc9155098d200627e912c8fa322d440083328e3f12bc29d88468e2f140c29f83c70db610063e8840089a31c5c268871ea60319d48ed47c38dea14fc36e834d0f85479e08791e69d6b13f475a52ff816e429a237c5030a760f1c36f846ea5fb0d8c1a192fc952f15f454b52fd8dea14ec36d87c2a5f7142424b8566a5f304e44e052f789be159a97ac139134d039e08480e7005d2ba61ae836315d14bce09c813d13754ac61e28eb8a547069c9514e118dea384204cc519013106060a48180a5070da4958523b8b4648ea936c2c32505499e0fb926ca4cb314454946c5a4ce1d2c93244b189621b126a0c5351a811d262df87488e831c8c3a052f183824822918c5d52461) (ReplayFast.packedGroup 6 0x125c2114891878222428e0c5bb0425466e02584229b3715142828d9b053945e624b83e70a12481c98951638b7616c4210513f8e0a221a832c09b020d416e3bf8886a03709bc24d90158cea1ae2809c77f2479211e36d911a8f5f211c3d74ffb8efe42f27fbc1f71e093cee37b83050e313b9e339824a8e871b6c3a143f187e2178a75ac531012e10da756c83510793a3e271902083db15ec0f64e8d822a297409492f29cab403c1628ef29c9f3a3c7728fe705663a5a708cc330dbe340a6c8c2910311362e2c085890c0d0ce62bd83389a0b164c2c783c325d131f62c085890c092f5e13491bf04a12f262c1858b0c0d2a3600980a4950b024c422443b8aa6043c392843a90b7082c625484580ba0302285c07713ad045608a885b108a142a220c08d088129a602891ce91cb1a443af48458a8a2a8c54a8785231a48f427e853b0ad629cc546847d078e10b405683e508ce20c42fa924d097d145642285149167107430648a1809a0b8a43ac0e9054114362a484cd21f214348e2485b822a142c3848785154520fe0c1818500d60a42416c7f915550a76282829d22521322285c1151539111e1f591108887110c2858446900f201c1bd837318c9201e642838118a51fd63c188a11bcd104620888b282fb170c22b411582fa04522bcc4fd227d11be197922a888309cc1dd433d8b62181419cc5850c9105f6220857918660cf42208389025205f419c857905f6151493087f50ad6379c2b484e108de0edc3b2906510ea216a237ca2308de29ba3fac33d08820e24094817d0af229a417d80f10a7e1e0c5488aa50dea493a3c8c04d020115e61c4812902fa15143c28441247a0ce42bc812924c2461c83280c310b50cf61c4812902fa2a1c19e8441071204a40be8545022e490c7b4472184d20ec219ec389025205f419e87f508d71e148e0433d871204a40be8a87088211ac6198441008e0404078844108d603a419e44cf8c622f22235c339071204a40be85450f0a48f42b583bb04e21aac35884cf08d61c44825873d20f111ae09480c720fe11ac73b444186720e24094817d0a8a1c242b98eb90f061e1423e83c50f220bec1d788070fea045c5118aa50dba1c84416831b088120b687282128e4318a439f87210675201e1c4812902fa1c2419c8eb9078a15cc23e87850f06288c55289f70dba1c8c318873e8f230e24094817d06721c243c287830f22201c1d88273107d201e5118aa50dba201a220ca3907021224220850325f629ba403c3b1202e09a49934791871204a40be87090f0a0ce475c84390c9e223451189f70c6224ea19cc3390dd90cf64038117067a1c843c848078a7e154c41688070c622f5c5dd810f1509201e4168eb51a0a31f41bd82888f232a444fb86311d69133e09480c720463954235c63117410ce621c8791071204a40be80fd0a0a1c2481087830f0a11ac26783af11ca045c403809b11d22a94987833906464c7c2e082128673288c17d831b22e228e419c838123c212242d9850314de0fac03d8426900f0e24094817d099e239408b8709075e1e1407f84b3087249ac40391e10b66029400e8335191a0b9c18d807d10f2276a472c389025205f438487850f061fd2403c5450aaa46d21c9c57d0725133e1c4812902fa15cc23e87090f0a1e0c2829021100e026c3fa88e914462a9498784cf061a0ec413989da899f0e24094817d0a8a288c4728a3907021f9c24488b9099e140c41a8a6f25f62a24216905a91cb045c1d8931f041609a413985b3141a276c1c180ab20263b9c727819500ce3cea235c46b0249201e1c4812902fa1c243c2878301fe14fc21c88070c6227da403c6d30c9e0ec4052809311ca201c136883f93b60c345114807954a28341c182888c57017403e42898e4618aa08ac289107e04542a281270a5e02344158323100e2c3e3c18b0e822b0a242a2882b022a1fd4543c78307692a161bd8bd726822f22534c4fd152126b680d8eef035a37ca472d015025a394a470c20d0c9d22ee7fd8a20915f16fc0259144907f0a2438487830f66201a220c53f15122a9422088bb22f51cfe29f844722f21cfa416c7250e463222403c1150feb14fc5268a23264a2a92144c129051118be38287648c574bb48bd458d841e193a286c5b90b761332235c57f0b1a1922232ca21068e292a08ac389025205f48c687850e1215142b5847d105648f43768579024e0454286808d010a38bc23282772445119637687d50a7e04a421c80a508d6004c45780c3107e39dc05684648a1b15e41dd82770a1915e636e86db143d143637687d50a7e364423588a7115e20b441f8465085a143499989e88a1b154c8f34465950a446c534417da37205f414489bb08ca270226bc3eb0851119623284d7022e0b4c64644d78a0214dc4d789ab0dee0c0460b44658a0214dc4d68465267a270c37a848d0ac2215c42c87e310c226ac36e87190a1a0bec26b89a688cb140429b89af091a158442b87e3229e26aa172c507243d0a2609d846523720a2454e42e38b7a441a144c1030dee0b4c29f88e111ca2a1c4038a9f07021f9c39188b5116e1f8c43087f514423fec36e92550a1a134417182e50e7e140c4fa82890b9e18bc31582770af221ac2f7818d03360c8c7d84a8794961e74510446582761192455c8ab0bfe17e484b48ab82f222ac9a681de8e8b))))) (q (q (q (ReplayFast.packedGroup 6 0xfe41e5525f8d62497c306400789c60bb4003535ba6b64d720f8c61703e145b620f916c800f001c0c4806b09e94ad616588169fe71a940a84fd99fb2257c4c887791319300e7f992b518061de45f752b58ef61ddc5f94ff3981a30143be8bf49dc34ad40ac471d8efa1c72749cee11fe64e0416382ad1d253b869c18ee11e060adc76f4ee1855e0b2477053839cf639fc1588e80a7033fcc74882b51d4d3fce16582c505663fca9bfca9f153a1dac54d537d803a005403e4e9fa6fa00e401e8e9ea6fb39fc01d8ef8a6f70bbc9665379883e02129bbc4190c194dd62d18158a6e706440ac53718f9a1f649b7c173001207ba9b6c52f026d47ee33890f723f54dae2848564a5e71e1491e4ee380ba280274ad2f3136204ec52e4e83a6d63a5474182af1dc53a5616282ad1d294dae7828ea905663fd29b4ce0907f640ea9b3c029003602929b2c027003202929b1c26517e14d8600f802501894d7e122854f0bba031c85b83370d0a00c42be8d28a6bb32dc68487751a2d4d6e9ad8cbb0ee232ba9adc7730efa34323d7c10f0e4a04bc21687aea6b32e4c3bb8b9490471ddc411471d8a021c7268ec83f030a176c68e5357a1ca452c2db842690471b74411535583ce077c030818aa6a71ddc3b58d0c9173051c45c914aa6a3010c0b3534d8ee21ddc6264b4f969e17a4615412f821e040c1b9812ea3ff152c8ff534b8b3a173c95353498b42219c9a3c3cb268b206c3e2534180ee122c0064fe9a6823b847f982b91fd14d069a08f03054e403a9a0c2a5055a3bca99fc55b0222481299cc7830e114c962a28ad6a4b704448df81369ff311cc23b83ef01813a6e02c822102e5020e03081bb01051cfe1c4873f21153a5e25984b70de11e4e3c9832095af044456b882b1ff23da273ec3fb0795326674b8e9b058e39f245ec5011179325e64b876d0ef6326268dd3250ef6346a800c021004e030262ad00106412ba662a8ae8813314b404c519f89f2496a25fc4f9097d15462a8919e8a23121428851f38e0a47ca8e4d1c90ec92fee05680ab17f5337e0e18280992f325c3ba8cde9a3732f43ba8d1aa66703a43c843d9a4d20f648835327897212dc14f5325997e1db465e531fa14a090c927531d804600a41e080c108e94c1e50b830114594bde1858a1aa03340641fd901ea5db0ddc627514f8a72453a902c4b524094bae338920aa5d3413c7c481fb1f85239635388e498e70d1463946118a7218428efc43108ed1b7e36f91de897f14d425f50a9861642a2967c6030841482e218920aa047404481182011ef54ac62189300a4c3155c218849524f21a24321863f21094836218920ca1a303c4868525584ee4baa929c455089e11ca928c81b10d9493e218849123b549362ab9279210947fe24a843124f2155c1f391b1210a190c1e98688a10b166485c9084a27710c424a91fe9eab386478681931ea922d689d84c08e9316ec8a2430d939e0c3450b404f809e1d221b3c3671169490e40987cca45f02dc5bd5223809a43ba187c30b061e272262ac36f18a9299e05b8a66a43f066495750f9a61e43e290ec14b0669485e02687fea40f019c0c452038b7616e455d51e98dba477a8f3c37717ed47062c2864aa35722dc430871489a30c3426851a3a2f61ed42bc515d8b22192a8abc6af0f1d1d1637a872322ae1f9c21e8744a03701740174ead89fa485a746c50322b9384611a81f29b3700d40ac4d3188a247625fcc519214128260568bfc90cb1b6c43248b98b0200ba45ac36b17b50f661ec84cc9157150c2508566915316bc0ad483780ce0302289c3c70a2620da452d0130ce2211e24d85190a3611cc277875e907b291c23f8a42906f11fc45245798a7a15e2268c5e909a120d68c391aa906733142f48b7c904f150c24992f7221d209640987c0904714e43f3c50124a11d5e0ec860c8ea71dfc37c40bd89a602f239fc3050616284a38cc381259d144e75685128da70f1c289c4fd0a7612fa26cc4d90ce219cc5fc44d999ea19fc60044d584ca2e2a233c1f523690f6e2dd83da88870f1c81c4115815602b450440b7822a02dc746443b8a12125c2b243df8f5247041ef43c58e0a416a05bc139016d02f643084d8816f297c8c68a630876290429f8a550a06122c2338c4514ca1bd439183c504d602dc52d83c70db612fc41b883d0bea202c41388990fce1d4426a8a2d0caa4d1c4e740b794c6119c21d8a41078a09ac6228a650dea29542458503022e235446b85450872366c50b86dd016e296426d8833106a218441288b90e3213543f382fb139e22ac51640b781fa03fc24d86751bd202f405b930e878b31145328a55091627ac3188443106222d43f38a2d09b629641e2880114b50f166228a65078a295226dc48b085a468a1e2c48b13d6110c41188990c621c8c37a85030a7e285c36e8351115248bc26a873f05f617944e783c5203609bc0bc84c91142077a233ca550916140c21d8a410a8a154c0948a030156119c532877f202603e452c80c7145a10b41f28d310dee040c26d446794aa122c281853f0dea1c8c1c187570ea6296445a849b0bea15cc4238a5a888720a431885132672110c36992b114b510ee8c6854514aa122c7088a650efe404c52c842d015a0f942338831087639e63848a5a9c2339e450b4c458efe4802619ce11186631128e7c50907ce) (ReplayFast.packedGroup 6 0x9140624edda12628e2735c4f92331394e7f48e531dba0aaa729cfe9057a0aaa728c18904a1390639387251345365e06281349a270efc1e1854b08bd344639685550a8a045c90247458db614e43bb85010e8933960ea93509983184c2d4863521d64a0265ac27f02f20a0a5ffc0ad17fd198e603835f1909198633085750cc52f665ec8d1b1a2132261b08c8897b3344c660877719692f46322933a979708fc8a04bc790261f624c1c2c113052f160e887fe978308346ad4bbd8a8a4bca5dcc4e323d92ede6ec8bb381a23652546c093151a2802502c9c700ee2812244c76b09112ec6370919e975f2ebc3b8877718212ebe607876d18192eb63b59182974305042e89138961f36a40cc8eb291470c144fc489d913a228c03e48a58efe2292560c701052a0bda423c24304fd1ebe25185728aa7090c3fb4513a2d24a02288c9ed231a27da097c9f9025e27f43b589fa880315146f3837789c64232097cbd10aa627c42a989f7025e19cc9e7879508021da430a87af018e269c5d0865506ee121472884a10d221c244f985131ca504be9e78795134e1da4317909f13f2154c3d78503279e1e544f880ad13ce27a49e886f70a2204ba2a9c55313ed1ebe9e7876913ee18544f645538ce23902200c9f727c64f3c3b48279138a1c2430a938d0aa61c4c38783070f5e18bc4238bb917662eb45d7840117611ebe9f18279138a154c18393cf0ed21a7c2b58b0f13cd154e9e7938d0ed2185413889e304f227143ca8ac117822f1403b80ab0916154c34f8671018e02146cb4553a79e1da43848bcb095e1e54560855317b24e346728bc5213e18bc4238bbd176e1ebc5e34e41a79e1da4423c8472025100629f8400844b390410d82251f1d390673582191c81144e4fd89f913da27bc4f887370a25440e8819268880313ec1e3847f07ca10029f4c41d09594f9e09d89a69cfb00dc73e53e58ed20ed29f1c3770ed20ee29f0cc991b754f7e7968e45045a3d7a79bc16d1e6d4f7625c84b30a523da29edc041020104ce09a813309e614bc3b053d9830a4b1c0c18589002631ea79bc3711e6d4f5e24c91daa7a3279c08189a6979f161c305437786ee2f3c191525b8222496c70ac047024d229e1e38e1486ef4f444f58377114e278a9ead38d0ca1229e4fc89fb0ed627dc45389fc86ef4f3c9e889eb0ed208544fc89e513f61dac4fb89fd267a1e5431789e9134e19c41a38377018e2e8472b4b0f8a362c3a9e9c47d27994f3e4fd93cf13e94f465e78389064d2f3e5e7831b17a327ac4fc877913f52f3e5e787690e1231525e7d3d1179e2f443bc89eb179a09e451f53d193f64f3e3bb89f8a79b15142b553cb8e1202329e4c5b10d1a192a9e3cff9018d4f162288410a78716d48e253c184824aaa18ac2d306294efe0198078a77b13d41778d90a77717242f7886b223e08bc433516f809645bc8da53b990a2197a9dbc32905454a2e359878ea24b068489247a58f4a01e2892c5cf07f6169c9458866807700ec89253b58d3209429d9c05f00f94a360ca85cf00b24a329d8c41300fd39a60e18e68a75f173c2154e25808638929d6c04523dd28762f88a1d00f14eae1c98650a75349442f946e787e601fa15bc4bd0076039436182b70dcd20de11f8836a74f16bc1e6867b8cf6055a9d2c5070109443601f807e80a30144886536f908213d2234c3e5090a11a23aac6590ea9460e36d86f52305472602e91809097212c8e4523f8a061b6c91f46258cfe1d8a21bc625086d4c8617d83b4a3834e545904ab788da0cda557caaf06ee0de455b4aaf955e0e0c5ad4ba98b822ea419a5195a32a0de41c1837f155e424c5aa5195969a2e445ad813b06e22adc8498b56a257052c0a482f29cfb168473e507b823a4c822bbc57702e941be2e88619045e4dba7c9d11f21fe03242ba84c29e133e0c7a4822d1cb910ae21581729c5b38b483d83fb20dd373e7c983fb1b9d305e1fd8f0895c7414c7c5822f1ea12b0e05f87670a5614bc23d84f1026d229e3c0913e913f32dc3bb8cb89007008401380c48a1f185c8ad4403913e100a199c25d181102f639286dd069a0c2c14386f7017a143c98b8c17114e134c8ca40bd8dee0ccc89580bd100524de98889eb04c22d92498c249018d0d9e498893686cb0d9c1b28ae306be2b0a1b2c35d06ca2b124c3c98712a932ae65583c71929366e40993709a0320cc677436786c20d9a619c57b2381309e54b810c984b309465e8cab0dc2309a4c1c5ad1b3524de4c189370dc2267a5eecc331a2a310c3708d0086e72f84563837317b92f6e198822b05be2f6a9d1c6b304fd499e9d1926f24ce3d7a9d1ced11dfe07ec75f53a1a0223c140c88f509cab3954389870f2091395682a8711209532660d4819d1d65222e64c888b1ca93b761638edc9fcf0ac47f442ab9fce0aac1608ede9fcf3b9415a8fe6a73f156438284f50a4e1d829cec1c725a14e6e019859f07f612f41e692510be14aa601a92a922d242029ccc04103ae18aa9cbc2230cbd4e5602380e6a727070c6a453918f0a18529c7c4e11bcd4e363c286f8a7174d847b447d1850e1f448b05389839202029c3c6f711794e168288f05270707fc7c551fda3fa1d9a9c0c6430b31021e12188ed08da158c5008337094e1d74043515ba2b6130a313c4b5096e149429386268a17142c535535d887a)) (q (ReplayFast.packedGroup 6 0x2ad620e915495630a346a382411ace08fc69684631ac20bdc136827109d214a409b8ab5035606a46b188b31a3d0bde6ac828d1a8e35741c585290a4e0cec274823f026e34b41208d6709ce4c2c25b84b905aa0a8c0bc812d15622c340d5874d1ac635ac3578b0685ab35741c582fb09ce13a46aa82f706560b54627501b87e60fec1fe8d5f1a623582809ce97051a351c95180cd1ace242c6964b519ac62d446b44ffd819634b274bc2b91ab116b62d98e968aef035c68f456f81b63582147c59b0b5a3a5c6b4428d89660a342d785a91abe45346b2428d851a1f143dc84e705f613a40b582f9051e0644259937302aa00f46af914d1fce3562146c4e705f613a40b582f9051e357416c819109660a3444987b70aee46440ba8d630ade4dcc01e80351abe49dc68f4577832212cc000805726e64dd468f85af1ac649dc6af428f854e4c9c6aa428d9ab2357416c84e705f613a40b582f9032214a429384b709720ae419d82a31aaa0cac146828f001615da7f4c03f096a12e4049901a9a8b3f9c6a282011a6d3f9e10481fd1ac93f7e0c98f8f8ba24a7c7abd2430cbd1bf637e90809e7b1acc2564f378af615f43414cc5891e3312258c4b309613cce011802901812f665ec8e530ee21dac6594ea789f6446a68bcd171d031dbc68a4cd399ba1dec6694d07878e341a729cbd90eea1dcc3b78d0e9117222c740926d1cfe0b0475342ab9ca60aac7f44f2b8a061222615cc2f091630aa779c01f004a0302729cfe71ca53a06445926d05720af4740493f838224fa504c0ab141120ee29c850110763332369c6db0da5386e1fd8e1a9247258412e8922879b0fec1e643558d4a1632189c31306aa0b4c9db4e73812611b40338f8e9cd71a7c476400789e6001a1b9c36506e502f63bc80bc9c8300dc9a4494382924d7a2d5c03d12850ade2d582b69be300f49d346e38b4e4d7215ac2b50dc5378e3bb914e9b7f0c049c34db98a6e39aa3a8c5af0ea1239e0fd88e6930706a44c14d978c3a4f22682c1dd26f100ee2d5803a999b1dac8d640838086020a363c6c707c518461e186108133149404c4bc580862f12561c20b1ab5233610888cc932b3ccc05c497da2ce02e245ac25d04ae27aa2a8c76b0aa1151e27e88b487b3151c1ec497b8ef242a2144c76b051106060c0818292e31de498b46df89fa1b7a308d31d01710c3e3b68610861b0c3c186471986de1c623a8c03d079d11a63a890b508d105fe0bf82f8844f0e6411349478a9615248a249438b5e304c0ab493f80c24f0249ec48b0c6d2446025914d08b6378c8f7490b848a4a12479c5a92101239e10d808b25951a1e77a8eed0e1a3bca0cbc19711ce1a1c0d881af1b7d239e0cb8db91e5606cc79e4197832e239c0cc819b1be1239e0cb8dd703423eca0cbc197033e06746ef48df8ab614c42748130900b201454c48dd8b524a020b8c267224205c2073c111009a051c08c855b0262138c08080e70a9216041df920523c22aea46dc57f22fd235e33f8ac28eb319fc05f884b15861d648fe48d3842a061479b47458e8a1ddc3b889a28e8b26443b5899489031d144c840b9817212046d04887816e25d2240c887121502e605c848111a5230e25a8d048903120444388e68a671dac4b444819182235c05c88d31c3a138c81091850f8e12040148023018a006c03f855d11e623742c4858111b609b4138823f04d2182c46185330956121c0b28f5491b731541d84481a282242c47988dd11ea237c48888db090234f40788adc922323d416680f1090e34f2485c0b911a524262718e1c91af04f446b44c79c26131a480c72d0ab20f0c25a811723e923ae25e8ea4910f36cc08b8545005a3da205cc0b911e51d1636d897e8aa71dac4be40b9910e23742c980290b12160401180b9025223ac2a98545202636cc3c2938d0ad61ba4061847d26ce09dc220860b0e8920ce13b80a48e8b1d1446f88d90bd223d436d8fdf01a239ca3a2c909121a242c91f89168aa7368405c453392da17a4488437793021b6c4cc40b9918202e444388dd0052008c1bb853304e203143fb45339b7a424c088855b065212d46828e410a6615242a58c5107620edc17d876911f21bd42a98947132225ec1ba929a8aa7154c4a1897f06ea460a2a9c55306ea24fc3a2893c8aa71bd48c188b1090225c21dccf811eca080c7614377910e04442ad8329096a15143ca8d048173221c19484b5017215542a289010f2a365a05cc901110e00a4011837720421fdc05c808d26760ec205cc88726a2367c279909301721d9485b855306460ee205cc5810b12181c9a88f571b3e0ca4016859321260a8c1df801b00461da403e80b90956344c666883320ba3ff4195903c906746e441953cf8146192a9a8d09326a20c8c443878707694d461bb9021110e1e1c046802900461fdc1dc933b84da0312967d2cf10c946662839090a0270efc00d83c10046142480984a323314b3e17a8eac9b2f0444682488791d6235c46e802900464b3c99d888701861dfc2c985811b661ba447a88f311be23043bc86db015a39da443c77f0052008c8f684e109c6221c6cb533b8a8a164c194858f0e664cfc09c88c0a59f235c09e88e6a33f3e2c7e281fb20a1466603e8422a283141c81051398db6256a875c4c924d63ae2809c3bf0782142425192ce806300c4085936c9f1f) (ReplayFast.packedGroup 6 0x4d2c2f78d470b8e06fc5e543379a3e3ff417b8d510d3e358c68f81ad055a0cdc47642f79a3e15bc68f82f7019a34b217bcd1f071a195c6b182f70d2e0fcc156846d09550bde68f838d0cae033417b8d2c871b347c0d280cd1a5a0ab41c68d63066e0bdc38ec69711d90bde6b1847d1a3e00d40d2828f0f721f743db911f055a054c0fa81311aae149c2598d6705aa0bdc6a38d6b038e176c033939d030e1ab45c48215237a2e2c5cb8b930a6a3574133874f0e390cde0a981f5066d0e360d28035051e033469687c110a6168c9508d671ce6351c189c5cf0bdd0ab615683131a3d0cde21c84510b56357a189c0d71aa10bde01a81a5051e1ee43ee815303ea089c6ae42d58446487a156cd1f0262355c15682f705aa06340ec81bf1ac6351c2e78035051e1f0442985a30cae17ba17bc51709ba0ebc6f342ad806a0bdc6b285a90626358c0d6828f0f821e7c42982ad0d3a1acc6b38d610b924a9a156c3131ac60bdc6b2815303ea12cc28b84dd1ad6159434f8d6711021cdc15643138a2e137435786b10ac90b5668f828105aa06b40c98d631a8e30b47fe42d5806a0a3c3db911f058e3ff2147c15303ea0a3c84042c7842a090c11f8d67255e351a0a9c2c7031a0e3419b831302a6145c26e887105050b1e16380350072347c1d08d32858f0cdc18982d502a604c46ab880d1ac624f4141827f03ae06fc10a8d1f1a8e219c3e287b926ea0b1c6ac493d871a0cdc0a9851709ba21c63598566901b076435782828fcb16d421146578966406a1d0c4b309724f6a1c6c15306260cdc29384e70f1e1e2c34e8766866f0c4c6b58337071a0e765ec8e531a3632c21c6c52709ce1d8219bc51709ba379a18cc3fb1c810c4e16a81530262355c29485270a4a139c28b83af1aba1d8419d88df1ad6356439c82c715c231341bd8c2285ef145c26e86a924210b566b484b30dd90ab63768d6882a7054c6a8428d897a30da0a9c1531ac6069c6ac8203096604c46ab89c5011a0e844f541539ab2080c0988d570966054c6a3818f138a02344f5838d1ab9054e6ac82030262355c2948527038e27140d28d1f259a0b9c6ae833b1aaa0ab41958ba282630a346a3813102a635440a482d51a5a035c7f48d1e85ab033406a8d1f1ac20ad601f8061039235c20a9c1311aa2068c6ac8203051a351c0a482fb029a054c10989c5056a079a0a9c1311aa20a346a3814902a6347c15acfe901a234b20a9cd63026235446ac820305f60534259807103ce404c1fd914d1abd04c674b828d1a8e052425b84b50262359c2ee893f1a3e00d40d483370712054c30e85990b3616c42dc81591ac635a43de87110631054e19b8389051a351c0988d67127e347c0d4803505ee356474b8fe702a61ef43fe82b5038621c496c42b5851a351c0988d67127e347c01a81a9066e35647f38e9702a61ef48a1880d0ffa35941c482d5096e12e46b1839d1abe195c6b487110e7a0ad41898d548caf12cc26e88af009611443f291d4873b0a346a381311ace24fc68f80351d2e06a46ac8fe702a61efc40f8d650dc62ac219bcd59073a0a346a381311ace24fc68f85dd029212dc25a84e509ba0cdc30e85990b6216e42dd8d631ad2357c213871107f6325219bc28d1a8e04c46b3893f1a3e06a417b8d591fce35944f583370d3a337c6b1865712792ac66b08e731ff924f61468d470262359c49f8d1f006a3a5c0d481530f821e7c2d4893d0aea18d232bc2f709ca35647f389eb051a351c0988d67127e347c0d483370d3a337c6b180351d2e054c3e0879f1aca12cc26e873d1ad224f493e8439115e357c21383fb19250cde6b28d591ad61cec5b4827519710b561468d470262359c49f8d1f0352177417b8d5905aa35ac1cf89431fce04bc32b84e509d21374139827725924e7c19b49438d26187434246579ad635646b2873b17ea2da46548275015e250c69642d5851a351c0988d67127e347c0d480350bba0bdc6ac8e970a52149c25b84b90d3a0cdc342861d1aba0cec7f3838b02a61ef43fe865705aa0a8c438c2d30621195e29485270a4a12cc28b878311be2a5c94392471ad2070c3888d62826304c4094828d1a8e35740968abd1a5904c609886550a52149c29284e70a2e1d9c46f89c2826304c432a8d590a4a13944388d6b0cae11cc359839d14bd195e09888711ad60bdc6ac828d1a8e2ac46b181ab0b92195c55c81c1073a2cf255cc1ab127b168c74b84b31571195e5588d630b9206ac2d18e97051a351c25986590cae24f40e08ab99a3e00d49ba87c110a617b42f7871107e60fec6b491d71abd24f60d585a31ab23a5c5c386b30d5235847f38d6502aa1f043cf8853127a17ba558c2f7051a351c2ed81c30d5e4af468f81a9256d21c617b8d59051a351c1cf88711562176c0e192bd1a3e06a459e865916c12ac66b1871325be2fca438cd59073e195474b828d1a8e1494272847b185a358c2d181ab0e2617242f6887106331ff418c41319aba0bdc6ac85290a4e13a43a6833b1ad604c45588379159e09dc3548fe715712af604988369563195429284e5158a19645788af70d6611ca17bc28d1a8e14a4293852509ca13a4120823f08f634b46ae813706760bdc0968ab115e10bde1468d47047e3574696812d051a351c2948d5905ee09a4274823f026e1394292824108f62ac455e83491639))) (q (q (ReplayFast.packedGroup 6 0x2d8c3b88b6a96771df43b98b90967307dc7c443b987722cec0fe8b3896772cec77d4b518afe2f3a2cfcdd903fa371a1c6c59f0e1a0e323f9cb5105661fca5a8ce8903ee3a1a162c1fd04060b1474245e389be13842f142299f0e08a471f4b4d955e092259dc3b903f23b5259ccf8103ee3eea2f3c5e716723fdc7e24b39a44207e476d4b2587820f0c23980b895e3499c5788b2503f2081c7634b259db2080475d4af1a4ce49bc1048f1c959f074c8804807900e2b9c57a837516592af629d8ea695772aec7728f7303ee3eba55dcabb1eba080c75e4abb83fa07e47674ab99d5e3ac40fc8eb295632ac479381f71e592ac610181fd1e452abe33a80b925c115c65578571159a0de459646d184423c9a14bc5950e0200bc14b86d0955f15c457a4aada3a631ea50ec043037643ba161c2c31f95275e8818aba927b06f488048a3808643ba449c79913890a4614892bc894f463c25348758e120402438c0b713b9203608c811d0f8e1fee59283348fcb12345be42c1a0063bdc3f282c1057e40b41c38e9c8fcb400c77b82a71fd51f765578aac8f431e8459c8b3b06ea2d323d0c7a106f20dc45ab47a196aa0dfc5ad479984e609dc4ed479184e60c8a3a7d35917151d262bd8585188d1cae39581a9035e3b5a395cfb3034a3bb238ac7890ad512fe42c886110ae17d427f84bf07f61c521bec49306e7150c2b5436586ca0dcc395837106fa2baa395d2ed15c90c0e39590d7060628ea395c9cf21ae2772377c7670d3a1d82340cccf015a2c4a32bc46d094d189e2d181ad21011796676876f19d505a62da81688b8f02e434287fb0d0116b69328c5109f22a6a2bbc21324ce04ba2b7cdbf13f112e66fd8dcb0662379225bc7290e5621a462344b58b9e456a255c88b10ea0aaa215ce071c121cdc70143e18fca18321cdd02f07363fd21d0c77718750e6e1988f8a867f0cfc6dd438d80b2173c110842a867f0cfc7a44353845a08d47a6433f835a3aca195c493086246da189ccbb19721dac65b42d78ee63a02163c8a313cd0ac60cd83e0855f1ff43e4428f8c3a0432146c5c90b3e06c438885ec836b06ec95e417d843a4a920a9d2510bdd002e2948527067612dc25c82a100163552019c1d302cd002e0198d51001615da0a2c4b309ca1374213842908a229a2005c0331aa235640058d37147a35941038049028e33947f48d631a5a054c0a28d57073606c40be81bb1a8e173c11082d702e105f60198d511ac606c40058d370ffe2d420a2cd651ab2002c69b84b303a22f140a290e51ad234cc6af873d0519054e0058d37054a054c0e88d5682eb12cc25c87908067002c69b820b0065054e0058d37055e0ac469992171ad100ce0058d3702fa438c0a98d1f001634dc0be926b1a6600cc0c681b70396073c6a38d571ac6015c2e781b51abe0fec03c87a1223e05d416982d7224635520dac00b111a34da0bec153001634dc6b481b5051e06340db81cb039e351c6ab8d630b3e1c440be8d630b9e347c02b8d5f006e0fec50e42ad8f4601e2147c00b244634da0dac00b1a6e06d46ab81cb051e44046b1428f9a66002c69b81b51aae072c8768d5f097a139426e81530bca109c68f8d5f07f612cc53541b582a6347c6998033001634dc25981b5031a06dc0e78d471ac6015c2e7859f0e224e6c6af879907e628720dac1531a3e002c69b8147096643b46af84bd13ae06740da8d471ac616dc2ed82c71521054e0058d371896002c1058d36828b010c25984b90201002e25984b9055a002c9ed8d3282631a9c324400b862634b400580d11aa1002e00581311aae0ab40eb83131a5a00e41c68d6302a609dc0a28d47032a016414787b90f8a0d4c8c8414582a609ac0988d57055a075c0a28d4e801714a42748313026e34b40058d69055a054c0988d570a4e12e427384ab1a8e0e84134930b1aba04b40a29171067e2ba458341459aba00e41c68d630b46054c0fa81311aae0b4c1738d550566056c3db8893028a0cac6ac43a180c2075c25b84b30742061a255c3131a5a00e41c68d63032a173c02c828f0f6e447c25543e18b9e3a6a1d0c57b0ddd0c4e0058d69055a12dc25984b50ddd03ee02287488017054c0fa8039071a358c2d182cb02b61f0442987b7223e0ab40988d570016357c07d8d470626075c1d04313871a358c2e78195055a01143e088530f6e447c2598d511d3634b425a831307c112d62c18fe887430e346b185cf032a0e846968059095705cc11b8d5c87430ab4022838d1ac60174040831387e6039207dc4b509720ab4022814900c200bc04d815281cb168c0ca83128017054c0fa8039071a358c2d182cb02b61efc40f87bd0f561edc88f82ad0262355c25b84b9097a00ec1f98085031a07146a380fb001603948c88d5505a60a7a1c6c2ad02a607d40988d570966077493b8d5f007a16bc1c68d330b5a35a4165815b0f7e207c17b803a871b0e8415643378a52473217bc3f301090b1e35286990c4d0ab61568d6101b2347a156c2f71aa204c46ab833703b20ab468f80350a52149c27386b1071a30b46a38d5d03260a3c3db911f058e0a041d78761067646544e3438d9a5a032c68f43379a3e358c32b8d631a3e00d40d6828f0f82214c2d1838d1ac20cdc9508d66871b347c01a81ad051e1f0442985a305ee35440a981311aae033c696820f1aca) (ReplayFast.packedGroup 6 0x9dc358827504162df44e740bb867a424c268839701762f4c331902e97b303447e24bd3a66e29725dac1f50149134619e80bb072e13425acd1a71c11134684984d1076e134413b82790fee4b1c7c58f5117a62f645ac922d17692f665f18bdf06ea40ba1cbc33d21260cf405d87f1067a02ec4198bd918ae3f141cb902e990b3b8c7044c578fee282c5258c5704ea4d0c4fa4c57946e4b1c8b989d897b32fbc6368c5706e240ba419c11102661c6c09383b7008e024c4194ac983ea0a0a3acd36920950b862848bd881770cf420082e1067a02ec3ac8caf18fe34341b1902e8cc7340c642835d18c9134681786630ae213445f74759817604443ac8caf18fe2b2460040bb81760b86254904319ce120c67a40bb8176044417090931eb640bc2688c889eb715c48174c8997c60dd45ef4571990a31941b88c068177424c088871b02662dcc04d812701760edc1da81190f3209cc023820b273206047828e0903263d4219ec33d0ae23222533ca6714e1355652a8077139d354e4d980771349340668080ab2589340658080af158d0c0e18183252021322674a918d0e12476481d8b1315fb2c9c57e4b138e12476481d813918dd2bbe1939010863f09bc18f4ac986be40ba470c0d101ae39949818e088ae3322419e85710a8a48f44709337162523868c791ed0a0a476481d85450ad648f44708aef266e031c73280d11f8a09e43588085205e412c9b48379159115c6644833d0ae209c47e280dd01a2035c8218e651c120174049803f018612648dd4caba45e2772644c33d19122bca589c0c71cca42bc5894c89914a15148f684e10ad6416c0638e6501a23f1434f876495e7183c4dd4aef95de2bca593ca57016e298258cc32120212c4e50380b7141d238658c8b27078e2c4a370c6e120a90cf64708b2319120cf45944c899646238419e860e96e7193c38390508c1f29ec05b9246867b1c248c791ed09c2342c828864f067a354c5b984410b7a183a5b9c64f067a11045b94c6f936a26e41e389b296472c8c599c13913792c8e74a8aed8e122c8c8c791d915d92c8e52b8709231e476481d80b719552bb657e903a939b2c8c4d889cd06c635524e6c9cd15d92c8e591836f1aa92c8e532837b14812bde57b8b23191232ea57bcb0716660d8c57b4b2386de0dec63748e191c22a643848a7d1a022c1c5998b31165e2bdc97e8b229a0302dc550487181a23992307d04b010a183c5be887096e7340482548e19532342c82888e11f8a193c3848441231e476419e8085209638243078d0126d206cc05b8b7291c3193c384844111c21e648c7833d010a2df2685c709231e476481d84cf0882342c0428f419f8a3c8e06b8e08899f29f426783c719b618c426783c70a21342e3cc87090882463c5edc0850c1a082c5be47078e0e342a5e6c59d275d1c1e3838bcc8ae315c48174aff9f4e3ffc8318bdb1eb52bf657e8afe8e0f18c4673417f8e0e05fa78ec37f22d53b6e551863114f93b663709227154d3b5e77f82a71fe11fbe31887ee98a74a641da4bff81562ffa268c37906fe314a201c40309a13b563c287089d8f1bb482a4ebb9f06409c1158f4889b302ac05684d89d6303347034ea78c32015c2e8822f1d2f05cc921865c96b307a4629816d16b13a263888fbc9d0b1de46854e8186da0d8c5624b4d82f62d32729cbc508bd278603b89e0939b01dc4e64e4186da1f0a6b0c53d1ac10cce1998cb69bef17449cb4de983264aa26cdcdb3264935c65928de896ab0e245aa4d6b8b3a4b0a181c38906050f362d083cc90771ddc41d48658a7a219228bc51727b92eb627e8bac800f13a40034d6983424d2a472c3c111c9189e01a8626851f1a3c14746e3806e1b8a28fc04b2789026628f80989acf090c89e4d65a6f64ed26b1c09b0c9d021e34f80869ac31de49674ca983424eea331cca90cc521963bc88649abf05249ec4d5d8b464a326acc5b92755355e11a92c088ff11fc91f40bd86ba02f2380c7070e01224644884289aab294c1b089c28e0313bc38091b299bf118c11d8f8e97f722348754ad197f62b440578b1a91cb16042c98cde8fa343dc472467987820f0c3e844b7896e19e26a8d00d1ee608d4726489d896622726a3c0851c1134de34f90429a6712cc901913297a7321460381e917a534b60a482469a3f44c43254d1b874e400a681c36906c6314a66fcaaf0786484c05c4ccf9b361972658d03d1df606547a34ca986da0d8c5f14aef95da0f1c577432b8a860caa5fccbf90875324e249910e8c1316d43044c51a2ee130246bc8d7023202e455648d791ae02fc2798134989f17548598808974b39145d28f5e88a71d943b184f326d9112622484530a6131365c5821285fb288417e8a36907b20f452248698cfe02e443446778cee031a623c51b271d30ee88f8866986f063c77d4bd9892e15b2267c4cf1a052f3e99484a8978b18fc9c04ba385760b248fc47d188f602e2087c37b021e1c9c3e84ad7811a0ec23e8c3470fa11d5632c846881630e0c0588754921f487456b467b8cf61d42483c1470292464c2128879120e123c4874b97853e3a4a5c5c04902cd2e260a581471d252df67048f05035a412a5abcf73045a39325aacb7d16ad2cee4ee8b3b16a92e1e6fb81a11e81272e4e782fd13952df6186830913b92d6e186908a96af0c345124b5596ce)) (q (ReplayFast.packedGroup 6 0x1e6c73282d511ce412c35b87d30cda19d43cb81b508a50b560ea8ab50d2e01848298ae314cd038e7e282ad1b0a362478280e3031a068c0d3818f2022412c7a88061259a4dec176916d22a9038e8288fc51e0a0ab402a82d501c615d22e5c0d51cc915d67e280f781ba410a071c3f3040a16a46c18d8708fa104c20e903b209600f40ab8df10f7a1f0427c8d410f561e7c429885510b217bc2f988610aea172c2e68635108634f475680e3057e03da16ad0511f8a3c1410282d52086101c35f884b891a3312203d275207610f424785aa85ab157425684a520a200fc7e28f0508c2101c16a8bd91cc9101e10292750d2e40ec82981570c261edc4288df71ea201849c442ad880e212c15648b1831a43ba425ce0920a22b0c825820b009202947c580931cca445c7a8822d224a1cd6446903a89ff06dc87744b5896a3d42156c4070092382402a8fc5055a06340d9816720950ab68cf82ac881307d48af42ad9f8a38242ae82ad082a3f14704840907e613fc385d051209616747e28f8b0c2e175c7a88e7320a61adc95085c9043a12a443584612771175e10b85cf0bde214c9b844099f8a175c70442d5a34a12b2156cfc51c12414420a8fc51c1213fc2ae8e090e16106420483f30a3e40ec01b80490e3a414c1568f51037a4d5a156c05705aa0ab43e5470b89fe16dc02484a50e3a1184829861309a23d440de914a89a30b549218df6880f382402a840709a1175e25684a5232e13fe0668e64882b036c82144079e0a41449c18f050b5238242ae84072086175c46e84150f6e1f0428f804b10a21e7c429904b1f1613fc1f988e089ff185c821855d225212b425290550d3e118484d90530a721cd42e492a1213217b432d84ff04661c2c45845d79e0a38246c28d89031a2df40c981a90d623d4480884a9095a30b42ed9377000e0f9c27a82ef11b620fc2eb82411095105681d90430b5238242ae81570f7e1f043d18853082a12b41f98bdb013e011c4e28ea917be412c470d2a120a639ac4704bdf83863d4402b93be97b740ec8218e090b52055c3e08853082a032c7328093027a02943cc8a5e882b1ac434f904b20a60fec95044079e0a38246c28d8908fa2f6c81d804b17be06345be819303524f0c2da8415080e3d4480893050bb6001c88882ef0c0e20fc6c8826b25c92f7e2d48e0911ba1f043cf85d3891a174c31b4bdb9e0a16a4704803507f210f437185ab103e06345be8193035221f43df8f5120224b0c0ad85db20a61a6412092d905ce003c6f74bd38436085c7328f510376242a5d4c1f511192dce2de820d1c492d660fa8c4a96331a444764afd9cd624fc7328f5115df06547c987b702ad0b8e0fa82e28faf0fdc1e5479b808601748cb81d50101198e2ea81d522e9174e30b8f8a8acb07d43274303a086414435f843d0605133e2dd91c486074f0c81d42fd9c123c145be81930b6239a47a841f1832a412a05dc2d92321015617e85450176133c2b290bd010a38240f8830300aa3f1433189c515fa174a331c1a5035e06cc7829011159e412a2e9c2150652174a02ac0550d564f3202ac303042a151485e80851c120ca4828866315de3d4411f82411cca414c7c580550116184c0a181f30fae1f643cf8b1921da2ea481d90eb20aa0ef401b850b0f3612f4070804902023aa258ccf0516fa16a40ff86b1278618dc821843d20752bbe0c981a11e0a2b0c8254663938a3e2c0ff8f05220243b4825936916ea18c45b6430384d60c0a0f8c2fd099e151405d8565217a021470481f115de3f1433189c5233e2bf646685e695df151485e80851c1209ec9798a8d11c3032c7324663834a06640d98f051ea2412c2ed83978b6e182a0f8c0bb05fa133c2b281f106073f142a290bd11c107c610782770a8a42f404281f10416382478281a915dd07c610590511f1609dc0fa8545217a021470483291e0a23743db90ff03e2022c732856b247a0e5c06387c7060515962b2864f20a2342c14189371f8915963318565042a0ca41078f8b03ea414442e87d321d2463c0fa80851c12082c78288dd0c1a2df22b2c56504fa3f141db89368acb1594331cfc5231e23822b2c281231e2f6c3cc44cf85fa151405d81171b0a3624267856504de2c8c3318b1913d6467c2f391310b7a1942576c49b0185174e8288fc51f16467c42e87d321d2174c78291a70092382405280cd1213024c73245d391ba2d622b2c5d30a8a2bb43318afd164624244f5849b0aca137c8d8919f0ca216f42f34afd8cc62bb47e28afd233e28f42f34afd871222d44f146638a8a42f42e986630e12110457e4aed8ba609e43318aec899f0bf405d84cf183e198c2e98aec94cf3d443098f8e899f0bf42678a6716474f2c1dd4a6781760bf42e98b22899f02ec17e85d30a8a133c58c8a67163202ec17e84cf0ba62bf638491d915fa40ea58cc0bb0cc60bf2589c1cd039e1d62267d18f04e61c248ec903b0c9e133c8284a67887624260638d011cc9198e2e986628f23299c4d94663a31e2c4a2e9c90923d90bf657980bb0f8e0bf217ac2f512e113561f984a485fb135417e83b5076e09e419142fd85fa297226acaf301761f1c57984d50ba60bf617e8b188ba732bc26acb7321260ed43c883b680b7174c02d817288a70ac47a8440189aa32ba19ec67308a502ee19e84010175134606b8fc4872f) (q (ReplayFast.packedGroup 6 0x40ec9b485a102a7054c73e442f8012068c0ad81b711990a4e00481a31782056e0d180551e0a056c82582931ea2115422d841b208640ec40f83f710e6039220dc5a30872115422d9043207600f43eb4293a0a6056c82585c91e0a168c0d1800900aa10e47c5845508b6410c81d803d07ee0f2c40c881f10a221cc6ab85ef1cca10bc5be415b9e0a0a4c0d190530012015421c86a510fe3d44571845508b6410c81d80f31c12076c07040f38b5e00f40c9805707f24d1c94a40e184fa47241284011a1ea43a409f83bd0b5e1d44008815b0976038407993db1d510a4e0d1820f0011068e0049051083607d40d18f8b03fe0a4a0d1c41b03ea414c828800900aa10e470484451f160124561904b0b3a135445881a289ab2b0c82590ed08a206dc8218f51096b0ff46544445a70a106a0d1ce09034640ea20dd05320a2002402a84390836412c6b5887721fe111425a8e09039a010c7c5835b0c56399225ac44520a6015421c8d6b10f643d443b911f1cfa40ec25a8f5110ce08e481744b5801206dc10590ec888b414c02a84391ad621ec874887721fe447c0048f050c4e38247c5835b1cca10bc7a8819520dd10be11f81c100ba280492793028837106c561800888374144829800900aa106c70481db1e0a16a430984391f1610bc73290dd06b510be2d4930307e6105c81d92c3007a20741e5441b9e0a16a4829800900aa3e2c20d8f5115c6015c0c985d10a2605ca20dc5a9087230b4732835b0fb21e7c9614009801215d2203c86b10da447c40d817300020f2a1aac3f71ab903de0fa8d9681230fdc04883ca80130ab407b80091e820154828904b233e16747e2843906063d440cd85cf00b63e2a181c04300c206ec03e42dd83ea43ba07bc00919ca3d02071c05d0101023e20e80e280b7185c10b921926e100267e280f720a23f1478282050b523d0402a843908a240ec01e80092096069c479867b0f8212ec3cf885324fa18f42f686db1d8d0026782803d20a23f141028d831b0e0ad47a8818f11e616ac33d87b709f6447c87f8f8b0426085c4e292cb00b60774004808f20210ab622a805483474da473e8091a4a24a82047c6170b4e1edc3df87c1223e43fc40f879f02de4b2c42e83cf0c760b7416d808f012214f4392851481c71a5c331405580aa038c0d1820f055a00fc05280930606410c0698e648607068c156803f0605068e51e81a283df118426a41a3855a07bc8218fc5007e068c05280930b95068e15681ef20863c147e2803f03ea026c7c581a32096069c1aa83f3080e40ec1df914d0b76251c217841b1ea110be0d382170829106e0a48061215a4c3c09344158b46173c072886b10da447c3dc8173000242021aac1a7275a40ec1fb8406800705f4001908083473e2c0fa92752076068c829868d06aa0634918435590960fcc93a84072075068e01f8d851b120d541f9840d083e101c0c681a3031e40447a8937b276613d2203c48d0b550d5601f8355031a063c04080611ea10d5692c87b7223e43fc837835b1ea239940e4930283df3c147e2855d03de3e2c20390530d22193a0f7c55d06aa412c0d3847d0c5207d47c5840720a61a4447684ad1cca0fcc209821b011640ec92c8df10b561edc29a8d4121fe215c0f788290c361112203c3552096168c0d3840707e6104c950903b10da1ee492c4407843a0d5482581a7094a4eb4230903b2132209492c43558d464fa2156ca3d05590c0e10786ab1ac60292156cf0506aa412c2d18b7d0606410c70482ad041e36146c48407084a012c2dd8947236a187c328440787fa212c26786932076414c2e485ef10da206c2468e7c86ab0d541564303855a1aac2c642ad947a38247e284151c123f14782855d055a412c18183f3080e179c31344078b4606943e08853019a4a847328b1920a50c0e78285a31c123f140d284ad0d22414c267903b26d24a8443687b90bce055a156cf051f8a179c28f903b0b5e157435184ad07e611f40d28629250237c42d587b70a6a350487f8857019a20a47328445163210bc829817d1f15038e02a82ad01c6216c8288f050606101c2ae8f050836410c0c68f8b03fe16a493a903b007a10f425a83f30796207c43e85d2896b49d481d843d1f16185c42593030d32399431b90db20a5106e16a8407a09606549788f5085df0bbc27a4303a0a23e2c0ff85a90aba106c8218407209612d41f983030fca1ad449f8f5101ca21b443185d28607106c8218f8b03fe185c0e08f510b9e0c0c40244b5a096410c8288f8b0c2e2efc42582750d6a4c0c49f84b51cc9106e7c581ff0b52185c16a904b08360fcc209903b15fa055c82984538f82214c950441b85aa412c01f8f8b095a1a7c82985c906064c0c0408e6500c2456c7a84303807e3e2c0e082751ea202948ad890885ab1ac49f440e3855a414402a855d1f8a038c16a80f7031a00fc6c28d891f160c0c825819b03623d44808806108174ecc040840b08364ef2181c617083a2ad425684a52606018434b84611cca3d4482988e7178e37da16ad0511f8a157416a90431f16467c30b830307e6114c82586bf0b3a175c3f281bb1ea1114e8218fc520a249d40ea903b0fca10f435d8bd3090e2d0433a8b788607157416a904310961afc18181d5091e2db216acfc5233e0b541f9841d0e1621c216acf8b1f8a414425684a508c2) (ReplayFast.packedGroup 6 0x169c1de861300923d7c753822f02e61f14431884d0d82210c84d81f521d6029437480931f86092c3878c0c90871dbc3b58a6090531b1c412cb630d8e2da43bb8b66903b1adc2db8147100b0e747ec86648faf174474b40078002001c3eb47ff8092028c87747d7876e1f5a3f0c77d1d091f5e1d58a5e8f7f139c293875e800f001c33d86b70b6e028c8824313a30e01f216bc31305ae345c3bc8d188f3f325c64845e58bca1dec3ba8cf28f373284651876d193506c60d88aa68c1330946808e62800f1824003867b00021adc3cd8049076e1e7a3ded18f01091e7e03e862b160608a49b18b468f3707441dd86b703a206ec0c6879b0e1216aa3cdc00904c61e6a2d5cbdd0dda41242d5900e8f374d6c004874b074e09747b9900d20123ce430c85c9199d18260038ce50cf510465ca8b650ef22e4a0ccc609181500ce3098cde8013227c6574007800e19ec0008009006606647008399833636ea0ccc1b303323d22019c0010cf6001c1cc8009809200cc125822900122d1c0b386b6801300cc114824b00121adc60586b70452092c3048b2317e2098c3b78411019a38fc7308ea71c79182660087771811002601982290496074c34283a70c121aec28f86030066074c34283a70452092c3cd849b16462fac0048be917ce2fcc5fa809b08fe43ac5f6479b8776300a385cbaf180e4afc60240338092024c05281f50066035c208cdcb1c0638147008dbb082208bc2ce86170b924dc43cf885311021de42f646ffa5ba4d4c9478d188c73478437f875e806718e402480328d8f11145c6877b173118e60248093014a07d431c86c701ae1042363c3a704ba37ac806900b1e723dcc804859d00ae3a9c3b993ae8c73024c1dd80088c6b1db45bb44119b9638146dd821704ce1f7c3ed8797044f43fc83741b198622a6a004c049014a07d40d8800902cd06c61d38deb201a402c79c8f731d4e184c11185d126e21dbc268879f0c6a18e42d38483200a10448034009801232e42db8cb70362435436391e10ebd00262db86bb0c0617e40a3800914c606c606b81b080130e4c37687090011001e113867b0002001c3d542b79cbe39647188e631c961cdc15b439980920e620d8ce030e6e381a003c049036209941db804907321adc0c687ff19724a5c12d879b26c601248a5857b240e001c317932b211a2bda0d8c399035f06c470081af201106c60d981b11bd50e660c68166844f19ec00082270e161adc1cc47ab81ae2eca1ccc0490ffe2e543cd8399076e2d923cdd02d0e6e40a239ac3991a351c2e1138b8a888b1de43be8b8e844f01240de81b9044e111427d8685074e1c4c0de86b703721c2a222c093014a07d42228deb01b6401a222c6b7074e4f341dd8caf193a123481e903f20823e042ce821d0889089e0de86b70372012411380a50126025c27d8685074e1c4c5e78b23196d089e0de81b9028e07d40af82268e170eec65b46859bd6033472642298452087410d8e6089f738040668e5c844f1adc1d986852012403480590031ee6184c10c822709f6223a342c3a70d0a1c4c65b468592c23e0c8239027043a1d345f884b7197519ee2bb80008cc7034c722441b9dfe106c77d440b80c200fc205463d807e0634315463b9b2a03546ff46378c6e36a40d98efc8c6f069c0d28e008c372c3c0d2818f1b7518261dd8bf08ba7035472e45cd807e46ea2e5c0dd207d16ae38983a7196d15d6389900c8a2b07141d9451387e646ea072c5af007a0f2c92880e489f7204c3f044d58b9217447a444c381a2397a222c5c90e260e9c2f690fd04cd0ab61568fba885f16a493f88dc8837157c38342ad819e3912106c0db019a396a0adc3b7073901562e88f57255d004e0658e448023033471e4009894a0e747ec91fa800300240ad800100222dcc10685bd1c12356c8258055031a06840b28f5100264f0202ac0090002004402a8b731c1210e422d8ac3119a40ec82581b7162600dc73e8f511042015c3d2401182b6002400080551e0a00440c682ad1c1224fc7a881952462412a17ec03f27650ab6782861d0d2601c40c98b7d05fa3d442ea8c2d214a47da008c00102b6002402a80111c123e2c49f8f511e0a083c1568e651b2e412c2e7841b268a0322156c20f0d26090c423827d0527075c1da40118022055606c904280230ab4000c15b00120154828801120960004782820b02aa312c704415580023c14105843902aa3d442178293208510be7c5843908a240ec18c822d03463992149cd6910da206c73e87348347090c34f846d1ace2adc50081091b3d055612081b7121639940678d3704f900067c58617087207fc0d18e09127e3d440ca893f1ea2173c7c581ff0c2e16748ad8e650c6e21dc43d911f21d221bc47981550bda000401c91911d520c049cc90108347167421c927f0c4d00460ad800900aa068c7a885d50d32414421c8ac31e0a3e2c30b81ff052606340c98e092392399402c808b09861f4c008842f2075004601e801085272b0c7828f8b03fe175434c82931cca3e4c3db88dd02ae382481d81db085f105c30442938d32090c149904301b238240ed889305010a4e1218ac31e0a175434c843908a211b481d86850b5615f46db41a382b6002434c80550482070c051827c82b7002402a90530346056c5b98e090526412c2178f5103421724704843908b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c70141af8d620ea42fe827904ee09c409786390ec64b9c09781af0bee1c2c0c3835301262a3486580a527ae04440238519024d06be9e1863b087a0b5c2478ced035e33a22fec3a90aef1d8c1ce43a98d6214ac1d4860323b617f42fb857702924d9413b826b1806200c1a9c3531e9a3c9c11a8e3c8aef2c94694839d04ee09c409792e701821c2c0c3866f072d0ea61d485830b164d9413a860a875314ac35883a90cf609dc138812f018218e423b85768cf71ac45928f710a5619ec135812f0c7215dc23984ef0ec919ee2958c030cd215dc23b8c2d0c5e0c945ad8f73201a08bc79c4669a0823e0411a822f1cb630b47a343538cd20d4c1178e608cdf19a411781ff1e0119a67c3823b1c7d18ee77c81ff1efd18e67c081ff1df50ea629586b1073a09e413b8271025e1c2c31c92e7030e0e5c0608477075215de665857681834b9c295851b1402024c060847309e2496a31cc12f24f2176c5468397075215dc2468631091633522bbc2d7091e121467043a9a08208ec72d43979d6607fc793408384e20e72003c3a902e6020c00080071f7e18e42ea83970aed18e63f08fbc872f16dc1cb43a982e60ea435f84a10946020c7de8fbf000215dc3d48fb90e12207438687370c72341c67846398e1a1cdc66e43a9800e0ea40b94609992e33522d5c059275d15f691993ae875702ac6a94173800205cc1d544fb832637621d3cf5f04563eda0b9c3b70002001c1d381730106001c00084fb1f7a0e743388c0310523d7c2be8e4504623eda2bec90b1dc63cb40d08dd889f71a5c7dd839d0ce203646ec80d31dc639120b9c007000205cc1db83a78ce60e720b9c3b702e50cce3b58b1e835f1dac675417381060004003826502e615dc1998fc3035e028c88441af8ce205cc2bb8fbd18060e9c7d78713082202bc0d78e44882333f4653877b19ed0e9e0dc81af27bd0cce7de8fbf0e1a1cdc0d3cd0f027a32f20b9cfd9034e05ca16bccc3198e1ddc6644265873a00020d3c1470aed063e0d3818f03363bf20d3ceb3034e3d22041c001010609941db80a3025e098c52f426585ae020c0038001066615dc1d583b7074e051c208826504b625845f884b70b86170475c83270b55129e06a8e3d031e38da199c3ab16460ccc21bc67f094e4f32199c333086e097452f443797e21de460543ab876e002216bc08305ae00021d3c5b710110b5e1db82d6872f463c302438da62222d41308b3c85a7059487682598af615f4344868a842f044474a41e58ab64dba09ac841026904de42081368107001c000808303ca19cc1db80a3025e1be412b8c0283cb020c00083b70df20e72041c3b70002001c33d8083042e19cc10d85451ff605c435f85451ff602140b880010e1207942a286710ce60b4a10dc2591805085e33886730092085c0dd8ee302f2300c2a290bd0e1201fc02f86ed10b9085e3d581af8ce202e43398147151a057c332417982f238fc10b8e3c81070edc041417984361b42041c67b000e00041ce8545217a020c0428171064e06bc39a817885a744f49b082b782223da20f2c327035e1a1427d83a70e262d9a0bccb6916ce1dac5b541718baa0e5a041c67b00020e742a290bd000e1c240bc86390d7e126c041817103ca07441d586ed184a398c3768c251d6107961ce8545217a1c2431c86bf02e208540c682b703ca469c0fa86ed0756099c61287db1f123d3c7c98e62856f06ec27d86850e6a1c4c65e8843197d05c610a8049031a39cc8dd809303ca02940fa83210dda0b4c0b8408380020e74384818d0a8a1554003808303720adc1c6811107561bb4304438d904a1a2c2c391a90e660e3475a42b7a27a0444363408380020e743848049031a1ea42a28555000e18ec8dd8083234e01fc04d801f230e1bb421b838d056e42c4088885a856f001c000868b0b0e1ccc1508531056e04441d58d008c770e742a281e50c76177473981110d160eac54b860882f30e742a290bd0e12155408b86390d7e126c05c86bb10c619bc33481790372091c02481470132024c842815f014905e60f2824502f21a1427d87132115218e08b818d073a15142aa863b03721b1c412868b2352379c271885d826a216e1d58608904b42c454b838c8d8f15149c546bb822e01242a2807f003e3da231dc39d0aaa07942ee8e730d161a148588a97074e39546be8d810e6e32f231cc3a907390836106863a8bff077c2ee935482e30eac61290491e9e173c0b8438d9af6352c697838d1b010ea634b93cc84b30ea412c86c68753096c41241738bfe1992003c173000e000433d83a91f7a18e435d47e1a19a3f0c3cdd1ed0a0a1bb235dcfbf219a43847e146399f7a3efc35d8b230c720b5a35dcfbf0dfe18e68668fc30b8218e4996400980121f84684877b1a290ea60b983a90d76463c30646bb800e19ec0de8f2d03aa37641d48b23031a05cc7e080010d761d2c16b46bb9d4e3d7a1d4c00702e619ec0008b8b03a60eec7d783a9001117962f2879a82e705cc33d86b70d762e2a40ec6ed1f851aee0e983ba82e71adc35d80010cf605cc2508495017216dc0a38665073905ce33d86b7000e00040b981d3064d05ce35b85b70d763efc7d7881d0946216c30580850bb63764796819d02e5216e35d881d09463ebc35b85b71f7e06340ea81bd1bb205ce7e08f2d0ba2050402b87a91f72) (ReplayFast.packedGroup 6 0x51413c80070142028c877815382e6001c0a282790002028c09784110d6a11440428152882309e4358808510d90f4e3f0863884cb036431c4153887202240a941458002001c051812f02e615dc34f8145048224fc13d81b70c721ca41ce8671019e0a2c34241458c12001c0b985770d3e344c34c80010146152c1328147073a1564335867304f60734212814507a634a410b916e84cb001c05181730aee0994339827b0ce2000409786990cf61a7c601887303ae3b8c342833f015e1c4c2084873800221b60518867825e1e7e31c874d81b21ca2304c00702e615dc34f86990002028c097874d0f3e06dc49f86390cf61ca41fe88670c111e7e0b9874d04de15dc34f800104ca19c4601879f09b33d1c7c0822b20490bf617e84d890cf19c43cfc79f091e12142088cf90ef232923cfc85d191e121c64846098c121e7a3a6c577000e028c0b9827b0ce60992334c4b7073915de00380a302e615dc24f86b50c062b0c000812f014218e406c874d0c561f822bbc001000e028c097843902e615dc35a84510cd2063443381b7037e070439485758cf6020c3bd83fb1cfa207c43985ef0be617242ba486782e619a4137800110c708cc60141538e5219ec1cb80830ef6173c1fd815290bb334c3be877919a919a600380a302e609ec2bb86b5092a02e404e80a10cd2052411f81351d2919a60038085014615dc050866921de022241fc8d71d2919a641480008aef000400380a3025e05cc3588ac30aee076c1378729180603643344577800215dc2da883f0739216e77281931e71210e31c80cf0d0920fe8be87648aef001c0b986b10002152c22f852b0aed20ce78081ff1f0d1d360b98ac30002001c0518729025d0a2e0338a00810718ec81a4007800e020c14586c784f209dc88946bb85fa40cc26cc3fd1bf90bf61fb83f91c010a2e04180070416012427f80010106001c105828b04de0bf219fcb571e710bf602480a50126300c11bc2370d8d0a2e0419115000d020e000800701061aec138827704f24b9c9558277025e1a7c31c827104f21a6417e8833051619c4546874d067e1362145c12f051618e2419c12f104b00fc05280930fc116ae245848d16e113661cb867b0ef61a143a685aa85170a2c2468b8f25762e4217ec12f072e19ec0448195007e0bf475f8ef7014a046c11580930abe1c2c34284d915991aee00080070d76020a40ece5d032a38da35dc6bb04ea04bc34f863904de0e743388a8d0fc3034c342477b8b3a168c77f467b8cf641123a6c3970d0a08b40678dca8d771aec1ce86732592242c018c0311d291cd681e8efb035a37fa35dc69f073a19c433986990e6a3b8c4148c031e121aec0ca8f4701a638f239ac699011220a211bc2371c7a08ac71f4237846e08c479347299b52380c0ff8dca85531b4476f82a91cfd1b4615382bf1d211b1e72b8f43045a3df235dcebf1d6608b471b46398c7240fa186c30d16aa29822fbd0471f0608d472e447b9efa3bdc0ff902885172e0c5c0876b16fd020e041800704160124145827921dd0ea65a4833f968a1ddc5a5428b81060124003820b014a024c14542d7841643ba145c00704160004145827b036e0d4c601428b800e08f6105804904de43ba0d7cf011c6e08f477b417780ba0306020807c81130ea419f40838002001c06086b5035e0854135826f04e204bc9b3936525ce020c3a5862f240217dc3428697217e0e5c16b8059007e4ec40528081004a02241f9847b0c7619ec2ce83bd0b9e35747808ebf0c26197444288830f2e437c88c81770d8207cc14582a385463b7a34bc62f0e9206222fbc12f047e472416bc8290bee0b5c1cbc3971e9519ee77e81ff1f0511ee8228eff1aba3d2a1d4c5f705af06540d08da8835f000400383a905ae06ba199ca0915a50b5e13c80c10d6a4b9c097867b0d0a0ccc317818306a604cc8c092e70c5e060c84f812f138e0b5c23d812d158911ee3b182d70a3614bc394812d024e49145658ad30c620cba199d2e70e160d4c0c181872126178405580af08f6126458d8333163911ee252847b214e1a2e28c852d1c2a0292342c5df1cbd19ee13c92e72196424c963883304661c2a304cc970c121dbc66b41af8752001c0008c03035e19ec8268f85046a397a33dc001000e0ea40d78c0304f60d4c0e085fd025e032c2efce3703fe38fa0d7c39d018209ec973809321960294088862f008e00fc0d7818b0bbe46243af466f8b4606b496d86268bfb372c70282351b2917de77e8e0103263d22119c5f704663d341158f868bef3df4815822f1e850ea6003827504ee00041ce8c0307520d4c2b8c7bf0ab218bc3b284e1107d0ea6003827700020e7460182751052027c06083a889eb1bb42e243a98c5e4b1c3158d6f05ae08ce11c82331e4d0b5e8138f43034237ea0d7c32103c5030635881af209a40fc77f8f850c320b5c13c827704e24b9c6a48f4b045e030472f84631fbe460470140c184ee4b9c138903f209a03048659093022220cc19d90290abe1d342b842d79f0a1864358903f1afe35f416b821504d609bc97383a91e9617dc72f846319be3f7c0c88e03201600fc040840d083e0bf46b284f48bef08548e48e032052064c02b874d0fad0ea613792d1227e0e7216bc2d704f6070c1d442d78d6240fc13a82d707533d2c1178c0285af30b42ed92bd1cbe)) (q (ReplayFast.packedGroup 6 0x11167968f5f045e3f0220ccfbb186e3d1a0c7c18f1e5a48cc7de417382e6186c796435384920a0e00482831052001c35291c901110a0e1a982831805104640e8e3c85071044003820f050510461a980070d4a1aac2088e3d1c7e398471b8e5b1cba174430c85a3032a1064222874b1675111632e8885088a21bc2f6441988322d8a208c0070d561a941a98411088e12a47a690471e0201642d18445275d12a61a984a91e8e3bec7c0903d00b218642d193af0ee61f5a254c46309522e14906915916f6122c5b844a988c61dd43be848f0cc2221443787970be64a7c7a4444786a62d8c20c8f471df63e0481e80590b464ebc3b890410c321f5a20cc48d090e2d7c9058b608823001c35286ab04cf034c6584003843a099c3ef87db21d243fc001440f99b2336c3bb8cd0845308a45d243e18c6e3b446ec81ad1f790ab60e383ba841b08341568dd887a706f420e80430e3d0cfe11d86130fad0b7e72f81fb1c7d0b5e2ce8d690c2e46ba009c013176d0b4e1ce86731805004e3d58012859b0fec9d48e7c856323743798d688547167402c871304764eba149c0d9207d099602f889a8443088489382b0846f34149d9925c82f305e49ef41af973a2e6c3bb81ae83cb1c4c33741af8ed62e420b9c61b09f63b42099c1931c1101ae49f862f1a9d007e09d89bc800f05cc00f806b0146001c099827d039600041da800882ef2a8c54c8777154104ce0b98001000e01ac00f800904da1ffa00fc17300d6027400f81770146001c1208187000204bc13e81c30cf606fc16a8713033204cc37f4187906e424c2a741338d0a04cc0c34177803e05cc978800100d6028c0978729003e10e4003817302ee09f40c681c3037e15d4228879e82ef0004035801f014604bc0b9823f046d007e0b981af000201ac051812f03ca19ec003801f04fa05dc0cc86ff0822068c31c82930e990796000806b014605cc0d78007003e04bc13e81db07c2068c3cf41af8002001c00f806d8466066200fc1730002001c0bb801f035e01ac051812f0d0a19ec1cb826d0e9e1bfc04481950266038477b867f025a33ec59887771651007e000806b014604bc0b9800702ee09b4306931f1b162f2404e874f0dfe12dc00f82430d0a0b4c4598264803f0004097847b072e09b446d909f0c5e1d940368a3909e6472416f8d9f0e52030c0c9801f054501b613686850fc20b4c459863880d705cc035820b009213fc0b9806b03ca072c036820b00922b0c0528093000e000437f819902660cfc78487131a1204ec59741e580d6012416b817280db01ac02481730416001c00090ef04da0022035c17300da001c0bb81e500020b341e98e6b0bba01ac13981c3037e04bc973867b05aa1a140c58713212630240c3c0ab165d01ae00382cd03ca0f4c2ee806d0952155c25683e72592061c03580230292001c00086ff0e0a47cc9cf8447081e106427a43d3859a05cc0bb81e500020f4c13981c3037e04bc33d82d50e26001c0008c0919de1bfc68a909f0c62425464343d3859a0f4c0f242cd82e601b400384a9095a0f9c0bb81e504d2090411f8bcf25fe1a2a036c00702e600040f28177059a15dc49f86ff00da09cc433406d8bba242c96481870e0a01b43b0852b0c4649222bbc173000207940bb82cd07a609cc0e0886687a7001c1e9800088374b1c849883687a715c437f42cd84d208fc16642d59ee6402c0ff8ee485a7032c39442cd87a604ba0f2c00700021bfc166817302ee0b4c0cc81e505aa09cc097867b082223b41194411800209cc097813307c21a140eb80ab067e1c4c59742d582e605dc13992e726ce4d94000812f000e12b416a86010bf634a487890cb07c31ca411bc0cb0d0907960cc81e504661c7411b42d38952000437f86250cfe146c2978e1517ad0b36003800102ee05cc166819905a60794139812f0c7220943cf42d3859a001c000817702e60b4c13981db10cd0b4e00081990dfe09f4306809f046617544048c4f001e16d41f39199046e18ac1f084e10e8e1d84779851b0a5e3da2166c00700021bfc0bb817304d209b4097936526ce1d3c25b839704ca19ec0ca841a84cb0004134812f0c72099412187e084cb18e413687650fc2138427791c907c1079613e809f0e9e08dc3158088835f09b48e480890e9d05de00380090001054e7a38f81045e41020a2c1e5101d020e04193e11e71020e041819319323b92041cda9032237aa003c00702e6051413c80a3014243bc0b98001000e0274051812f028a09e41388083093e18e40a987e1108a05dc1664153800e028c000812f0e52020c24f8264810705cc0a28279000e028405190ef000e05cc0a2815305a6028c000812f014209e438f872901061a7c4858842810719ec3bd827104f210e435a849508a20a2c04186851cfa0fec40c881f10a221f42bb81ad1dfe3c040d78ef7082218b44474577967e02bc5b744119dfe3afc30b863285a7001c0518001025e02840b9814504f2054c38f87290d6230b4421415382e6051413c80070142028c87782d302e6051413c8001000e028c09781530d321a7c338867b0c721824044872907fa2dc42438b6e85a705cc0a2827104f2001c05080a30a961044169817308221a7c34c814504f2000400380a3025e18e433d85770c134c0c3f04577825e022439483fd16e218d45ba441182e6) (ReplayFast.packedGroup 6 0xce49568c5a86731c6419c418b8fc6062a19ec11915590ce69418ae485fb293405e8aa085a31fac16842d385a62a8217ac13913550bbe32c8a8885a726f405b8a7c859b044439684c711be02643fb42ad87020c042444283894225f412dc68f1649093609c8b1084671c8c37a82f512f508c629f8a7883d713f436d853d18a1071e59389b08333151484684e30acd062e29e8742830f151489b856682f304e44d2415b827226fa08dc47908ee137c070c5190acd01b65808b0d0cb22b1a018c07714e100262d184530c4d0006000800780da00c4070823f000e046c00486930332001c07080090d26046c018806d047e019c13a839d0c5e062c2bd85e10d561a4c11f828b24a646c432840098012046e018800701c201b411f806702b61a4c355827904ee2f2c963857b0b0a1784328910f018e0314085811a82b701b401880e1047e056c48592c70c5e1bfa0adc06d0062038411f8067000e09cc37f8c33031618bc049818681c3056c01880e12391056e036803101c2242c0bc857102b505e61db806d00620384485824d000e0384466806d00620edc0338149240e4b442bd858907c212dc59d40e182f201b40188067029207ac0708a01073a3f64338862f0e92062a070c1eb01c205e4036803100ce052400380930766071c18d83d1011a153c0c586bd0b0e162422a81ed044200bc07e850c8443005c0238b9683d70024036803100ce05e4500800707660c6c0c585e10a9e494c19c41df8d8646820e4c6bb083105e6018806d0292001c1228179039207141d9803f0126002435e8455073a3f640528645096d05e60368031048a052400383b70012077c0e381b9073a3f643b284b709c213bc2dd85b90c8a109c097925702f2088442e870d1929077e018806d048a0edc0048149000e077c0f385b10d462c9433441df801201b40a480070b7a20120ccc571073900c60cc806d25e201b40cc81eb00624af42ee8d4f0c5e0a0a018c1eb0062077c1148c028063066403681c5037607240f585ff03be00c41ce419983d601b400382310466066443f8571035e1bfc35588cd04b50666119823103d6001c0cc820d119a1a8c11482cc850708a43854199846607ac114819884cf15ec141425b8e6a03640698d94846708c40f5800704661a4c107827c846748c416982ad0e9d08c60f5806d0292001c0c68013038606fc118867905fa09d4355827918060e7417785590f7e17f46a8871304ce4b9c11985fd084a096c1fd885d19290bf6118806d002606fc0e1818d03d6001c0cc800904e6193c2fe85f71aa21c4c133423180da004c0e181eb000e18742ee86931286066400482730c96193c2dd90a506a60bbc17e8f811cb608c481242ef9cba3804067903c85a71a4410641eb83d601b416982410cf20524003820f05de09bc1ce86972452190c97342ef801207ae03682d3048219e40a4827104da07ac03086970dfd07ae169826d04d209c40f580070c9e233422d8455084a1d3c39a86bb081d0b4e0f5806d000e0b4c1db88cd105248241f042ed85da0bba169c1eb042a01b400381df1fb200241ce82d30d7a0cf400981bb038a0ea4097925715761c4c84743a98c8a19040a487030fa10d562de82110ca1077e0368515002505e60ef925707f605e2156c8cd07c108ce2dd804b128e08cc328424d8c5e0e720f5c00703d61a34352824c83d70ab400381eb00d90ab603680070386072415686a304190ab6156800883bf077c6ec42ad80da070c156435388aa12b2166c3e107510a0e2c2865084cf10e422d82cd04b740dc72c82351efd08867e18b391e05077e6e581f71b5105e677c825b1f7102a601b83cc80db001c036835304ce19cc33880a902f219143218a8c82f30d4c03682670ce219cc05480070d22200c4ca866b0c3a4892054c06d000e099c346869301c2063c1a986730ce21a440bc81df168a2d0c2438fbb1cb640f477d83b91e8e02a42d182210efa15f20efc00700da099c349817905a6001c13380e100da1a3434981e1088a077c04682830d2204bc1dc925702f21874328845b01ba0d52141c5bb0b72190c1414445800e099c036869306a619cc0bc8445124e24943bb8920888b0d4c0368267000e191434889950cc9099e004800700da099c1db820f0b1a116c13e8d9708aa06641da81d71d76136421282fd85fa103a208cf7f1d0e12f47c4426786a6001c036867f0cfa11141db826d048609a46cb84470e9e099c2084447800e0edc13484550c9d111630e81470b7a171a1aacf2d1c8a3b447dd83551f71106681e8dff07f640c21a9c6ff000e0e7491b806c8627010c8a54283a332469a12dc1f71efd054600e921481c328f4003406d800e28f403683b710c60924036c0e102a201b2119d0ad2261086e00c802b02010386070826d00120546070826f04f2218a070c0e102a20924070874f01c2086c138815184660ea2070c0e102e600fc12d80072766063c0b98d4d179222cc0a884191fd234bc06a8d6c82a30544306841f24b90106020831281c3096c003820f01c22cdc2c28ff281c30384044425b850605cc124803f2766096c1a98d9f15090d4e0038283031e1a8c20c84a70cc5096e385825b08890a0e003821b0d4a1aac1388277011232c4119855f12421c2c01f8b250cca1d9432184e109de4b9c8b1808084370a0c1a98c030436))) (q (q (ReplayFast.packedGroup 6 0xcf42a48111024e132c04f809b0742156c25980691b3e1fdc1d884e309e213cc3cc9021028a162c4a88925126a2514143854e84d3491c084c0e709d20cf404f861b01360e842ad84b300d219a46cf87f70762138c27884f3021209cc3cc820b041e40840a28d5f00fa09dc5e491c7070226b413484d70e7a24e2274c4e9067b01a419e44e980d213a492a817689d313a40518af289d304ec33489bc874301a439042e985d230fa073c06901ce0cf213bd263060e284a134cb872039039e03483b50c12082c04f80a30f3209cc13482770ab2145c37680690ed232b426b80e702221fdc6cf81191abe3da431584e309e213cc28d8767010e4c1430685fd18563d52073c0a315e61bb410584d7014613a4073860f0276188c57c40e78dda0e84073820b09ad183e09d8ae08c1301a41d844d78556132c445448980f6135a232d3231bc50e0642d8dea86e33c6480f81a91c4d0cf662983b0830b1bd436d91ab22f5043e24685370fcd040e29b853514f103d653e8a9114de01dc2f488a681cf46e4617406981ce09dc07a8dbd014601a419e8103030a0dc45558aa714a22a7454086f50ee214040874371822236f42ad808d0a92230c08183d1022215240939093272a233c46888e31b7e23ba0c2c0f5067a02342a4809f0222039c13b8dbd0ab601a4461812721264e544688185119d0cf632780f4830b0dc41ba88f7142223e419e410f8e4e19fa07ac38101ce03d44ef862f02071e149e540f581ce09dc335838101ea0c6c07386690206028c0c241038aba4a1a07ac0e700d20bec191808d07a2043c07a86091daa2cac5968af515ce1dac24440f58a921e0499c80f508ca2bd4573834709f6040a232d22b068e13ec0819334821f1194191808d01ce01a43078ed5021d183e17d86098cfa28d22f9c15f0be51196191808d26720f44034813b0c11043e5258a9f146e119451084fb021d0e063078aa70c1e0e044e0467f8a6e4c6a1c0c0e704ee28fc30780a302760e02334c2771b79183e33480e704ee028c51f867f0d1628941a389bf031a183c9c887850f7a1a12345c18d0d161a343358ada8d1b0d1c4dd93910f0a1ef46a98e088d17063405b860f0f0a1ef47a0834714351a160188e088cff0bec6de867d8aba491c09d89ab22ca270a335c785076d19a607380690cd2151497993910f0a4e345238a43107a293c3848a4507ca17a438b8a488cd301a49154103850e0d1c7fa40e78cd21e64081909318aa152408881270146156c84680e709c634cc1094669831a040c327d0930645040e5508aa326321514081831b00d2193c3b487091bce15ac8c78a2317ba276c52686ed26ee29bc1a385e92091196638489b88c9f4c642ae862581460b4a1d0c3a10c4918be3178a9c874313ec1a383a08207040c51d810318aa01a432787090ed24ce45538a4f137e2aa408787928c9f040c92346258eee31fa081ca390c4a31543848769267201a417d8103135e27044e184890f25040e62a87090ed24ce42ae8069020602dc19183d10c9e20b4528464f8f3a29145299153055a140c521462580d20c8c1e88609027626bc6df89c08c13182452540f5899603d2311ca391b7e04ec598461d82762be2304ca9d137628dc3ce8a9a8a4313ec82544e982762b7a269c3470dc112261ba87f909a61222174cc3d0ed63102123c73b1c5106be30e8c6080d313a419a8c5f04d248740d78609022e049c0518c3501d2027c2938c8d21260ba417582e70a423da41238069218913a60d7860905f618943e3811d0f2a48747098e1d09c613a49928d9b0a8a193c09391ed0b02162400d88c901ce1e143038623122e244c48d890d175a0dfc51c4625835e1894327c545022e027c09383af066a18de07488748c6b02dc50346338dea1dac91c4625835e028c2ae83b70ed21e1416943b387662aa2300c509260906be31a8600830b06bc31b4183830a060c2c390c88c47188c43c8d352766226c03e46018c66189454e89bb153618043b4876b01f22a7a31bccab15651486123809318be148401786371172160489982128c6f09241238675018518ce3198635a1261892319c62f0c4a0bec09d89bf135618cc4e186f51046028c61c4633a67a26f2317c13b138118b68dc8a7c8c4b182419146239a9e347230ecc650ed6318a30dc5491c3a3a3c4874609811a0c6c08b8c8d0f65180605b80a314f517fe14f82aa8bfb2d3c62145fb8bf61ddc2fd876d18d117ee635877118cd17de9a68c488363157460a81b08be719141094447888e2a822eec1c100d5102e0e2840a882b065420a45c7808a4ec22dac4bb1db10dee39f837a83d71dac0f542b985721b421c6c1f5071915f62ce92a0851708fc14544cf88b6133a2bbc59711c915d64e2827913d5153e0c688d2858b0b143f9451588fa241a14bc593052d14365588ab889ff02fc05c91d2800f001c7e244fb8ed2001a1a9c36306a513d609e8a6289df289450c8801143d136609c89b4897b1de405b424d849a3252254c49b2799129e3bc89c088a7114c55487791555114e3b9876f154d0ce65748338888f2a8c3b58aa480c7018c86042318a7a08c2222c381154d109e09c8b1a88330dbc740440f9826056202fd08d00be44321e6c2ff18b10ece4e183a9816e2a0a1c0c9c1016e2a021bdd30721150de6420908c86a70dec1bc8ac68673) (ReplayFast.packedGroup 6 0x80483f40bf831602fc073854712ad039e06f80b90b1e16042a1897d0926192c0348714817f037c2c985810dd202e42c783c104ba039c4be90c1017e1e54325836b041e41ec7e18fcb1ed60cb44a5425d84aa062c06f85930b021ba42c789570c9201a43c1891d20fd09560c580df0ed209544bb837d01bd095605c88a504ba4e342a989788317037c2c985810dd202e400d858f0872062c12a88a504ba01a407f86510c623e9c721904f03f2059413c8fe084bb14cc4b1425592c201a421c9366805316042c7864901be02e41df801b078600a48e78497214245e459282431b1607549a7418b8872062c2a389608317037c05c88a509362c9432a818b04aa1e144b1895b12d2255466687b50da509560c580b901be126c21c85930b021ba41df858f20e241dc21e907f0ca201a44c3418ba31a037e05c83c301be3f640c5825504ba259c4b1895b12ae1b6c6dc895506ee22249eb878b0caa0d9a1bbc0df04ba25821b3c2550316037c7ec85930b021ba405c83bf20e20d9c83b883b093225ba1b3c48d0315097609e818a84ab09541ec88c9014603fc12b80b904aa1254689836706ed09562c78581279e0d9c06f878f1fb2164c2c086e920fe006c2c080a301fe3eac0ff91071e41062e4c480df0316152c4c6848112be02e41df80a307b21a2407f88c904aa0dda0c5c0df1fb225fc4c6848112be164c2c086e901720efc1e1854112ea26242bb88c904ba0ddc0c584650f1622244ca896b1e7a0f1c7ea446581720efc838843d078e41dc24c896a86ef037c7ec85930b021ba41bb84f91fc90dde3c586a71329062e06f8fd90b261604374907f1fc21e2c359899481bf037c2a384651311037e034858f0b02153c325856f0a6a03fc0c5878701be24742cb40df8b1e160432585930dd202e4689847d0922037c2ba430f86ee265a06fc99b132e26044b686f510760ddc6a084bf0caa215c42f86790fc61e9c053830f040e037a0c5c0690b1e16042a7864b0ade14d407f85471a26240423e89971302253c6a087250692062c42b45fd8e223f822cbc5930b021ba42bac36720fd15be4cc854f80d2006c01480a508cb02e424a854b164a344c232868f076d151e03493668a6b01a407f801b0052151c2a7899f13321dc429a80a48a9f01a405c801b078200a43bb876d132e268489d80a48a8f02e41e183c1131a25fc4c8848113121d14444913b132a25ac4ba847d0fdd15064c6888711fd039e05c85930b2e0f042c08c93218221a4073437d86fa02e229ac0b9078244ec4d1451187ee383a27cc6ab0d262c92269cda11181119605c83bf07821a24349925287b302e424a867516490e861d0919f1eda08047f143a3874613ea1b6cf611e5e08b4723436b9192248c034825701fd0aee80b8eab057640b21b0c361158a2f941b78be086c30d841b58c7486c32bec1b68aea825f0d841af8ad481ff04bc4fe84d32126279407f89fb07b2279c2b789e887b341ec26942c7809244241ec8c1a825f0b1c46288c7025e27cc2a480ff134e044441c8e1f13ce278c4f2890f06fe27a44fd846513f104be09789eb027a03fa1c1c6f5225d04be163812f2126269a097c9fb0706215440589e7025e3c744f189f704e213e44fc4383825e03fc6a085110706045c07f848d090e231c46289ed13de27c48ff89f68a2327a44f3812f22c222dc43089f90dbe2792274c6f50bea226427444f98dea216443084e987620bec756438389a627e41c1838901fe13e429a84bb025e044441c89e7091e158442c88611d1a27142ba8ad689a74f9c07f438397aa27ec3a580ff0aba1e1c1638abf070603c4990863287073b7407f855d025e46e45e1854b10562eec6df8ba6858f04ec07fc12f13ea27ec26989eb0a2227e407f86db0a7a13a407882c70dea468c319854705f617a41d889c50aea09b44f1838306fe3b7455f44e989d227d42a281270222269a274c9f509a627ac4fc812f016e27bc9c689f689a7134c4fc44d7823213fc3fb44d393ea27ec07f853d09fa0b1c11989e4858f27f44fa84d313d64bd42a2907b022244d409382c701e227e44fd812f01fe15e460c87cf175622b443244d393ea151499c87830fea27944f989fb025e1bb426989e888d732b43c340ff93e614441f9846b134e27dc07f8ed513d503fe282854113f604448f6805f0ae622ac09386b313ca03fc8df834d002511ae09c89eb1daa27da220c20703f63e0c7c487111ee50e868cf81f9040e3ea21c0d38507023c7c1008ecc870307f41048fa8867b0cf475782351c650cf611d822f1c690c061008e3485df22344eb42b98c5a2a82152ce4f05720aec1528e7a84d30bbc50640f5909609a2073d0011e6619da034c06901ea2a1c235844701ce01a407a846b0aba424c31240f581ea039c139d093248d09a6668848b19cd051604f906481eb03d403493e481630f9424280b081eb0cf405180e700d2424c8a391b919ce04ec58b40e780d2039c2358a3900d2039c2358aa301ea039c3ca806908d6111c073806908d62a84073854501ea044409380f10f2a01a42358aa5028a2934084c109144505162a28111191a049a07ac06901ce11ac05180f5088e028c073855d00d211ac16941098dba0c043f440f580d211ac99c8783231e042422087bd23b2183407a8aa0821301a43cc83ba81cf039c08482690c36)) (q (ReplayFast.packedGroup 6 0x29bc134826d0a7a1b6c1958827218220ac12180f109d21302156caa302522a6455083a505a6124c1348aa484db2a44526853d0db60d246e187bb145509a637a87230a06288c36e82ad14722a24056840308d2276c134826d06360ec21d2ca9905a6127453742ef89f64042168c4fb1f150b1e00582c703f207dc69f42c79ada07f469d4287905e0ce210fc3a5082207ec47590348373109424f878e8153072c0e981d103720bec0a381f5011a0f4418d888d0b4a12ec28285470152006c163926b1142087c0fa854905de141c27b82c7114249ac078876917f605342a7828714761b74518421fa092381c7e18f4f205a40e4827821f22490a1e143861d149e47a436e82d11131153e0fa888d1452153c1438c830dba4ba22a7cc6318ba1b748248e0707f640e2054cfad1fd63fb46f28f351fde02a410f8c3b1031151e1e88541868a0d44528450583ea2fec00085410a0a0b1c0fa926b114213e41d092710e1a08047f0450583ea2fec0008351068a22340fc82070a920bbc2838c77058e22842828f9707f6374a2a0c34506a2322a29ac04702462e7c8da403180622772299d00b0e22411228ac2011ec113e628284f91fb914160fc82071f410c26184850504024ba47448fae8a0b3dac7ae87111ecd13e61008f66844f447c11344d389f64142098c131142906c60d8937e8037006c8e041458036051225fc01b238504d600d8134826f006c09b44b780361c02258c01b096d12ae00d8e528933006c5e2448180361992232c01b17a1110e00d9324887f006c87c443b8036243a216c01b24c10f6600d9084878f006c92643c380364e521e0c01b261d041e00d8106823f006c08f43bf80362c821d6c01b18f50e6e00d91d086fb006c84b4379803643da1bbc01b1a510dc600d90ac86d7006c85c4369803642ea1b3c01b0b3100be00d802e866310b455e83c70c6210fa134c26915490cae4138f3702420caa196cd150bd2336a187c1f926190c267ee85fd1f690bfe2c1915c8353368c757819d1d79064610481a91be606446e041a98352064c79f42e985d23c4c0fe8fa085d308241008ec485830dc416081ab035a37e2160cdb51de90ade0fc8da2856708047b141af8bf606ba154c06922250a9e9e6839c854b272c17f830914590a0e1a991e7161909761a8834b16d1096e04e80a104ab006c1bc42538b6a2a4a10dc5f705d1084e91583450317288409d89aa82630d2451340e781ce120c2438ce681cf33d42468ce2805728cc27f4023804600ac46a40bf9a8242ac5d840a58a72140411940a3814603fa015c13d0056029401181470296471c46582ab064204e489a88be8057008c01588d4814b008c46a402b814a02fc0158139117d00ae0158019105e21d407385730d66008c3c440e78056062a05fc02312ba264c0738993014a094c499802312ba02fc4c7834d0ede1c8c1d6881510164bbc4c540e786de0da41b188fd12821f1c4a640a5814a264c4c7802312ba24cc0a5813112e6039c1b18335129904c60a380410b22160c051864b028e010401180a512ba264c4c7876f0c8e03fc3c585e681cf1f0c4c540a5828e01042a280230b2a160c05285050de2086c5c4882f125604e447d40a58b22160c2b380a51bcd037e15282a8817f0c2c4c540a588aa04c2020c21315e203fa011c595028e00ac00c85830296029401180410e1221d43788e928083008c07380a50b2a051c2c1814b075e1bac155402380d203fc052814b066a09542c881470b0613ec02080df017e008c1cd8edf03fe442c197404180d203fc052814b066a095427d81470082179a12ac351068a254a020c14700d203fc57885830b22194422a83b9089e116c3258d3902960cd405285950d421e040928733171212ac09185150962023402040eb8abe263a073c06901fe16440a3858315e24f5432540df82960cd44684023817e029403480ff068a052c19a81470056006419882c11dee0ebc159802310ea3a7205fc0a500d203fc1a28147005600640a58f6f1d7e0a9c1598f731d0e0ebc1cd887509f5029651189390f6201a407f80a5123e095c0a38019029200841a481e91e4e3afc7af82791206064c03e8dca814b01a407f81470032009c1388af1014a11549c683b91266121c247892f256224b204dc09b01fd02e62bd90b2805b146c0754029a46a412a011c4fb205d006e00d8db309a6006c81084e30a92163c2c9861b1b3e1ccc99f401b817e00b400d80230ef2265a011c02d1331006e016830f0172037c014801b0046151421d807f0b02162401686050b261ba41df907d1c5e41c41fd88d88053037c05c802901ce126c12d40e78052039c2c0858f1e2900a606f80b912fa00b412a8c7d092e00a40cc861084ab00b406f897d0b0202e48bc896d01be25f401680bf07121e244bb8d1111ea02fc4a783430b26160437483bf13020c3c221402d8172037c24d8b250cea1844016818b8a8a0ada073c0e726cd02fe05f896700d2062c073c0df0b1e16044be80e70c95062e05f854712cd02fe05f818b01be01a42c785810c9625f49b3418b817e037c3c2818a817f02fc89c89628317037c25480b881cf0a0c37c40bf81be164c2c086e90172062c12a80bf09362c94073828312fa41547d586470d2603fc0fc8fe481cf037c2c985810dd2163c4ab806901fe1e1432890551f56) (q (ReplayFast.packedGroup 6 0x1da40f5815b016e27043e182f483d7053c03189b500c607ac53c87690aba0dbc53f92f7175a11120f5c7af00c61da40a789b514fe4bdc2ae836f0f2211147958a1a8333468c0f5838b0c6506162a2806300d21e145dc8574829f20bc095c0230785018e250819900c502b62cf8da480db161c2bd826f1699018e03686f900c6430426f88aa80c7018c33a882680c7024c25080ad00c610c42a193c7262a4004779869d0d1e1a541c98689029e028c5d481e0815b10c42508509214a0f9c980866b150a10a2036c4a100da08a40a7826f015a04ac8c680a304c60d3c7dd824d136d04ae056938d136102b63a9822909424e3412f833300da053c13783d90e461bd409c8573231a296452d8a550faa02b41f284af0a7a1b6c23485510caa04ac144919d03090f6609c8753271a2992199c7790ed6299212fd38d02b62982126c485136508a697c824c80db08a4036824da71a298a114c06d25f102c6114833280db028c05884a10df21e143a9824d04be270c3b4825f018e1c8c37a806d069e26dc24281151cb501b6680806d08d22c0212fc3f30272340412f424d849a04e48c689b2849b02c437c87851a021e143a9918d04bd02c625086f90f0a1da43a980b1231a09321abcd950402364a058c0b106ae0d34512435795a2031c72d8485084d02c665f8ca716122fcc39180b084bf29945018a5914aa1dac39186f50ea908a650492b8822b42bc08a89a8829f1ffc9c684a101460c9c9e6814f0d520c3416a414fa71a053c25080a3033208a419381171156138c2a185550082110c321863f089e44ac0bf83d88453028c4558509010a4e34250842b0f3e4e3405188ab0a1210ac04284a1045236a46e581f704b23762114c0a311561424267938d085608a42508d55139a0d5c1dc867904be3b4a33cc0db1f720fe44e843578942096635493cc845322ac0a784e120b5053e4558509010a137c9c6854309421d4c9e680a304f602840a7804107721a3c92984430d4208a43e3825906ae0f82221c32516b62aea12cc9d102f212145b0414f8886058c4668259029d08a6051938d04f612844558509279a137c02083b9099e1a3c9298199045119461fb83fd1b9a07f46d5422984f60214063842b04520f8435d8b3e86af021418683270ca235541ab834f06962d4a16ac2d50cf23af41048f788cf307f41008eee885710ac531834114a110ae1a783491481002e6a2800b1afa07fc69f4247885619e41238e2e8cf31ce439e8e2a8cef1a542b5466ba49e1a5484e43a98752303a326c64d08e519a624d811a8c6b137c24d90e687530ea456a44539352283c2298634853b0f0414e46519b4e080c6eb42058cd208143288da4840b08141038da88cd337846d882031c0519965ae848b16bd19461048dd88c9f126c35093cc81c30384239464d89be439a325c1db0501191e30c808b1c210e4e0498067005d09b61c9826c8c0b07443024063a21a017403142c385863a2a29ac28306c1060e173818286af1cac29a81ad1d9d05967c6835702c9191625d88488c83156c861453583661caa28ac48d25c50d7689885bb04d90bf6011825a859b04f450b42ad8b3a173c0d085ee845708ac1568fc903f23e42156c2070a2908ae8148f7d03f63eda0b2cfc71e6208ac7b2414f829e05942db86b8829f16f40b282ac81f313ec6c240918b42024200fc14f00d2297c00f85450a69007e00f814f0145007e0a7806914be2a8c07c89bd003e2a9489a82cd14720bf451142b988aa4f320a7c2b914be053c07c89bd003e2a94474913520f6096c51c8a4d0aca3b6c1ae90288573053c07c89bd003e2a94474879509f6096c15c414f81f226f400f8aa5029e2a8c1a4907b149914d609e8a98829f2a8c0348a5f069a288a07cc13b153214d43208a39154601a400f8aa50f0603e4526834915424ce45488a870db60c6c51186ed02c2053c4ed46419542007c552813b153214d455185450fea29343ce8a228a6b04e452f401f803e297c59988e90a6a2a64316c3c3105d14d629a801f95461d2c08488e90c5a096c00f462d8e9604243b6855d057114d609e8a5e83eb07d429a412183ea048217fc1f521e505160fa82fe81ff051407f45f38be603fa034c06901fd099e0fa82668c4b07d48df462383ea4b9a30ec1f525a9186e0fa87068c2307d45fd460f83ea347a304cc4d01fd18160fa88a28bfb07d456745fb83ea43aa2fbc1f5221116d60fa893c8b4b07d450e459983ea2cda147c1f5051d165e0fa893688cb119407f459583ea32d22c9c1f52445163e0fa8a8c8b1307d4326458183ea35622bbc1f51a5515d60fa925a8adf07d4423456783ea309a2afc1f52745154e0fa93648a9f07d4934410d83ea04321efc3df01fd151e0fa92d68a0b07d46a1450383ea4402274c1f524d513060fa91a688af07d422b444383ea43b2208c1f521b1100e0fa9122874b07d42d24211842203fa0aec15d01fd0cae0fa91068417082c07f420f841e03fa04fc09f01fd058e0fa816282cb07d40b2427b83ea09ea13ec1f504f909fe0fa827e85a7190407f427584ea03fa135c26b01fd0ab632380fe84db07d4328415f82be03fa134c64501fd04262238a9904d22a844de88e9154a2a8c76e882f08862934078810884d32a642a282ad0ace142427b84df0ae604a403480ff15420b4c5528aa31522) (ReplayFast.packedGroup 6 0x34e407a85b9024a47845cf82fe81eb0134034808301ea1a9c1dc86a10f0a05a42dc828f058e34e428e852f03ea043421c845b0c7e08dc00d82c524ae045c07b82131e023be474f8090821b16e4136806881eb0134034808302d2159422d810d0c3e03d41638d3903ea159c2649318849b01341d8416982d20d8c98c8169809a05a41d841a99116006a0b4c069009a020c35092570f0a05a40d480f7831a495c10983e1246603dc8c041a980d2317c19a8c3510561b3c841801b05ce18bc2868351246505a63c2816918be0cd461a882b0d9e420c18d928682d30bec03487810f0a4a1c1e8831b0c5e491c915821324961b7445e8807205903de030850c81eb11742b240b5a44e094a041c041009b01340d483af00d20bcc15783a501061e0405a87f7211a138c27880f7071205a431280f5007e466a0b4d08d09e204442a58431221e1d6c46f40f78b1a051412d40b58aae02d41c9858d028a152c21880a123be11d43ad84e507de07d41cd40b584fa155c04990cb150a20dc032862307de078c2a58431221e175407b875d001605a422f408386b202d41d28301009a06a41d7806904fa1aa40c583890fba0e2c0498a85106e020a05ac301055e01340d483af00d21fdc84980b506b209f48e4824d0d52062c04187a086b309e41ac43a585e61acc3c383a50d660bcc98c87f7211a068c2798766874b146c297812702561acc179931886030abc17981a9243a317c61a8cad105614ac39883c306020c443598786862311d423b83ed0d3a1a0a180c0930f0e1a743598ff8855f01a40d482af0f020bcc18842af809a06a418083590d6601a4157806907270e2c1c442af855e163a1c5c0d303210d66179878686230c442c7835886230abc1ac430185e61aa43c342f38f0a0d8a157c0c71006096a026c6c7009a051c1b1816f84b64c62098ce231c0208046e840e780ae0b6418882af02dd013651e814700d201340738add074a0124311862506e20eb409385450601039e034801700d20aa40db83af05e6013456e82a10afe4542026c2a9036e0ebc03484e9009a039c17990fb01d22ea4848810081cf01a407381310669039e03484e907160aa40db81a90996039c3c1861b065e2bfc6418c810dba3082073c069009a051c07386250759039e0d4838b0ed2039c36283b281cf01a40268625176a009404b80e70c220402073c0690352039c79b915081cf039c5e78f8d20be0804812438b80d201241c586250fed0e2e2ae846b009201a45da80250aba45442bf82a106033b6c23740e788fa039c85180f4835309c400f419d8fca2a62037c4df09c601ba0c5c18b08f5064671d85df04120c02041c2d50106064419881a9033a080475b43898c720e2410082091d850e267ce81fd1e1d0d663fb93188663368c1008db086030c0471d43239eee40240fe88cd1dd906160c2855d06460ed43848359030a01a4046833106de0df621b827c86df1d94623876286b30d641db43638aba0c8a1acc783066306142ae810886471e0c08443079f4a41340fe8f1a85d32ffc58f80af15a908c6721820104123b2a0c2c785030a0ed2102c2e90cf506161838ed5011a4e443c28063030a2ef49e687bd0646081413886b106b2031c4ef80b100ee17a46cc420580d208c4198826100ee17a46ef86a30bfa0812198c08d13bd08c623e808d00d208c41b1824700ee142c4e989d50db60cc21b1c08d0c521a8c1b180770a16274c36d927a86c701a41b1835100350c8e3c28ed5011a1ef49e68bbd030a0c1c9c8832306b20eda1b1ce011c121c34703435984e21aac0638247140a0eac28586db1cc639d439d8e7686474e4453943079daa1bb2166c61100d1006e16683630035005e012801717690bd616e8163002e0d6213bc2011d5d099e17a85e68317062c10081fd1e0d062e76082091f2104c622b81058afe420a00dc18b059a0414406801b0222145c2ad836f00d20df418381310f2609e41dd86a126aa16142c382670e662e7a098c2cd020a20344ff836f06460b340348a251392285409882770f590e0e67f8c20860f0b341be804104f20dbc034832305aa284c939830713910df61668069020a27fc12b82a904f20f4451e84090bee0c24512436fa126062c1668363a7220d8c76a878500d24f34513847d0c6213ba1b1c06314350b361668a1685eb28f41d04105a12609c43c983b08037044401187811b3e1c6c082801b1ed10b361668a21029e0bd2166c38905990d361a7834118450cce3119180865b1dcc1c142eb84ea17ca110c0490441067e1968b9480db162c03640a9815201a205dc19f017509de0c68276859f00f4454428982920e4a142c2eb0d99097e90e837c846f052c365836680b707ec02d41f78336175a001c1f7000507760ee8236849b08fc20d42338452053c97c42298452053c031855d049a04e43a58453136a39044d54229827207ac0a78545217a1dbc114826b04660d344d542338ede3f14791876f1f8a443402e887084530d3c1318fc504de354c6a341eb845215743b481eb049a02dc0a789aa845309340a781eb0ed2018c2ae82290a7613f41198444845309342ae876903d602dc114814f13820c2c391853f069a1b744b88233115a13dc61a83350fda26e4397828521a20b3a126c14f02b508a60a781eb0ed215740ad80b704520d8c4d742298aba))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8a162c03f01260b121bfc11925110d660309392862708d41ad8463178e1982155c1d1062509ae2c185910c920a9a123c4e123b9067e11982e8830b018c00b410d860e020c384810d00d2454415c8185048e02340188063033d091e034810d22a2020c155888b008e18da0c2c0830f3500c6034818500621ef4110419f80d20e04037909d010a1834123820506b209ac3b5819e8573020c15c410d821a01a430883bb02c1043608680f7004615ec2bf83af0106150c03482a50ad5043604183c30e1215142bf837f0dda17141e08063021a04921e1c7090a8a15a4698856a8783020c38485690c1a0eee04680f4876b1aac35488948763305c6d643af893203da19bc337183a0d2461443ad92920d244b2421384aa084a1d5c3ab1c1a415c1fd905c87570eac70583fd20b10eae1fc85108753020c3c5439d86a20c1a1c9cf6504023eea041c04d01060ec21b1c39d0725020e0268083008201240348363022e02a416e4363809a020c02083a900d20124093854906c50ea603481230b26023418d80a901fa1fea1d2c1f91ba50c3e06e8fbe86130c241ce8441061e14ca1c9d2e907263f821ced2e9040e07e47d3439384023daa041c0f705fa020a09dc13b151d020e51e80828717019c865437fa1a6049c0748f6885970b241658efe86e7010c1714357827a273a1a9c61703ed0d061f7811e8663075c13d43238d32192a037c78300dd0c7e35781d915910b0e1618fb0863b1abc3ab43078036288a13dc27b000a2b22160c36105060d7c1a983a8854f051c02042a588aa1592138c4bf109d08f604e83c0800b08f4002426f9aaa08cc135c9e114e9097672f843d1cb1085e024862482c70c1c1b7820104123b22002c16304e23a5410b90930fe2001212ccb71091a2db210bc2170d6609ac35480d90711085e0b18271042e09bc13586a904b209c40b1825d000a462c74a425d84de09c413581630d5208848c0803f004220fa12cd1c90441058e138814f02c609643b480630aba071c031855d04660eca12cc16304de09ac0318623230215140a78271217a4f34355849b252606441108d550466278434042218e520cc410481fd1ba5062627084df2661058e135827104de0f141928b5b05aa1aac12c40df9706122c5bb402d872213ea002c005029e00b2002c0df000a1aa4135827104de006c18e82a505a90016002908d0059001606f8271000a0e741c0826a800b13c4271818901be058c135827104de1a9435585bb0c86458c042839d064a2d6c1608df9000a4064690418984e209bc00d831d054a1e2c17740df84de09c413581630b7a0e743c5832516b6408a016c23d02c615fc2bd826b04de00b434985b90c86188c0c4801b04421894128402d854e058c2bf802d04da17fc00d402d863e09ac138826f005a1acc12e402d82c616fc135827101be00b40c58c350671037e00b80df0246323419c818a81bf006c8b880de863f09ac138826f06460a9c18f8b5b04b20b5218fc32306821a740b180630b0615ec135826f002e01243128d71063d0d069e6832389361a7c031816304d609bc2bd831f8c464a4c728425d87020b5400d825d09f50c6672e8e3d06ae449472c42a784e20c7a147c0d3071106861a0834f18f2121c641414d829a0c640d0833084ef0d041a7895282c709c41378b5b064a09dc35486ab02c64f34177416384d609bc1388b5b064a058c1bf827706e60c8c35586a9042a0e2c147855309620a9a147c6a907161a4c21c806308b60e74414874b07263af47788ee9028618642e483bd07ee168432e888510de43d486f85eb07921b04322828e872706540fe81ad1e4a4bc46e4438b9ef607f477a427784de09dc135437f84d609bc352827782c60b520a6c20903fa053410281ad1ba506860d0827686fb13ec77d86b31e090dce16a86ab200e3bac0fe8f7486df20cc183425d86960d441e6825c800b00146aa85150bca37e2002c0851aaa001218cceb71e2606846d842cd9a2a09e465e41ed809a157a05cd045063240d2037ca8700d20b3403781ec8063463c018406f950e1c24046836f00de01a41be869f279901be1b98a8700de02e484e854300c60ae43ca806906de1c246f3856b0316359c046937703224904102437380de02e40f6c2b9008102e602481ec80df0dcc2498583213a150c03182b9150e1e540348559076e0dbc3848de71ace02e404684dd09c2138c120925f010a01bc1bf8205031649040c8437f8e12023403480490b260e6a166c2cd00920d8e04682dc86b300c4123c247033e04c215cc2b901ed0cde1a88c7281bf037c72743019f7237647de83191e590bfe04280c71a0235546ca42f380c6007a162c05d005d0996294826506e10ade2a686fb06fe1db48f2916a855f16742e7805a853f0a7c6c6417582ea0cda14fc2071ae50a3e343828f1e421c4c78b428f8e221c3c78c426d835203a4129c2ab0035093627d905483db0cac03440f780d2154c07a80f7075e07b41e185650d564f340008169003508de6d781fd1ba107b656e80690aca0bfc00b8a3d0b02006c1508e9282d30d44317410d808e01a400b887481ef008c0868a3d076e0f0c04140ad815a080c07b41259d26006a086c069147a005c17f856500361604749829f2126020c1db40f7856e369207ac24d0769020e0b481ed009a01a40418169058e) (ReplayFast.packedGroup 6 0x1f341c6854710a60744822900b051a17dc82741939f0a003c0d2800f0092046470181cf036e3d2c11780cb1cbe024c1058bb5010210e405c4119801e073408c417f82fe06340d2800e82ff06347df817f1c0606cc0f58609208905fe0078fbf02fe397c0c68303010a3d2c0cd9045083a084a0bfc00f02fe380c0c681931f7e0696123820a832706340d98b8b208905fe007818d008618aa08cc259007309ec105400f9dfe076c00780390232380c02e818d1afa35fc55a9045032a06ac11a8f4a823306b40d281930541041e08c838a807300e40204079892246ea022c0d71c0500e603c80391c06003c0ed8eff020e01a412887b70f823e1442982271e9605240338c2d051641142d185c9008a06fc13a900b03ca41440bf85f12516402c0348497256629520bfc09307e60fec81a845100960f7414e84ac808b0a048638044820f08ec13f855f09a6018c24d858e80f33bfc01c8e03006a003c0ed813f042a08fc7a58f850ba24abc30c80930f8a1ee41288081206a0ef42d7884d02b21b04011823b00f224ec13d900b03c63b5c15f85b31d4a011c841838721a6041c0bf825e80f33bfc10a80391c06076c11f8f4b255e1f143dc800f04a2020411d87cd10261f2c3d18f850c3240a403c9051111e41140ec857680f340d402b8035009a0c7c82283fb00f10206228804b0c4900e60ed8039051d011624d84d280733bfc0ed93991d4a00e41388331001e01141f9841d208a168c2e486fc808b075c981400f83b63bfc81f82931c06017414a863d007609c49cc81d7001e0cc475290450072168c2e490cf0f82214c2f783f307ee0204022903480770c3c81f400f9dfe4e64752803904e20cc46be8d7f1a0a06bc81a85af007e4c0c0ee83f304624144357800f209e0b2c8f8803a85433efc8228c2d1e950a560ed82931c060a3e805830704e73bfc76b82bf00463a9407482c484b708bc95787cb0f46186402b8079090a0152128c62702ae411428f9034846b102c805421381aa40fa0edc1db09863efa0edce5f1dfe35f46bf80711c0600fc12d8f8506b61f4c874879703b640fc11a821304a23d2c15a932f08164114209900b0b4640d40d5803d2101084e0c681c10425094694f81951166411211ac6b304ea134c251808483b7096c72f8f8506b61f6440982350c3201c470184631aae41140ed80050cbe0d642e88f4a83b701c4701825b1f0a397c1ad87d91026355c82281db0fa643a4138803f1dfe35f46bf828104a2176c966932f081a107c20b82ed206a003c49d82ce84a31954128425b80e2380c1388e5f04f6096c0c681c1207e3d2c66f86191f0909c6026825909a609e42ae806f0211096e0388e031cbe3bfc09f850504f60cc4822818d0382402c2d185c91e964a7c3e2911904b6005c3118f850b8e1864323903506520ef401e884d1dc21b041508ed684b7063472f8f4b253e1f1440d900b1dfe10e42289035007a0f2c3a88ee107e612ec15f88351d4901c60388e5f0196380a12cc04d0f7a134a123c27b0477013408684d2835f105c93b831d035d08c63b4856d09f5084e94f8f4a84134f3426941eb8366069482285031dfd07a63d48a69048e44420d7c89509a5069e34986a90ebd00b6016853482db3c4482181fd1f3d058e2d58259091e2dea0a6c2df1c8900de0248a3d0bee0b74204832b1752063482490450afe166c819814d03962d640db90091c023d2401b80cb1cb900de01b80d9207a058c41083bd0c4a068c21c8f83208e421c1e78617045e3a8c5d092af0db21b0c36a87c91fde1ff418a908282c7015c3e680cb1cba068c7c1929d208d05362048a3d01d741147de81fb1f0502c62e784070bdd017e041878e802b005402086b3000a0e2402f80ab81b2034c1108ee30321017e00a80410d3a1acc1c48025013a001421893d71ff2036402f8220804b0104012862503220054359828e804b010400a86b30049007600e8388802b010400a80ab070213ec11887390162088406c83890d62081438681a6816309ec19881db05aa08141cf8713059902ae05593d300c602ac311814f002a010400280b121960e2424d80ea81630e240a780630c460014865849b01620642075c191070234043bc8ad08157053c00a80630aba1da40e3877f0ed2018c0a7855d03d60eca03bcbf517e61dac5fb4027852a315200ac077008200c4358804d07120e0427d82310e72009c0758014804f010403b86b1004b0e2401f801d81b2088200ac077008200143588699009a00c41c084fb04621ce400a8bb504b618ba00ac1630712010400e8015004a009c04993931ae206442318bfd067a08ec11a82091e5101de0208205000a013413c8381006213ec0a68231003a005401280270126025c3868739032230345cc80ab015e2cd467e82710102337403b82208063010413c804d00c600c20a6c041009a0e0413c820509f60eec118870d0e722e640a692f102da08240ca81fd1e5105b601f804104f22e640028c0d009a0e0427d81af040207a475b8c8b195a05b20d7c04104f22e640028c0d04263abc0b6c041009a0e040b68273035d084e020827917320014606899d009a0e0427d85dd1d5e05b4633933d042505361108041009a0e0427d814d019603640c88389092a0a2a0a6c14d04090eee020804d0702154c5da804b0b8a12040d843af87f6)) (q (ReplayFast.packedGroup 6 0x29440418069144e0d140004071a3024724010813480df01bc1d28de080df08041038dc680d740f47cd81fd1e19016e22a8040809f053c576404d9fb607e47cf4011802238fc06a8f80802301240c6804f1e8e004406a804c809f013c2e9903c809f003c30b859d0b9e07dc02d915b07e610e472d83df04b9013671e81b51b2901161d38f2c801300ec007874b008a0024026804f0f02004c8ab869d251609ec064827b011e01ac7028d951bfe0c4c6e5406b84f606b431387c110a601ac7308e5b07fa15f2035c06b019e4102035c27b0c4e1edc42886130b921974057865a809f00ec000404d809a00240278045007613ec3a5804100d61a743c0928b017201bc71e8f4d1e8e0c4c793406f8ab2353c95e87050af6161c2f086ef0a36149c037829105da0bc4129889d0dd101be03080c1274a46a4037406b89f601ac7a8404d810e0104004803b09f6003c038804d1cca412c1c085cf0a1e0b42026c0710012013c022803b09f61d2c007869d0f024a2c05c808f0b9e038c0268e610a1e3e1a026c04d1cb638fc1178b45091e1052071ce37009a3c02043c03b09f6010403880870d3a00ec27d8071010e0024022874b017201a4945808f032a03261be8e371e020c4c75f408f9cba411c81e83131f05021e0f88f0480e30024022803b09f61d2c35786b10d32414c732904301720c4c7c54009808200ec0278009011e032402284fb0e96003c05c806901c63b8c230808702d63c1482993a1032a01c49cc904b110a3aa487492b5102e415488e8e8281c705ac04486af02663c12064c16b09f619c4064869d0d323c140ca8520811f00240278045007613ec047867112163d4434e80c99dc605ca047c0410012013c022803b09f602e40648069010f431c35791c901c60222004c04f008a00ec27d8041010e02e4034808f0192431c35791c901c63acc7a68f471e9236ec1fe800881c74b1c5e5828b24f214ac8de40c98ae23d4205cc27b0f020e02047c087008200ec27d874b001e023c05c847d0d661ac41be90531c12148430988dd085e1edc3e0843910a2214c03881ef055902e60478087008200ec27d874b001e038c35780b90192184c02987d7045e3afc30987d7045e372c30987d7045e237421787b710a201c42418f8081c7414c7048ea71f1503260478087009e1d2c0078a0108c202e4038888511061e5c88c906f1f023afc7c182b11b9502e67809041208e0ac470240718c2601c2047c0452391021e020804f008a00ec27d800f0ce21a7434c869f12163c141c0852120863d441588c8480e3174432d406f824a0b9c0d44045808a013e0028040809b016419f40458082010e13a82790086063401d84fb0e96003c1c0869d25161abc1b78389040a184c2ce85c9008a08841fe857d10d6214432e865b08c606441458397096a08e47be4045801e184c0c681c11dc6064466f8396808700ec27d867100864bac020827904ea154c00b838103224a2c6b8803f0712033c1104043808609d402040438ce211840c6803b09f61d2c007836f00820e0430986b30d5e0e2410285c90cb62214437857d07e60ff42e682208077010c09c85451ff6053c4d9814f00762294031804d162a122c022404d890a01163bf90430a8a3fec03187091a6231bc81d404380de053c031855d038e00ee03788a5029e15147fd803b001e1dfc531806314ae1cdc4d88a5914aa136c41885f5157a39e201dc14f02b61de497c400f80863efc2618043008200ec007904d009a134c34d88ed008611447398f4b01263efc8148f85043211b421c82a7008a02e4701837f0589011601d800f209a010c7df808f008901360218fbf0986010c153862d0076003c826846d00863efc0499289008900ee01d8043801e4134021804d09a64f342ae806f0d3e042201cc1cb0071010e007904d1f0a010c7a5804f04f606340388e5f01a6032c116903f1c061a7c282803f066209fc822900b0b9e40a4064812d072a0b643e48811070a0cbc0a584d7160d01c6027800f209a068c2b7869d0411013e0218f4b001e41340388e03009e40fc0698e5f00ba090c500808704ea1a7498182e109a5021e0218f4b001e41340388e03009e40fc0698e5f01c641142e7820b1dfe168c1218087007e0a040eb900b04e648ec3e088530a2617bc82240e384860c8a043c00f209a06340ca82810d324112027c20b1dfe003c8268f85010e397c0278085083a104c8228aef2069013e77f818d03ae3e4c693900b0f6e24ec15f81571d4a40d4209804e810f0174121846d140101c6007904d1afa35fc06c80cb207e397c34f80a311da195c043918e8087003c826893f1c06010c73980708087003c826893f0526380a007c00f207e010c08c80d91c05010e7df85cb001f003c701819301ae3efa007c1931f7e130c32a800f0086038a058c5a10161010e0348043028e024c10b91bb249e095494440e3801e010c0be91bb0326003c07181d5208a066c7a5817d1f7e3e1410e861902fe0fcc20981a481c7066c7a5817d00ba064c7df8f85043a1864007804302fe038c55a83f3082641140d2d0350b4202c40fb8439042d066e181800e82fb064c7c2800f00863efc0bf8e5f0116066c7a581bb0e3e0f4c1f98413208a40d42d092a110d643fc2d2817c8337397c7df8f850c3205fc007865502d6174474d824b22b6) (ReplayFast.packedGroup 6 0x21c0248623176a047c21a844b02a20f1c3d4820d0b8217ec1b1801b069605f2018c031007106e60188356836b00c418f41b380620cda0d7c03105fd06ae018830c835300c40dc41a78062165a0d2c031050506860188360833700c427a419980620dea0c9c031038d06260188400830f00c4680418580620d920c1c0310b290606018857682ff00c42b7417d806230920bdc031225905d6018895882e300c45b1416f806225720b5c03104f505a6018827e82cf00c452c416580622c020aec0311949056e0188a5a82af00c4659414b806232f20a4c03116d505160188a56826700c4530412d8062298a092c03114b9046e0188a64823300c463841098062290207fc03118d903ee018832681c700c43c640e180622fba06fc031140503560188b08815f00c458240ad80622c2a055c0311361021e03b8003093601fc35c86670022051c043815f02ba02ac23a8341078d02ae00880770006126c03f86b90cda051c043815f06d614b419d408780ee126c04383e70a1243942104087806202f403f8077093622940318085010e00342f49341193e08cc541400d8062229424d8063020a003406f82330cc9021e24d88a5020a377c6cc80d51c3101fe24d88a50022001403f817500c615540248467041501fe295873108ea0c4490d40118022126c334869d0ad5004603b800309361ae433a86bf0ed222940318011006215740c382c10455004603b800309361ae433a806300224bec3d480bd114a126c031855d030e02140134011a5f600c403187a9017a006c03b800309361ae433a82eb0cda1afc3b488a50aba061c1608573004e1bb40da82ab106a0b0c057801080ef00c424d8147114a018c2aa85b725f601fc03b80870a4a14ac2968435086602b42fc81d303aa073c1b3804908ce15cc0c386ed067602ac8c380e1071e0ce46128ad88157073c05540ad8b6e182c0b885d908f102ae01885b7028e229424d81d303aa083400d86ed015e0a1c25b80ff05f1021e24d847708ea1a5490d4077893619dc24d8077012615cc0a78ef3278e14b47b4407f837a038a03bc0050cea01240b381bd0491000e3278002804f00c40e480270755000e24d80032799009e16083910a69000e34786a9004e4c4c24d8063099e000c05683550c421932001c0270d1e1aa4452849b042201dc049807f0c6a11cc28c852b0a5a027c0a785730156049c001808708ca461c070c6ed052d021e2f181890715000e01880ab0936009c9898573029e027c34788a50d52084403f80770126133c00184651092021c2f1832500ce09b40c040038062053c98988a50b0e04240f3920716b6041443c8da71bae37d46f68dc902f216bc00140ab89361a3c31a80e0810f07840bd838a80ff00c40a4919310f224544828229123101de24d868f0235009e24d803f004e1a3c03b80270d1e01fc1348063093615cc8bc407f807e018c04a862522b1009e24d8063112a01fc0139179012a084203fc58304d206141628bf9012901de03f91bb07de11e2013c49b112a018c8bc80fb012a0b4c107849b0d7a19b401f889500c645e405e8085237601fc8e581c5029e00841b38077004e021a03bc031241e2294031855d01560b041b0807706be0a0a055d20f0936229405580771f9a39b406a906081570db4055822480ef00c403b823318221de460740ab82ca0db41fb80d51ccd025603184c0801700c4005852f0a5a14a428e80630c823a52016cba900620254031878b08b6001404a800b00c600c4297852d0a5214743208117070200b40c540958016025422d81470012045c08c4095824a002c29780950b7618fc1bc81a6812b025433880310016114409280050a5e14b4294851d00c61904063811717520e2400481910342340204ac00b012a114409280050a5e14b4294851d0c823fe45d480ab0711049622d8ba90081046601882770759002e5d4845b002a116400584c5024d002e22d8015001616fc36486f08017116c08c817500150466226845900c614c4018855b1d29043627d8758820b00c413740ad815a03de21280bc81eb10c48ed80bc81c74c245a885db0b6e0d9a05ec0f5148603dc539830701c629c405e8a2e81c7038c89a810481eb041490e862d01e904260188320820b26cc09c80f681c729d40188a7301ea1d2c08287890e1203dc538813901c503d607a80f6820b03dc11980f481f308cc00f40f78062295207ac13d14d903c6018878f000103a601888f1098e1e3c34e8321071d038e3ea877914d626cc36d882f01e206642bc8a750bea44d444c8f3b145d03267dd8dd907f23ee2056c3b924ae0ff405681c881833d641fd8f52817300c44e740af85760af41648e98810f045c1b440839efe096c7a2406985e62a02028ce950063020c01882b9006203dc0348051028a05ba028c03101ea03dc0318087013a02842a5882b266e190c90e8335076e30d407482850d261a9413c836b03060fc4017403180a201a41c080af00d20144018808709f6317c656821b087605a2057c05100d20e04057810d010d02be6568446812300f4048405180a20aa2054c29f01f102366ba8d89040e363a028c08d066a03d418d8050811b02a407a405180d22ea420182f5011a152402884cd020a0caa047c38306a20d1464140878106021c034808f06920002047c08700d200041a88a14810f))) (q (q (ReplayFast.packedGroup 6 0x15940338001005a133c22d8006805b00b403340338126018c001814f0c46030a016c00108aa004c01d8061017a001c1528000802711543518564800f1a9c25180068003004c0198041005a16d40228061017a019c10b849d03520002022c0670102004a019c041005a16d4033803b010205340668032805b0104007802d0026035c2048041042e10e40338081008a00ec180402d805a3762021cf7f07f23e0201dc07f0076035c02184550065010e2b28032807700ec0318003029e188c9498012807713ec03f80d71c121a9c019c00f005b07ec6e54025893e02f2003c4fb000e38242f380cd042e399200ac21502d607b40b486ab0086005401280030946053c059858f017a027c6ca4025842a07b40b486ab09f60e0200ac49f00c6043405e400d801a1acc00a800d0d361acc01280030026053c4984025804a00b4012800d0d661a9c007869b00660fcc06b803a804b003435986a7001e1a6c6ec8f2d1f823d7c117802480c337640308fbc80ab3e0c1fd8f7e805b0034228849f017a026434d80fb044610e4353800f0d660094016403b9bb236ec7008dcb0b3a07ec1a94033817a1ea4252809901f6118430984d5006637646e582231bee204c0fd937080670154268822f1ebd009630980570fae1d2c1d4400d801a01fc106804b0126009451e81470b861ae401987a914d224a42838429112213c41f5811301fa4d84077843f0d962aba019c07f147a003c21c800b005a00cc7de8f2d1f760b5c7af403381b63d1c81e82af1f0100b66ec8dbb1c020abc6e54025801a00560f0803e801b1a74354800d02d6003c00a83f300ea003c06c80b8802b00340b580a3004a003403f83dd005a225400a402d80fe00941ee800d000a1a742b981631bfe054c5024025809601fa00ac4fb02c6410a006c07f04ea00b4006804b0f5247bc8948014801b01fc13a802d001a29a48a688af00490036283842909d61224372807f07ae0f542598275005a154c5da894706e242241bb835d231a01fc13a84fb001a0ea41c0400d975209d2004c00505f60224006800900fe00ec34e86a9001e02140b5802d03c629a43d482e507e602ec2c780330136033c73040bb9bfe02e67a39041207a16746548f80810b0034004803b04ea00fa03acdbb1c0238142be886b044e372a01dc4fb02aa3822004c00d09f6022417d847d0d661aac34f85211c123d44007905300ae002413a81e3007615f4435911f017640ba01dc3f3021a00b43d44009801e16742e784fb1c12015c6c1816b00760ffc03a83f504160df4004866f198202146f4830505b605c415b81488077167427d8e0919523e2a006c03b001902ce001819f030d026e0678e3d1cba167425a8e3e806736ec7028dff0066365201dc03b01121acc03f806305f60fcc3d481e3035500ee001806301120bec0028545029e42f406380bd01361ea40f181af046602cc01d810505d23652059c063076a0f6a04dc005018e022403f875901321aac34f800f01f6026c08a809f9cba0fec72c409b9c020a8c6ca4089800a1a9435886990112003c001809b1b7638146ff861319be36540a780c681371a94357803b0d6222540318005013609d40e78603002a02f48f18003029e04540638e5b07f2396204dc6150209022635784fb1c121abc27d86b102a902162e78195016501c60678e3e809f0374331403f82a2007c01f8173013e026c027808500e24634028404f803e02e401f815102e6026c04f804f0d660014357820b011203246ff80d31b2a041c14440c981b23bec0d6903c817302e40a780c8809f013c033c15f0311013e00982a70d5a05f406b8e0102f2035c0a7804f0172019c1cc417d854e37640bc803b094604120bcc25500a105ce0b583330026085c0204151803e018c02880a3014202740b5800b00e205441308263037205c20a8cdd91f7203647dd849f0d5a02f41fd8fbc819306e44ec403f819205f401f801280c30fec7dc403f82fa23348c0808500c205440c7841d083e4df401f807121ce01420a8d37d007e01c405c40c9819205f446691c907c24b4c0b940c9a3920544064914d08b6012c2dd8947017212cc2ad8111226503260be809302a2032422a8185013e09ac12a80b982f202e20c2c1510ac903260be8151019202f421285b1030a028c0d381899f7603646ec4185819202f4212818508460fa430341858a1206740dc81891f7505f60b5820e819303240afc0dd01ae37fa0a8c1510d52057c06e80d9239237620afc1510d521a9c7dd80d7239237fa0a8c6a90d4e054406e80d11cb505463318fba823f3eec7de83f71f7103ee702903707f6411a04ccdbb1e8a0fec7a440959f720acc7e94087830a08aa03fc425039202f203dc1b30a820d3203bc5090ad901961fd80bc807301ec05e40278ad202f2008d36b0179000e001800da31a02f2001c3f3002200340018041012a09d40424011893615cc24d80630022476402583e70c010046376800d0006010400884a90d3a1abc8e780bd000a229424d80630aba026c0a78ff9004e14ac61a4011801a000c00a400d8a8a051c00188a50936018c2aa855d00ee004401c807f04161ae40a78667013211c48658a850716019498981e9017a009c08b83c702be03ec0cb800c80ff001480a40398022018c10b401180ee126c0a3800300c6004403f86b90cce) (ReplayFast.packedGroup 6 0xb400580250d621acc3558b59000200dc1008f99075e3752006c05b001a012402d400d85c60034000806700be11440fc8207003e015c7cb405f88a200340338095003e015e0318025005a0fec1d086ad0099010e01680e30741003622a805b0a8e020c03b800d004a015c02f400d81421154153808300f2027409a805b0a8e01dc228854b05ee07440428127022e01bc00680870e0a153c01e806b099a0d8c1a48563043e010a042c05b09d2115418482f3248d01e605080791dc5020e1798455005a0e8434d801e8103003c79681fb1e4d011e2768448808b04746968136802f1afc00b804a807b4be40964005800a007a01ac0f7008e0112001c003003d005e2de861c8027004c00b8034802b00f400a80f680ef1adc00f4075995a01ba039c72d075101c635f801e80b31ae400f40118a8a1dfc02c801080df0424037801f021215740a78063135e291452784bd14a101be09e8a4a80d7148c132406780de0002032c5f70081018627e832c807700ec7104059894602f202bc49d01790036006822a809b13e4075404b805a179a023cdcf07ee0ff46e640459f363e541fc8dd0800f109405e8045008e001c6ee404787ee0ff46ed4045884a02f47eb8ddf07f23f42021c13b137100f6000806b084a02f46e781fd076100ee83a83fb20d1005e00b8000806f41e471583fb20d900d67cd9073040240f200ac001002a00d41fc8f0b03fa3e5201ac237000100563288000802700040098131002a0fe41008f9480670134821403187262612016c033005a06c43b4924711e200c2019c02d0746052a016c02d0eee066a016c02d074600c40ab402d874600cc0d8907b005900ce0948050805b00b40564031874605dc00d84fb068e03fc3bb8118805b03543bb80ae803b001477340179b9e080470d9066802b388c1fc906a80270ff41fb8e1704023732006c00d034a0682006c419025e0682004c0c11b89001e7e783fb1fad000600480f1002600040038ac300fe00ec2e085fb002a10e424e80bd001a00749998034802b001c00985fb0012012400b810100650036003800100262b0c018816b036e00240b48215005a003c00a803b006e17040c6809900e60fec5e68711207100260008013000e2b0c03f816b036e0634018800d0012128c6f5900500ca402201dd15100250076016800f003a00040098007158605ac0db818d006237f47028deb1c02381c6ce85a709aa1c4484392510bd900d6016800f003a00040098007158605ac0db818d006237f47028deb1b7638047038de5077a169c26a861302821c440ef40338002001c0098ac300fe00740248625176a025c5e78545028e188c1b88126805b00040038013158600f200ec0070002004c561807f0d3e00742de84550b110076000800700262b0c03f869f02d208540d1816b036e0634018800f063200746e58deb1b76380430b808b00b24a443e2911903e60ca425c84111c0e1c445e6401d8002004c0038ac300fe05ac0db81a30d3e05a410a800f01960c6200ad009200a449479c4013800e000400980150482007403f869f02d100761208699038609f200ac0150002004c34c804b044205fc01640158002004c003807f0d3e0a94003807f000200540078221040a0e5c892863a8027001c0008013006600ec00e8e05206e010c2d7803502d615940c681c3087211547a6904100ae0fe402283ca8087001c019803d8076019a00ec0330076004c003801d00ce001c6fe803d0b5e3494691803b000205ac2b2818d03b2070c22e8deb1b76166430f81f51b3a0afc0ac87b7223e03b46fd401d806600ec00980070002010c03f801d006a05ac0b4818d03b2070c10a85650872018402382bf20623d1c2d78057252a45a49b94047806a018415f8083006a16bc1fc840e803b00cc003804300fe16c401d801d01b235e46bb8e5b1d42024c0238bb508ba048c307401d814e0072021c03308aa00ec2b240338026001c000800f04420dbc0ff8f7f00663e2c02181ed005a08540b5818d077a003c0ff85a90c2604fc11f839700ae44942e89295040a1f140da87b9109a0b54360898307c63e22021c00f03fe0004003822100663e2c7bf807f1f021abc21e8071185a05a41cb821501e500ce3b484fb0066010c03b80bc806713ec0198055817a128c00f403380aa1ac400f40139e023afc30c80071df2004c00785a700ea00046d48081071206040e183970ba20ef40a1818d00ae00cc0b48215252a1f1442686c10f921ff40ec82d503160b641ca80e7062e1b5c1f18f02810300cc00786e3019e206471b911f185a05ac0b48397031a085495740338d621abc77d8381019e13ec0198e3680eb001c77c8013001e169c75f8da9000201fc102847d07f617240b580bd19520634759857d10d643fc428807509460df203ac61902d2060c10a823f147219740c8818b06ea191a009c0071b5200ec0098067854a01fa009c0d900263bea030d007200a40340798f38809716c4090404590421e9201dc00700021aac352807e801b06340db81cb039e0034022401d81b2032c72d4007975200ec2288007003900ee5d4803a808b0024177403b809618940038221005b032c0c840078002116c00385650d561a944884007a29a133c22d800107d60f9c2028565000a1aa41da8a0109f6399482180cf1c110006000802d08b6)) (q (ReplayFast.packedGroup 5 0x73400680390046028404e802f073601ec11e86ec801b000400382f3005a05ac00481cd002a0034009401582da01241c440138a96002c179848f090a021c00c80670089002600382f3005a002c0b5801b000203dc00a8035002606dc021804900760024716848f045e282a003c0370016006c0008017000e0e7408f40078002002c00d8017000e010401b82f3003a016403880310752009477180750692013a00ec00b0036000400b800706e6005c01b800b05e6006c0008439009634e41639257077200f400e8349003201cc5cf401d9f7200fc7688fc1031a024200bc2f30002098c00b8147054e05bc02583b9007a123c24380f502e9005e01b800b0036000400b839d00fd005e050805f00ca005c01b80530002027402e80c300fa00741a4801f01ba28f41dc401f84ae0984005801b000210e402c804d001e09140fd808101623dfa00ec4ff0a96002c000812b0056016c00e806d00ed00762958082802f01941308001013a0bcc00d80a1003a005c019801f250d00ce01b8349007d007603280dd05e600b40008033077206ec00e83a880cb098c12b80de80bf0194247805f01a2000401b839d1cb50196000805300be098c13082f302e2057424280d11cb6019410181bb1c71019613182f304ae0384000802d1ce2396c1038e6f007a093a02fc05d01421b9a029c26304ae0bcc02080a100a60384289806a80a7152c00580010142010402f82f3005a123c2898065007a00ca020c0010a96002c02f82f3005a03d401e82668043044409581268037028c010805300361024020405385e61024025402185e600b4010805315860e04051404599f20d3c0ae40018002028a00fc04500dd005e00b801e8023004400f407380e601ba043c329011d007600e801e810b03a4037400b8016007a041c29b00dd01ee136801e80db01b400f4079958201ba03bc4ab003d01ae906801e80cf007c216806e80cb482c00f4063803e3114037405f8d12007a02dc29900dd015e3bf801e80a71abc00f40498d52007a023c69d003d010e349801e807b1a3c00f40258ce6007a010c6a5003d006e350801e8033045c037400d80420064373400188aa006c03d800f00020284024800d042a016c204804d00ca05842d286050b3a06340408309275e007c02986e70049006e1798117003600f4006817b022e006c01684550092010c22483a90119010e016845500920ea4054403d89ce011a00dc02d000202840248455001a1cb402183a1004a1a6c58186e6800302840248455054e003426b801f0002006c1a8803c80930014006403785fa00f2006c00d02d21aac03186b3005a0e04006816900c6) (q (ReplayFast.packedGroup 4 0x2e0059093000d002e0018a9d00062a6c51b86f71176049447180070256002c6b083bf151d002e0018a9b146e1bdc45d8125000e00140068549151e3ab444b80850015003601080068017202c3a08a9e801304f40a2400780a2000e00080050aba053c0038009032603e41d9801100ae1214821800300c60d0c0058aa6800700040048005000e053c2ae819301f20ecc008848500ae000c06381151ce1002e002814f0aba270405b8068801300040a780030aba00144db800b14ed001e0a780030aba00140048007136e002e05b8a8a800f00040048007029e000c09c8b1480130004003814f09b2002400380f900aa053c4df89c300ae270423f8658801304e4003c001029e15740c98005800e0014016814f094e26fa003c005005a053c0554005800200143b4802d0a8a009c09c814509b620c42fa812d02661b4c384815a800b00b40018167027200b40a7800302ca2c743bc8b1a8003028c0038005000e05ac00d800105e6002c016800900fe073400a80a10026003437383f700ba034c72c400d800e0bcc016800902d60004005801b00fe07340e080170026005404e84390072034c00680e5001d005e7a88049072d004e01480490409003e81d8f7f009207fc007400d85e600b40008e371e0a031402380f48013001c0b5800903ae) (ReplayFast.packedGroup 3 0x109c64234003400180160c1c00080030dba066a001c003001500060058001000704f4099400180020c1c006800b000a1bd4001812d15020c2c08740038002003437a800b0a02000c2a48307000e001429c80a5028a12348f5882310ae0bec0cc87e30256042c8a480791c91000e000800d0e96000c1d483070016001408186ed0b5a002442b88590fc6218405a824d001e0514096815b026612345d180be801f02d43298a9500c22a9a004c001000616b40058103000a15842468008801b0004006811b025a002c0a2848d0a6e001418381330a021b742b088570fc6452403a400d827a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32123 : (runProg 6 (evenMask 217) (s32123,get4 s32123 0) p32123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h56 h70 h76 h78 h85 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7732,(R u1 Z3 1)⟩,⟨Z1104,(R (R Z4968 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1858,(R Z5577 u56 56),Z1858,Z1858⟩,⟨Z2670,(R Z6851 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z190 u72 72),Z3818,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),(R (R (R Z5034 u12 12) u76 76) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2051,(R Z5744 u124 124),Z2051,Z2051⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4240 u56 56),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1417,Z5270,Z1417,Z1417⟩,⟨(R u43 Z2248 43),(R (R Z5857 u56 56) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3041 107),(R Z7458 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z981,(R Z4680 u56 56),Z981,Z981⟩,⟨Z1591,(R Z5395 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2509 113),(R Z6594 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3299,(R (R Z7599 u85 85) u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,Z7764,(R u65 Z26 65)⟩,⟨Z1154,(R (R (R Z4986 u12 12) u76 76) u90 90),Z1154,Z1154⟩,⟨Z1884,(R Z5603 u90 90),Z1884,Z1884⟩,⟨(R u113 Z2713 113),Z6873,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3863,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R Z1305 u90 90),(R (R (R (R Z5051 u12 12) u56 56) u76 76) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2089,(R Z5766 u126 126),Z2089,Z2089⟩,⟨Z2877,(R Z7259 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u109 Z664 109),Z4402,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u124 124),Z5298,(R (R (R Z1462 u76 76) u90 90) u124 124),(R (R (R Z1462 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2320 109),Z5984,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z7488,Z3105,Z3105⟩⟩,⟨⟨Z999,(R Z4728 u124 124),Z999,Z999⟩,⟨(R u16 Z1639 16),Z5424,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2525 49),Z6779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z7623 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R Z7784 u94 94),(R u65 Z63 65)⟩,⟨Z1181,(R (R Z5002 u12 12) u76 76),Z1181,Z1181⟩,⟨(R Z1965 u6 6),(R Z5646 u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2764,(R Z7102 u85 85),Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4056 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R Z5219 u124 124),Z1322,Z1322⟩,⟨Z2178,(R Z5788 u126 126),Z2178,Z2178⟩,⟨Z2893,(R (R Z7415 u85 85) u95 95),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1521,Z5332,Z1521,Z1521⟩,⟨(R u109 Z2356 109),(R Z6316 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3180,Z7529,Z3180,Z3180⟩⟩,⟨⟨Z1021,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5478 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z6802,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7657 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7807 u95 95),(R u65 Z117 65)⟩,⟨(R u8 Z1213 8),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1996,(R Z5699 u124 124),Z1996,Z1996⟩,⟨(R Z2811 u56 56),(R Z7142 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z406,(R (R Z4101 u12 12) u76 76),Z406,Z406⟩,⟨Z1381,(R (R Z5245 u90 90) u126 126),Z1381,Z1381⟩,⟨(R u107 Z2229 107),Z5818,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,Z7442,Z2965,Z2965⟩⟩,⟨⟨(R Z930 u90 90),(R Z4576 u56 56),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1575,Z5375,Z1575,Z1575⟩,⟨Z2456,(R Z6426 u85 85),Z2456,Z2456⟩,⟨(R Z3260 u95 95),(R (R Z7570 u85 85) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z1038,(R (R Z4951 u12 12) u76 76),Z1038,Z1038⟩,⟨Z1781,Z5532,Z1781,Z1781⟩,⟨(R u113 Z2617 113),Z6825,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3551,Z7683,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3599,(R Z7736 u94 94),(R u1 Z8 1)⟩,⟨Z1113,(R (R Z4972 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1869,(R (R Z5581 u56 56) u124 124),Z1869,Z1869⟩,⟨Z2677,(R Z6855 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1258,(R (R (R Z5038 u12 12) u56 56) u76 76),Z1258,Z1258⟩,⟨Z2060,(R Z5749 u56 56),Z2060,Z2060⟩,⟨Z2838,(R Z7229 u94 94),Z2838,Z2838⟩⟩,⟨⟨(R u107 Z556 107),Z4280,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1424,(R Z5274 u124 124),Z1424,Z1424⟩,⟨(R u107 Z2273 107),(R (R Z5863 u56 56) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3047 u124 124),Z7468,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z986,(R Z4696 u56 56),Z986,Z986⟩,⟨Z1625,(R Z5404 u56 56),Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R Z6600 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7603 u85 85) u94 94),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3672,(R (R Z7772 u94 94) u95 95),(R u65 Z30 65)⟩,⟨Z1158,(R (R (R Z4990 u12 12) u76 76) u90 90),Z1158,Z1158⟩,⟨Z1888,(R (R Z5615 u90 90) u126 126),Z1888,Z1888⟩,⟨Z2734,Z6879,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z307 8),Z3874,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1310,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1310,Z1310⟩,⟨(R Z2099 u72 72),(R Z5772 u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2881,(R Z7264 u94 94),Z2881,Z2881⟩⟩,⟨⟨Z724,(R Z4426 u90 90),Z724,Z724⟩,⟨Z1466,(R Z5303 u56 56),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3143 109),(R Z7497 u85 85),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1003,(R (R Z4923 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u16 Z1644 16),(R (R Z5441 u90 90) u126 126),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2529 49),(R Z6784 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3413,(R Z7629 u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3722,(R Z7789 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R Z5006 u12 12) u76 76),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u70 Z1973 70),(R (R (R Z5650 u90 90) u124 124) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2781 u126 126),Z7116,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z4068 u12 12) u76 76),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1326,Z5226,Z1326,Z1326⟩,⟨Z2203,(R Z5794 u126 126),Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7420 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4514,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1528,(R Z5337 u124 124),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6356,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3184,(R Z7534 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z1025,(R (R (R Z4939 u12 12) u76 76) u90 90),Z1025,Z1025⟩,⟨Z1752,(R Z5495 u56 56),Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R Z6808 u85 85),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,(R Z7663 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7822,(R u65 Z127 65)⟩,⟨Z1229,(R (R Z5022 u12 12) u76 76),Z1229,Z1229⟩,⟨Z2021,(R Z5706 u124 124),Z2021,Z2021⟩,⟨Z2817,(R Z7146 u95 95),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4106 u12 12) u56 56) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨(R u107 Z2234 107),(R Z5829 u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7446,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z934 u90 90),Z4588,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1579,(R Z5380 u126 126),Z1579,Z1579⟩,⟨(R Z2484 u80 80),(R Z6442 u85 85),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3264,(R Z7574 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1044,(R (R Z4955 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u107 Z1818 107),Z5543,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2648,Z6837,Z2648,Z2648⟩,⟨Z3563,Z7695,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,(R Z7740 u94 94),(R u1 Z18 1)⟩,⟨(R u70 Z1140 70),(R (R Z4978 u12 12) u76 76),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1875,(R Z5586 u126 126),Z1875,Z1875⟩,⟨Z2681,(R Z6861 u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1279,(R (R (R Z5043 u12 12) u56 56) u76 76),Z1279,Z1279⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨Z2869,(R Z7239 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4300 u56 56),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1434 u12 12),(R Z5282 u124 124),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2306 45),(R Z5867 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3067,Z7478,Z3067,Z3067⟩⟩,⟨⟨Z991,(R Z4704 u126 126),Z991,Z991⟩,⟨Z1629,Z5411,Z1629,Z1629⟩,⟨(R u113 Z2517 113),Z6709,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7608 u85 85) u95 95),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3682,(R Z7776 u94 94),Z35⟩,⟨Z1162,(R (R Z4994 u12 12) u76 76),Z1162,Z1162⟩,⟨(R u109 Z1918 109),(R Z5638 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2754,(R Z7044 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1314,Z5198,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5780 u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2885,Z7399,Z2885,Z2885⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z4448 u90 90),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1477,(R (R Z5308 u56 56) u126 126),Z1477,Z1477⟩,⟨(R u109 Z2328 109),Z6165,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3151 109),Z7506,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1007,(R (R Z4927 u12 12) u76 76),Z1007,Z1007⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z5447,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2549 113),Z6789,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R Z7644 u95 95),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7793 u94 94),(R u65 Z71 65)⟩,⟨(R (R Z1200 u85 85) u95 95),(R (R (R Z5010 u12 12) u76 76) u126 126),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u70 Z1982 70),Z5657,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2785 u126 126),Z7131,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4078 u12 12) u76 76),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1333,(R Z5232 u124 124),Z1333,Z1333⟩,⟨(R u43 Z2213 43),(R Z5807 u56 56),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z7425 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z898,(R Z4542 u124 124),Z898,Z898⟩,⟨Z1537,(R (R Z5349 u90 90) u124 124),Z1537,Z1537⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6402 u85 85),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3232,(R Z7538 u94 94),Z3232,Z3232⟩⟩,⟨⟨Z1029,(R (R Z4943 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1768,(R Z5501 u126 126),Z1768,Z1768⟩,⟨(R u49 Z2588 49),(R Z6813 u85 85),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3519,Z7668,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3797,Z7832,Z141⟩,⟨Z1236,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1236,Z1236⟩,⟨Z2041,(R Z5714 u124 124),Z2041,Z2041⟩,⟨Z2821,Z7162,Z2821,Z2821⟩⟩,⟨⟨Z459,(R (R (R Z4111 u12 12) u76 76) u124 124),Z459,Z459⟩,⟨Z1400,Z5261,Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R (R Z5835 u124 124) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7450,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z958,Z4628,Z958,Z958⟩,⟨Z1583,Z5385,Z1583,Z1583⟩,⟨(R u49 Z2491 49),Z6476,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3270,(R Z7584 u85 85),Z3270,Z3270⟩⟩,⟨⟨Z1067,(R (R Z4959 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u107 Z1830 107),(R Z5547 u56 56),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2652,Z6843,Z2652,Z2652⟩,⟨Z3572,(R Z7701 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,Z7753,(R u65 Z22 65)⟩,⟨Z1150,(R (R (R Z4982 u12 12) u76 76) u90 90),Z1150,Z1150⟩,⟨Z1880,(R (R Z5596 u90 90) u126 126),Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z6869,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,(R (R (R Z5047 u12 12) u56 56) u76 76),Z1299,Z1299⟩,⟨Z2081,Z5760,Z2081,Z2081⟩,⟨Z2873,(R Z7249 u95 95),Z2873,Z2873⟩⟩,⟨⟨(R u109 Z657 109),Z4310,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1439 u12 12),Z5291,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2315 109),(R (R Z5871 u56 56) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3075,Z7482,Z3075,Z3075⟩⟩,⟨⟨Z995,(R (R Z4716 u56 56) u126 126),Z995,Z995⟩,⟨Z1634,(R (R Z5415 u124 124) u126 126),Z1634,Z1634⟩,⟨(R u113 Z2521 113),Z6743,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R Z7617 u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R Z7780 u94 94),(R u1 Z43 1)⟩,⟨Z1166,(R (R (R Z4998 u12 12) u56 56) u76 76),Z1166,Z1166⟩,⟨Z1943,(R Z5642 u90 90),Z1943,Z1943⟩,⟨(R Z2758 u56 56),Z7076,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1318,Z5208,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5784 u56 56) u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z7408,Z2889,Z2889⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4462 u90 90) u126 126),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5328,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2332 45),(R Z6300 u85 85),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3171,(R Z7522 u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1017,(R (R Z4931 u12 12) u76 76),Z1017,Z1017⟩,⟨(R (R Z1676 u80 80) u95 95),(R Z5452 u126 126),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2553 113),Z6796,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,(R Z7653 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7798 u95 95),(R u1 Z100 1)⟩,⟨Z1206,(R (R Z5014 u12 12) u76 76),Z1206,Z1206⟩,⟨(R u70 Z1987 70),(R Z5670 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2807,(R Z7138 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4088 u12 12) u76 76),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1365,(R Z5241 u90 90),Z1365,Z1365⟩,⟨(R u43 Z2224 43),(R (R Z5811 u56 56) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2956,Z7430,Z2956,Z2956⟩⟩,⟨⟨Z907,Z4562,Z907,Z907⟩,⟨(R Z1544 u14 14),Z5368,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6414 u85 85) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3238,Z7560,Z3238,Z3238⟩⟩,⟨⟨Z1033,(R (R Z4947 u12 12) u76 76),Z1033,Z1033⟩,⟨Z1774,(R (R Z5506 u124 124) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R Z6820 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3525,Z7674,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3811,Z7845,(R Z165 u12 12)⟩,⟨Z1245,(R (R Z5030 u12 12) u76 76),Z1245,Z1245⟩,⟨Z2047,(R Z5736 u126 126),Z2047,Z2047⟩,⟨Z2828,Z7190,Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4120 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1411 u95 95),(R Z5266 u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2243 43),(R Z5845 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3015 43),(R Z7454 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z967,(R Z4640 u124 124),Z967,Z967⟩,⟨Z1587,Z5390,Z1587,Z1587⟩,⟨(R u49 Z2505 49),(R Z6580 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3277,(R Z7593 u85 85),Z3277,Z3277⟩⟩,⟨⟨Z1097,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1097,Z1097⟩,⟨Z1850,Z5567,Z1850,Z1850⟩,⟨Z2661,Z6847,Z2661,Z2661⟩,⟨Z3579,(R Z7710 u95 95),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z7733 u94 94) u95 95),(R u1 Z4 1)⟩,⟨Z1106,(R (R Z4969 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1862,(R Z5578 u124 124),Z1862,Z1862⟩,⟨Z2673,(R Z6852 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z191 u76 76),Z3820,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1253 u72 72),(R (R Z5035 u12 12) u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u8 Z2053 8),(R Z5745 u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2835,Z7201,Z2835,Z2835⟩⟩,⟨⟨(R u43 Z531 43),(R Z4262 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1418,Z5271,Z1418,Z1418⟩,⟨(R u43 Z2250 43),(R (R Z5858 u56 56) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R Z7459 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z983,(R Z4684 u124 124),Z983,Z983⟩,⟨Z1592,Z5396,Z1592,Z1592⟩,⟨(R u113 Z2510 113),(R Z6597 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3300,(R (R Z7600 u85 85) u94 94),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,Z7765,(R u65 Z27 65)⟩,⟨Z1155,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u90 90),Z1155,Z1155⟩,⟨Z1885,(R (R Z5606 u90 90) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2718 113),Z6874,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3866,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1306,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u126 126),Z1306,Z1306⟩,⟨Z2092,Z5767,Z2092,Z2092⟩,⟨Z2878,(R Z7260 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4408 u56 56),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R (R Z1463 u76 76) u90 90) u124 124),(R Z5299 u56 56),(R (R (R Z1463 u76 76) u90 90) u124 124),(R (R (R Z1463 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2321 109),(R Z5994 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3108 45),(R Z7489 u85 85),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1000,(R Z4732 u126 126),Z1000,Z1000⟩,⟨(R u16 Z1641 16),(R Z5432 u90 90),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2526 49),(R Z6780 u85 85),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z7626 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R Z7786 u94 94),(R u65 Z64 65)⟩,⟨Z1184,(R (R Z5003 u12 12) u76 76),Z1184,Z1184⟩,⟨(R Z1966 u6 6),(R (R (R Z5647 u56 56) u90 90) u124 124),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2772,(R Z7103 u85 85),Z2772,Z2772⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4060 u12 12) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1323,Z5223,Z1323,Z1323⟩,⟨Z2197,Z5791,Z2197,Z2197⟩,⟨(R u49 Z2902 49),(R Z7417 u85 85),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4496,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1523,Z5333,Z1523,Z1523⟩,⟨(R u109 Z2357 109),Z6332,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3181,(R (R Z7531 u94 94) u95 95),Z3181,Z3181⟩⟩,⟨⟨Z1022,(R (R Z4936 u12 12) u76 76),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5484 u56 56),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),Z6803,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7658 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7813 u95 95),(R u65 Z118 65)⟩,⟨(R u8 Z1215 8),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2006,(R Z5700 u126 126),Z2006,Z2006⟩,⟨(R Z2812 u56 56),(R Z7143 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4102 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨(R u107 Z2230 107),(R Z5819 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2968,Z7443,Z2968,Z2968⟩⟩,⟨⟨(R Z931 u90 90),(R Z4580 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1576,Z5377,Z1576,Z1576⟩,⟨Z2478,(R Z6430 u85 85),Z2478,Z2478⟩,⟨(R Z3261 u95 95),(R Z7571 u85 85),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z1039,(R (R Z4952 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1782,Z5537,Z1782,Z1782⟩,⟨Z2626,Z6827,Z2626,Z2626⟩,⟨Z3553,Z7684,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R Z7737 u94 94),(R u1 Z9 1)⟩,⟨(R u70 Z1133 70),(R (R Z4974 u12 12) u76 76),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1870,(R (R Z5582 u56 56) u126 126),Z1870,Z1870⟩,⟨(R Z2678 u124 124),(R Z6856 u95 95),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1267,Z1267⟩,⟨(R u8 Z2062 8),(R (R Z5750 u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2839,(R Z7230 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R u107 Z557 107),Z4284,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1426,(R Z5275 u126 126),Z1426,Z1426⟩,⟨(R u45 Z2299 45),(R (R Z5864 u56 56) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3054,Z7469,Z3054,Z3054⟩⟩,⟨⟨Z988,(R Z4698 u124 124),Z988,Z988⟩,⟨Z1626,(R Z5408 u56 56),Z1626,Z1626⟩,⟨(R u113 Z2514 113),(R Z6625 u95 95),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7604 u85 85) u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R (R Z7773 u94 94) u95 95),(R u65 Z31 65)⟩,⟨Z1159,(R (R Z4991 u12 12) u76 76),Z1159,Z1159⟩,⟨Z1889,(R (R Z5621 u56 56) u90 90),Z1889,Z1889⟩,⟨Z2742,Z6880,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z308 8),Z3875,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1311,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1311,Z1311⟩,⟨(R Z2100 u72 72),(R Z5776 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2882,(R Z7270 u95 95),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z730 16),(R Z4430 u90 90),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1467,(R Z5304 u124 124),Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3145 109),Z7502,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1004,(R (R (R Z4924 u12 12) u76 76) u90 90),Z1004,Z1004⟩,⟨(R u16 Z1645 16),Z5443,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2530 49),Z6786,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3417,(R Z7632 u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3733,(R Z7790 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1197 u85 85),(R (R Z5007 u12 12) u76 76),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1975,(R (R Z5651 u90 90) u124 124),Z1975,Z1975⟩,⟨(R Z2782 u126 126),(R Z7119 u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (R Z4070 u12 12) u76 76) u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1327,Z5227,Z1327,Z1327⟩,⟨Z2204,Z5797,Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R Z7421 u85 85),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1530,(R Z5338 u126 126),Z1530,Z1530⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6366 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3211,(R Z7535 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1026,(R (R Z4940 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1754,(R Z5496 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2577 49),(R (R Z6809 u85 85) u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,(R Z7665 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7823,(R u65 Z128 65)⟩,⟨Z1231,(R (R Z5023 u12 12) u76 76),Z1231,Z1231⟩,⟨Z2022,(R Z5707 u126 126),Z2022,Z2022⟩,⟨Z2818,(R Z7147 u95 95),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4108 u12 12) u56 56) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨(R u107 Z2235 107),(R Z5830 u126 126),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7447,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨Z1580,Z5381,Z1580,Z1580⟩,⟨(R Z2485 u80 80),(R Z6446 u85 85),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3265,(R Z7576 u85 85),Z3265,Z3265⟩⟩,⟨⟨Z1063,(R (R Z4956 u12 12) u76 76),Z1063,Z1063⟩,⟨(R u107 Z1819 107),Z5544,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u56 56),(R Z6839 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3564,(R (R Z7697 u94 94) u95 95),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7743 u95 95),(R u65 Z19 65)⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R (R Z4979 u12 12) u76 76) u90 90),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z1876,(R Z5587 u90 90),Z1876,Z1876⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3848,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1292,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1292,Z1292⟩,⟨Z2077,(R Z5757 u56 56),Z2077,Z2077⟩,⟨Z2870,Z7246,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4304 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1435,Z5284,Z1435,Z1435⟩,⟨(R u45 Z2309 45),(R Z5868 u126 126),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3070,Z7479,Z3070,Z3070⟩⟩,⟨⟨Z992,Z4706,Z992,Z992⟩,⟨Z1630,(R (R Z5412 u56 56) u124 124),Z1630,Z1630⟩,⟨(R u113 Z2518 113),(R Z6735 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,(R Z7612 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z7777 u94 94),(R u1 Z37 1)⟩,⟨Z1163,(R (R Z4995 u12 12) u76 76),Z1163,Z1163⟩,⟨(R u109 Z1930 109),(R (R Z5639 u56 56) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2755 u56 56),Z7068,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z340,Z3881,Z340,Z340⟩,⟨Z1315,Z5203,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5781 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2886,(R Z7402 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R Z4450 u90 90),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1489,(R Z5309 u56 56),Z1489,Z1489⟩,⟨Z2329,(R Z6182 u85 85),Z2329,Z2329⟩,⟨(R Z3153 u126 126),Z7507,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1008,(R (R Z4928 u12 12) u76 76),Z1008,Z1008⟩,⟨(R (R Z1673 u94 94) u95 95),Z5448,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2550 113),Z6790,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7647,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7795 u94 94),Z88⟩,⟨Z1201,(R (R Z5011 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u70 Z1984 70),Z5658,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2786 u126 126),Z7133,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z4080 u12 12) u76 76),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1360,(R Z5233 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z5808 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R Z7426 u95 95),Z2946,Z2946⟩⟩,⟨⟨Z904,(R Z4546 u126 126),Z904,Z904⟩,⟨(R Z1540 u14 14),(R (R Z5350 u90 90) u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6404 u85 85),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3234,Z7551,Z3234,Z3234⟩⟩,⟨⟨Z1030,(R (R Z4944 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1769,Z5502,Z1769,Z1769⟩,⟨(R u49 Z2591 49),(R Z6814 u85 85),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3521,Z7669,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3799,Z7833,(R u8 Z148 8)⟩,⟨Z1238,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1238,Z1238⟩,⟨Z2043,(R Z5715 u126 126),Z2043,Z2043⟩,⟨Z2822,Z7165,Z2822,Z2822⟩⟩,⟨⟨Z469,(R (R (R Z4112 u12 12) u76 76) u124 124),Z469,Z469⟩,⟨(R Z1407 u95 95),Z5262,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2240 107),(R Z5837 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7451,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z959,Z4630,Z959,Z959⟩,⟨Z1584,(R Z5387 u124 124),Z1584,Z1584⟩,⟨(R u49 Z2492 49),Z6490,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3271,(R (R Z7588 u85 85) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z1068,(R (R Z4960 u12 12) u76 76),Z1068,Z1068⟩,⟨Z1837,(R Z5548 u124 124),Z1837,Z1837⟩,⟨(R Z2653 u56 56),Z6844,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3574,(R Z7703 u94 94),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,Z7759,(R u65 Z23 65)⟩,⟨Z1151,(R (R (R Z4983 u12 12) u76 76) u90 90),Z1151,Z1151⟩,⟨Z1881,(R Z5597 u90 90),Z1881,Z1881⟩,⟨(R u49 Z2700 49),Z6870,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3860,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1301 u90 90),(R (R (R Z5048 u12 12) u76 76) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨Z2874,Z7255,Z2874,Z2874⟩⟩,⟨⟨(R u109 Z659 109),Z4312,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1444,(R Z5295 u124 124),Z1444,Z1444⟩,⟨(R u109 Z2316 109),(R (R Z5872 u124 124) u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,Z7483,Z3076,Z3076⟩⟩,⟨⟨Z996,(R Z4720 u56 56),Z996,Z996⟩,⟨Z1636,(R Z5416 u124 124),Z1636,Z1636⟩,⟨Z2522,Z6746,Z2522,Z2522⟩,⟨Z3325,(R Z7618 u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7781 u94 94),(R u1 Z44 1)⟩,⟨Z1167,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1167,Z1167⟩,⟨Z1949,(R (R Z5643 u56 56) u90 90),Z1949,Z1949⟩,⟨Z2759,Z7078,Z2759,Z2759⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨Z1319,(R Z5209 u90 90),Z1319,Z1319⟩,⟨Z2155,(R Z5785 u56 56),Z2155,Z2155⟩,⟨Z2890,(R Z7411 u85 85),Z2890,Z2890⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4464 u90 90) u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),Z5329,(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨(R u45 Z2334 45),Z6302,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3173,(R Z7523 u95 95),Z3173,Z3173⟩⟩,⟨⟨Z1018,(R (R Z4932 u12 12) u76 76),Z1018,Z1018⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5460 u56 56),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R Z6797 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,(R Z7654 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R Z7801 u95 95),(R u1 Z104 1)⟩,⟨(R u8 Z1207 8),(R (R Z5015 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u70 Z1988 70),Z5671,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2808 u56 56),(R Z7139 u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4092 u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1368,(R Z5242 u90 90),Z1368,Z1368⟩,⟨(R u43 Z2225 43),(R (R Z5812 u56 56) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2958,Z7433,Z2958,Z2958⟩⟩,⟨⟨Z908,Z4568,Z908,Z908⟩,⟨(R Z1545 u14 14),Z5372,(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6416 u85 85) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3239,Z7562,Z3239,Z3239⟩⟩,⟨⟨Z1034,(R (R (R Z4948 u12 12) u56 56) u76 76),Z1034,Z1034⟩,⟨Z1778,Z5521,Z1778,Z1778⟩,⟨(R u113 Z2605 113),Z6822,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3545,Z7677,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z177,Z3813,Z7847,Z177⟩,⟨(R Z1248 u72 72),(R (R Z5031 u12 12) u76 76),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨Z2830,Z7191,Z2830,Z2830⟩⟩,⟨⟨(R Z484 u14 14),(R Z4202 u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R u43 Z2244 43),(R (R Z5847 u56 56) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R Z7455 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z969,(R Z4644 u126 126),Z969,Z969⟩,⟨Z1588,Z5392,Z1588,Z1588⟩,⟨(R u113 Z2506 113),(R Z6582 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3280,(R Z7596 u85 85),Z3280,Z3280⟩⟩,⟨⟨Z1099,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1099,Z1099⟩,⟨Z1853,(R Z5569 u124 124),Z1853,Z1853⟩,⟨Z2664,(R (R Z6848 u94 94) u95 95),Z2664,Z2664⟩,⟨Z3582,Z7716,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z7734 u94 94),(R u1 Z5 1)⟩,⟨Z1108,(R (R Z4970 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1864,(R Z5579 u126 126),Z1864,Z1864⟩,⟨(R Z2675 u124 124),(R Z6853 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3821,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,(R (R Z5036 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u8 Z2056 8),Z5746,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2836,(R Z7215 u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z551 107),Z4274,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1420,Z5272,Z1420,Z1420⟩,⟨(R u107 Z2269 107),(R Z5859 u56 56),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R Z7460 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z984,(R Z4688 u126 126),Z984,Z984⟩,⟨Z1593,Z5398,Z1593,Z1593⟩,⟨(R u113 Z2511 113),(R Z6598 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3310,(R (R Z7601 u85 85) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,(R (R Z7770 u94 94) u95 95),(R u65 Z28 65)⟩,⟨Z1156,(R (R (R (R Z4988 u12 12) u76 76) u90 90) u124 124),Z1156,Z1156⟩,⟨Z1886,(R Z5611 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z6875,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3868,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1308,(R (R (R Z5053 u12 12) u56 56) u76 76),Z1308,Z1308⟩,⟨(R Z2097 u72 72),Z5769,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2879,(R Z7261 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4410 u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5301 u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z5996 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3115 45),(R Z7491 u85 85),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1001,(R (R Z4921 u12 12) u76 76),Z1001,Z1001⟩,⟨(R u16 Z1642 16),(R Z5433 u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z7627 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7787 u94 94),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z5004 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z1967 u6 6),(R (R (R Z5648 u56 56) u90 90) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2773,(R Z7109 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4062 u12 12) u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1324,Z5224,Z1324,Z1324⟩,⟨Z2201,(R Z5792 u56 56),Z2201,Z2201⟩,⟨Z2916,(R Z7418 u85 85),Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4502 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1524,Z5335,Z1524,Z1524⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6334,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3182,(R Z7532 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z1023,(R (R Z4937 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1731,(R Z5485 u124 124),Z1731,Z1731⟩,⟨Z2574,Z6805,Z2574,Z2574⟩,⟨Z3500,(R Z7659 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R Z7817 u95 95),(R u65 Z125 65)⟩,⟨(R u8 Z1218 8),(R (R Z5020 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2017,Z5701,Z2017,Z2017⟩,⟨Z2815,(R Z7144 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4103 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,Z5248,Z1385,Z1385⟩,⟨(R u107 Z2232 107),(R Z5825 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2970,(R Z7444 u94 94),Z2970,Z2970⟩⟩,⟨⟨Z932,(R Z4582 u126 126),Z932,Z932⟩,⟨Z1577,(R Z5378 u56 56),Z1577,Z1577⟩,⟨Z2482,(R Z6434 u85 85),Z2482,Z2482⟩,⟨(R Z3262 u95 95),(R Z7572 u85 85),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z1040,(R (R (R Z4953 u12 12) u76 76) u90 90),Z1040,Z1040⟩,⟨(R u43 Z1789 43),Z5541,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R Z6830 u94 94),Z2628,Z2628⟩,⟨Z3557,Z7687,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R Z7738 u94 94),(R u1 Z11 1)⟩,⟨Z1134,(R (R (R Z4975 u12 12) u56 56) u76 76),Z1134,Z1134⟩,⟨Z1873,(R (R Z5584 u124 124) u126 126),Z1873,Z1873⟩,⟨(R Z2679 u124 124),(R Z6857 u95 95),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1275,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1275,Z1275⟩,⟨(R u8 Z2064 8),(R Z5752 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2867,Z7236,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4292,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1428,Z5276,Z1428,Z1428⟩,⟨(R u45 Z2300 45),(R Z5865 u56 56),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3063,Z7474,Z3063,Z3063⟩⟩,⟨⟨Z989,(R Z4700 u124 124),Z989,Z989⟩,⟨Z1627,(R Z5409 u124 124),Z1627,Z1627⟩,⟨(R u113 Z2515 113),Z6698,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3315 u124 124),(R (R Z7606 u85 85) u95 95),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R (R Z7774 u94 94) u95 95),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z4992 u12 12) u76 76),Z1160,Z1160⟩,⟨(R u45 Z1892 45),(R (R Z5623 u90 90) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2743,Z6882,Z2743,Z2743⟩⟩,⟨⟨(R u8 Z309 8),Z3876,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1312,Z5194,Z1312,Z1312⟩,⟨(R Z2101 u72 72),(R Z5777 u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2883,Z7285,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z732 16),(R Z4434 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1468,Z5306,Z1468,Z1468⟩,⟨(R u109 Z2326 109),(R Z6118 u85 85),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3147 109),(R Z7503 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1005,(R (R Z4925 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1647,Z5445,Z1647,Z1647⟩,⟨(R u49 Z2531 49),Z6787,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3418,(R Z7634 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7791 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R (R Z5008 u12 12) u56 56) u76 76),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u70 Z1976 70),(R (R Z5652 u90 90) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2783,(R Z7128 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u8 Z359 8),(R (R (R Z4072 u12 12) u76 76) u90 90),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1329,Z5230,Z1329,Z1329⟩,⟨Z2206,(R Z5798 u56 56),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z7422 u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4534,Z883,Z883⟩,⟨Z1532,Z5339,Z1532,Z1532⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6368 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3220,(R Z7536 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z1027,(R (R Z4941 u12 12) u76 76),Z1027,Z1027⟩,⟨Z1755,(R Z5499 u56 56),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z6811 u85 85),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,(R Z7666 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7829,(R u65 Z130 65)⟩,⟨Z1232,(R (R Z5024 u12 12) u76 76),Z1232,Z1232⟩,⟨Z2032,Z5712,Z2032,Z2032⟩,⟨Z2819,(R Z7151 u95 95),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z5259,Z1394,Z1394⟩,⟨(R u107 Z2236 107),Z5831,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7448,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z941,(R Z4608 u56 56),Z941,Z941⟩,⟨Z1581,Z5382,Z1581,Z1581⟩,⟨(R Z2486 u80 80),(R Z6458 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3267,(R Z7577 u85 85),Z3267,Z3267⟩⟩,⟨⟨Z1064,(R (R Z4957 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u107 Z1827 107),Z5545,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u56 56),Z6841,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3566,(R Z7698 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7744 u95 95),(R u65 Z20 65)⟩,⟨Z1148,(R (R (R Z4980 u12 12) u76 76) u90 90),Z1148,Z1148⟩,⟨Z1877,(R Z5592 u90 90),Z1877,Z1877⟩,⟨(R u49 Z2687 49),Z6864,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3854,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1293,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1293,Z1293⟩,⟨Z2078,(R Z5758 u124 124),Z2078,Z2078⟩,⟨Z2871,Z7247,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4306 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1437 u12 12),Z5285,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2312 45),(R (R (R Z5869 u56 56) u124 124) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3073,Z7480,Z3073,Z3073⟩⟩,⟨⟨Z993,Z4708,Z993,Z993⟩,⟨(R u16 Z1631 16),(R (R Z5413 u56 56) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2519 113),(R Z6739 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3321,(R Z7613 u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7778 u94 94),(R u1 Z38 1)⟩,⟨Z1164,(R (R Z4996 u12 12) u76 76),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R (R Z5640 u90 90) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2756 u56 56),(R Z7069 u85 85),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z341,Z3882,Z341,Z341⟩,⟨Z1316,(R Z5204 u56 56),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5782,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,Z7406,Z2887,Z2887⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(R (R Z4458 u90 90) u124 124),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R Z5310 u124 124) u126 126),(R (R (R Z1513 u85 85) u94 94) u95 95),(R (R (R Z1513 u85 85) u94 94) u95 95)⟩,⟨(R u45 Z2330 45),Z6296,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3163,(R Z7513 u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1009,(R (R Z4929 u12 12) u76 76),Z1009,Z1009⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),Z5449,(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2551 113),Z6792,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7648,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7796 u94 94),(R u1 Z89 1)⟩,⟨Z1203,(R (R Z5012 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u70 Z1985 70),Z5662,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2787,Z7136,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4082 u12 12) u76 76),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,Z5234,Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R Z5809 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,Z7428,Z2949,Z2949⟩⟩,⟨⟨Z905,Z4556,Z905,Z905⟩,⟨Z1541,Z5352,Z1541,Z1541⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6406 u85 85),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3235,Z7552,Z3235,Z3235⟩⟩,⟨⟨Z1031,(R (R Z4945 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1771,(R (R Z5503 u56 56) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R Z6817 u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3522,Z7671,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3800,Z7836,(R u8 Z154 8)⟩,⟨Z1240,(R (R Z5028 u12 12) u76 76),Z1240,Z1240⟩,⟨Z2044,Z5716,Z2044,Z2044⟩,⟨Z2823,Z7168,Z2823,Z2823⟩⟩,⟨⟨Z479,(R (R (R Z4116 u12 12) u76 76) u126 126),Z479,Z479⟩,⟨(R Z1408 u95 95),Z5263,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2241 107),(R Z5843 u56 56),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),Z7452,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,Z4632,Z960,Z960⟩,⟨Z1585,(R Z5388 u126 126),Z1585,Z1585⟩,⟨(R u49 Z2495 49),Z6492,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3274,(R Z7591 u85 85),Z3274,Z3274⟩⟩,⟨⟨Z1095,(R (R Z4961 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1847,(R Z5549 u126 126),Z1847,Z1847⟩,⟨(R Z2654 u56 56),Z6845,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3575,(R Z7704 u94 94),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7761,(R u65 Z24 65)⟩,⟨Z1152,(R (R (R Z4984 u12 12) u76 76) u90 90),Z1152,Z1152⟩,⟨Z1882,(R Z5598 u90 90),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3861,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R Z1302 u90 90),(R (R (R Z5049 u12 12) u76 76) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2086,(R Z5764 u56 56),Z2086,Z2086⟩,⟨Z2875,(R (R Z7257 u94 94) u95 95),Z2875,Z2875⟩⟩,⟨⟨(R u109 Z660 109),(R Z4356 u56 56),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1460 u76 76) u90 90),(R Z5296 u126 126),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 Z2317 109),Z5972,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3077,Z7484,Z3077,Z3077⟩⟩,⟨⟨Z997,(R (R Z4722 u124 124) u126 126),Z997,Z997⟩,⟨(R u16 Z1637 16),(R Z5417 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2523 49),(R Z6755 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z7619 u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R Z7782 u94 94),(R u1 Z45 1)⟩,⟨Z1168,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1168,Z1168⟩,⟨Z1955,(R (R Z5644 u90 90) u124 124),Z1955,Z1955⟩,⟨(R Z2760 u56 56),(R Z7086 u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z345,Z3886,Z345,Z345⟩,⟨Z1320,Z5215,Z1320,Z1320⟩,⟨Z2175,(R (R Z5786 u124 124) u126 126),Z2175,Z2175⟩,⟨Z2891,(R Z7413 u85 85),Z2891,Z2891⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4484,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1517 u85 85) u94 94),Z5330,(R (R Z1517 u85 85) u94 94),(R (R Z1517 u85 85) u94 94)⟩,⟨(R u45 Z2335 45),Z6304,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,Z7526,Z3176,Z3176⟩⟩,⟨⟨Z1019,(R (R (R Z4933 u12 12) u56 56) u76 76),Z1019,Z1019⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5461 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7655 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7803 u95 95),(R u65 Z115 65)⟩,⟨(R u8 Z1209 8),(R (R Z5016 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1989 70),Z5675,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2809 u56 56),(R Z7140 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (R Z4096 u12 12) u76 76),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1369,(R (R Z5243 u56 56) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2226 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2959,Z7434,Z2959,Z2959⟩⟩,⟨⟨Z921,Z4570,Z921,Z921⟩,⟨Z1573,Z5373,Z1573,Z1573⟩,⟨Z2435,(R (R Z6418 u85 85) u95 95),Z2435,Z2435⟩,⟨Z3242,(R Z7568 u85 85),Z3242,Z3242⟩⟩,⟨⟨Z1035,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1035,Z1035⟩,⟨Z1779,Z5522,Z1779,Z1779⟩,⟨(R u113 Z2614 113),Z6823,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3546,Z7678,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3816,Z7848,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1250 u72 72),(R (R (R Z5032 u12 12) u56 56) u76 76),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2049,(R Z5739 u56 56),Z2049,Z2049⟩,⟨Z2831,Z7192,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z492 78),Z4234,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,Z5268,Z1414,Z1414⟩,⟨(R u43 Z2245 43),(R (R Z5850 u124 124) u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3019 43),(R Z7456 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z979,Z4648,Z979,Z979⟩,⟨Z1589,(R Z5393 u56 56),Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z6586 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3283,(R (R (R Z7597 u85 85) u94 94) u95 95),Z3283,Z3283⟩⟩,⟨⟨Z1100,(R (R Z4965 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1856,(R Z5570 u126 126),Z1856,Z1856⟩,⟨Z2666,(R Z6849 u94 94),Z2666,Z2666⟩,⟨Z3585,Z7718,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R Z7735 u94 94),(R u1 Z7 1)⟩,⟨Z1110,(R (R Z4971 u12 12) u76 76),Z1110,Z1110⟩,⟨Z1866,Z5580,Z1866,Z1866⟩,⟨(R Z2676 u124 124),(R Z6854 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3822,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1255,(R (R Z5037 u12 12) u76 76),Z1255,Z1255⟩,⟨(R u8 Z2058 8),(R (R Z5747 u56 56) u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2837,(R (R Z7218 u85 85) u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u107 Z554 107),Z4278,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,(R Z5273 u56 56),Z1422,Z1422⟩,⟨(R u107 Z2270 107),(R (R Z5860 u124 124) u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7464 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z985,Z4692,Z985,Z985⟩,⟨Z1594,(R Z5399 u56 56),Z1594,Z1594⟩,⟨(R u113 Z2512 113),(R Z6599 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7602 u85 85) u94 94),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7771 u94 94) u95 95),(R u65 Z29 65)⟩,⟨Z1157,(R (R (R (R Z4989 u12 12) u76 76) u90 90) u126 126),Z1157,Z1157⟩,⟨Z1887,(R (R Z5614 u90 90) u124 124),Z1887,Z1887⟩,⟨(R Z2731 u85 85),Z6877,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨Z1309,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z1309,Z1309⟩,⟨(R Z2098 u72 72),(R Z5771 u124 124),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2880,(R Z7263 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R Z4414 u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5302,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R (R Z7492 u85 85) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1002,(R (R Z4922 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1643,(R (R Z5439 u56 56) u90 90),Z1643,Z1643⟩,⟨(R u49 Z2528 49),Z6783,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3399,(R Z7628 u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3721,(R Z7788 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5005 u12 12) u76 76),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R Z1969 u6 6),(R (R Z5649 u56 56) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2776,(R Z7110 u95 95),Z2776,Z2776⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z4064 u12 12) u76 76),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1325,Z5225,Z1325,Z1325⟩,⟨Z2202,(R Z5793 u124 124),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R Z7419 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1526,(R Z5336 u56 56),Z1526,Z1526⟩,⟨(R u109 Z2360 109),(R Z6350 u85 85),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R Z7533 u94 94),Z3183,Z3183⟩⟩,⟨⟨Z1024,(R (R Z4938 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1742,(R Z5491 u124 124),Z1742,Z1742⟩,⟨Z2575,(R Z6806 u85 85),Z2575,Z2575⟩,⟨Z3501,(R Z7661 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,Z7819,(R u65 Z126 65)⟩,⟨(R Z1223 u56 56),(R (R Z5021 u12 12) u76 76),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2018,(R (R Z5705 u124 124) u126 126),Z2018,Z2018⟩,⟨Z2816,(R Z7145 u95 95),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4104 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R Z5828 u56 56),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7445 u95 95),Z2971,Z2971⟩⟩,⟨⟨(R Z933 u90 90),(R Z4584 u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1578,(R Z5379 u124 124),Z1578,Z1578⟩,⟨(R Z2483 u80 80),(R Z6438 u85 85),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3263 u95 95),(R Z7573 u85 85),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z1041,(R (R Z4954 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u107 Z1815 107),Z5542,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2636,Z6833,Z2636,Z2636⟩,⟨Z3559,(R Z7688 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3608,(R Z7739 u94 94),(R u1 Z16 1)⟩,⟨(R u70 Z1137 70),(R (R (R Z4976 u12 12) u76 76) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1874,(R Z5585 u124 124),Z1874,Z1874⟩,⟨(R Z2680 u124 124),(R Z6858 u95 95),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3833,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1276,(R (R Z5042 u12 12) u76 76),Z1276,Z1276⟩,⟨(R u8 Z2067 8),Z5754,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2868,Z7238,Z2868,Z2868⟩⟩,⟨⟨(R u45 Z634 45),Z4294,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1431,(R Z5281 u56 56),Z1431,Z1431⟩,⟨(R u45 Z2301 45),(R (R Z5866 u124 124) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3065,Z7475,Z3065,Z3065⟩⟩,⟨⟨Z990,(R Z4702 u126 126),Z990,Z990⟩,⟨(R u16 Z1628 16),(R Z5410 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2516 113),Z6700,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7607 u85 85) u95 95),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R (R Z7775 u94 94) u95 95),(R u65 Z34 65)⟩,⟨Z1161,(R (R Z4993 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u45 Z1899 45),(R (R Z5628 u56 56) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2751,Z6883,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z310 8),Z3878,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1313,Z5197,Z1313,Z1313⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5779 u56 56),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2884,(R Z7398 u85 85),Z2884,Z2884⟩⟩,⟨⟨Z750,(R Z4442 u90 90),Z750,Z750⟩,⟨Z1471,(R (R Z5307 u56 56) u124 124),Z1471,Z1471⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3150 109),(R Z7504 u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1006,(R (R Z4926 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1669,Z5446,Z1669,Z1669⟩,⟨(R u49 Z2532 49),Z6788,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z7643 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7792 u94 94),(R u65 Z70 65)⟩,⟨(R Z1199 u95 95),(R (R (R Z5009 u12 12) u76 76) u124 124),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1979 70),Z5653,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2784 u126 126),(R Z7129 u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4074 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1330,(R Z5231 u56 56),Z1330,Z1330⟩,⟨(R u43 Z2212 43),Z5801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),Z7424,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z894,(R Z4540 u56 56),Z894,Z894⟩,⟨Z1534,(R (R Z5348 u56 56) u90 90),Z1534,Z1534⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6384,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3229,(R Z7537 u94 94),Z3229,Z3229⟩⟩,⟨⟨Z1028,(R (R Z4942 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1756,(R Z5500 u124 124),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R Z6812 u85 85),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3795,Z7831,Z139⟩,⟨Z1234,(R (R (R Z5025 u12 12) u56 56) u76 76),Z1234,Z1234⟩,⟨Z2038,(R Z5713 u56 56),Z2038,Z2038⟩,⟨Z2820,Z7159,Z2820,Z2820⟩⟩,⟨⟨Z455,(R (R (R Z4110 u12 12) u76 76) u124 124),Z455,Z455⟩,⟨Z1395,Z5260,Z1395,Z1395⟩,⟨(R u107 Z2238 107),(R (R Z5832 u56 56) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7449,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z957,Z4620,Z957,Z957⟩,⟨Z1582,Z5383,Z1582,Z1582⟩,⟨(R u49 Z2490 49),(R Z6460 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3268,(R (R Z7579 u85 85) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z1065,(R (R Z4958 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u107 Z1828 107),Z5546,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2651 u56 56),Z6842,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3570,(R Z7700 u94 94),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7746 u95 95),(R u65 Z21 65)⟩,⟨Z1149,(R (R (R Z4981 u12 12) u76 76) u90 90),Z1149,Z1149⟩,⟨Z1879,(R Z5593 u90 90),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6865,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3858,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1296,(R (R Z5046 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2080,(R Z5759 u126 126),Z2080,Z2080⟩,⟨Z2872,(R Z7248 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4308 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1438 u12 12),(R Z5288 u56 56),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2314 109),(R (R Z5870 u56 56) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3074,Z7481,Z3074,Z3074⟩⟩,⟨⟨Z994,(R (R Z4712 u56 56) u124 124),Z994,Z994⟩,⟨(R u16 Z1633 16),(R Z5414 u56 56),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2520 113),Z6742,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3322,(R Z7614 u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7779 u94 94),(R u1 Z39 1)⟩,⟨Z1165,(R (R Z4997 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1939,(R (R Z5641 u90 90) u126 126),Z1939,Z1939⟩,⟨(R Z2757 u56 56),(R Z7073 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z342,Z3883,Z342,Z342⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5783 u56 56) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2888,Z7407,Z2888,Z2888⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4460 u90 90) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R (R Z1514 u85 85) u94 94) u95 95),(R Z5314 u90 90),(R (R (R Z1514 u85 85) u94 94) u95 95),(R (R (R Z1514 u85 85) u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z6298 u85 85),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3169,(R Z7514 u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1016,(R (R Z4930 u12 12) u76 76),Z1016,Z1016⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z5451 u124 124),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u113 Z2552 113),Z6794,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,(R (R Z7652 u94 94) u95 95),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7797 u95 95),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),(R (R Z5013 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1986,Z5667,Z1986,Z1986⟩,⟨Z2802,(R (R Z7137 u94 94) u95 95),Z2802,Z2802⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4084 u12 12) u76 76),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1362,(R Z5240 u90 90),Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z5810,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2950,Z7429,Z2950,Z2950⟩⟩,⟨⟨Z906,Z4560,Z906,Z906⟩,⟨(R Z1543 u14 14),Z5362,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6410 u85 85),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,Z7558,Z3237,Z3237⟩⟩,⟨⟨Z1032,(R (R Z4946 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1772,(R Z5505 u56 56),Z1772,Z1772⟩,⟨(R u113 Z2603 113),Z6819,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3524,Z7673,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3810,Z7842,(R u8 Z160 8)⟩,⟨Z1242,(R (R Z5029 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2046,(R Z5723 u126 126),Z2046,Z2046⟩,⟨Z2827,Z7172,Z2827,Z2827⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4118 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1409 u95 95),(R Z5264 u56 56),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2242,(R Z5844 u124 124),Z2242,Z2242⟩,⟨(R u43 Z3009 43),(R (R Z7453 u94 94) u95 95),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z962,(R Z4636 u56 56),Z962,Z962⟩,⟨Z1586,Z5389,Z1586,Z1586⟩,⟨(R u49 Z2496 49),(R Z6578 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3276,(R Z7592 u85 85),Z3276,Z3276⟩⟩,⟨⟨Z1096,(R (R (R Z4962 u12 12) u56 56) u76 76),Z1096,Z1096⟩,⟨Z1849,Z5550,Z1849,Z1849⟩,⟨Z2660,Z6846,Z2660,Z2660⟩,⟨Z3578,(R Z7708 u95 95),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,Z7762,(R u65 Z25 65)⟩,⟨Z1153,(R (R (R Z4985 u12 12) u76 76) u90 90),Z1153,Z1153⟩,⟨Z1883,(R Z5602 u90 90),Z1883,Z1883⟩,⟨(R u113 Z2712 113),Z6872,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3862,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1304 u90 90),(R (R Z5050 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2087,(R Z5765 u124 124),Z2087,Z2087⟩,⟨Z2876,(R Z7258 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u109 Z663 109),(R Z4370 u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5297,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5978 u85 85),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3078,Z7485,Z3078,Z3078⟩⟩,⟨⟨Z998,(R (R Z4724 u124 124) u126 126),Z998,Z998⟩,⟨Z1638,(R Z5418 u90 90),Z1638,Z1638⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z7622 u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3713,(R Z7783 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1180,(R (R Z5001 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1964,(R (R Z5645 u90 90) u126 126),Z1964,Z1964⟩,⟨Z2763,(R (R Z7098 u85 85) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z346,(R (R Z4054 u12 12) u76 76),Z346,Z346⟩,⟨Z1321,(R Z5218 u56 56),Z1321,Z1321⟩,⟨Z2176,(R Z5787 u124 124),Z2176,Z2176⟩,⟨Z2892,(R (R Z7414 u85 85) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1518 u85 85) u95 95),Z5331,(R (R Z1518 u85 85) u95 95),(R (R Z1518 u85 85) u95 95)⟩,⟨(R u45 Z2337 45),(R Z6314 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3179,Z7527,Z3179,Z3179⟩⟩,⟨⟨Z1020,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5473,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7656 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7804 u95 95),(R u65 Z116 65)⟩,⟨Z1212,(R (R (R Z5017 u12 12) u56 56) u76 76),Z1212,Z1212⟩,⟨Z1990,Z5693,Z1990,Z1990⟩,⟨(R Z2810 u56 56),(R Z7141 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R Z4100 u12 12) u76 76),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1371,(R (R Z5244 u90 90) u124 124),Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z5816 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2962,(R Z7435 u94 94),Z2962,Z2962⟩⟩,⟨⟨Z922,Z4572,Z922,Z922⟩,⟨Z1574,Z5374,Z1574,Z1574⟩,⟨(R u16 Z2455 16),(R Z6422 u85 85),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3258,(R (R Z7569 u85 85) u94 94),Z3258,Z3258⟩⟩,⟨⟨Z1037,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1037,Z1037⟩,⟨Z1780,Z5527,Z1780,Z1780⟩,⟨(R u113 Z2616 113),Z6824,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3547,Z7680,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3817,Z7851,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1251 u72 72),(R (R (R Z5033 u12 12) u76 76) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2050,(R Z5743 u56 56),Z2050,Z2050⟩,⟨Z2833,(R Z7193 u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z503 78),Z4236,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1415,Z5269,Z1415,Z1415⟩,⟨(R u43 Z2247 43),(R Z5855 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),(R Z7457 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z980,Z4676,Z980,Z980⟩,⟨Z1590,(R Z5394 u124 124),Z1590,Z1590⟩,⟨(R u113 Z2508 113),(R Z6588 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3298,(R (R Z7598 u85 85) u94 94),Z3298,Z3298⟩⟩,⟨⟨Z1102,(R (R (R Z4966 u12 12) u76 76) u90 90),Z1102,Z1102⟩,⟨Z1857,Z5571,Z1857,Z1857⟩,⟨Z2667,(R Z6850 u94 94),Z2667,Z2667⟩,⟨Z3589,Z7728,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32123 ok32123)
