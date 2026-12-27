import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8389615723) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 810742501865848876) (lf 1384489) (lf 1384489)) (node (lf 869299194305118368) (lf 747672308155727880) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 876645) (lf 103366442434602) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3522833) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 94569274638376) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388872717) (lf 130851279847436) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 129754318340146) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44533509398537) (lf 3457359) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460461703204) (lf 131955623329876) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027432081) (lf 107762072190996) (lf 14027432081) (lf 14027432081)) (lf 1957999)) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 864792845495992488) (lf 9371810780636921724982) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2040025) (lf 6567806592340562624548) (lf 2040025) (lf 2040025)) (lf 68727329300565))) (node (node (node (lf 1597587) (lf 1711436585663037532) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 954870335600754742) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758931077) (lf 1098979473275912200) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 127554758180906) (lf 1990819) (lf 1990819))) (node (node (lf 42334217674763) (lf 3195173) (lf 42334217674763) (lf 42334217674763)) (node (lf 7449600043) (lf 113261241024556) (lf 7449600043) (lf 7449600043)) (node (lf 8117504253868195217548) (lf 855761998687109134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 109412288176133265261412394) (lf 1099008063799459948) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 936836693155233932) (lf 3408225) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702591025317) (lf 9150341752166807830558) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 11141382182) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1144046262788374758)) (node (node (lf 8191210140627843072142) (lf 12080930868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 14161182740) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810587) (lf 1044936279626416164) (lf 1810587) (lf 1810587)) (lf 139104664461525))) (node (node (node (lf 11074117765) (lf 14093884496544902398014) (lf 11074117765) (lf 11074117765)) (node (lf 94569476931722) (lf 1144052856904466556) (lf 94569476931722) (lf 94569476931722)) (node (lf 15637995717) (lf 765699906978791436) (lf 15637995717) (lf 15637995717)) (node (lf 15638241477) (lf 1507376) (lf 15638241477) (lf 15638241477))) (node (node (lf 774698310208405636) (lf 3506485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583834161) (lf 139650057355316) (lf 7583834161) (lf 7583834161)) (node (lf 114912858267791) (lf 101165808386068) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930661) (lf 8707800055974254477374) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136283269) (lf 3195245) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 7822230227550390878248) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778263) (lf 130852622024752) (lf 778263) (lf 778263)) (lf 13577312605488510992432)) (node (node (lf 1368227) (lf 14227767363) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 1071979318270083114) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 6567806593440074252326) (lf 8389369941) (lf 8389369941)) (lf 7986798647))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 11068532859376786292772) (lf 7600833256674315042832) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1044953874094915720) (lf 103363488645132) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577847527) (lf 15570108464) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124972175) (lf 3506497) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691405331) (lf 138551351017536) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395921) (lf 855765297221992468) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 129757942218856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12282159239) (lf 3506553) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8264961094718503436332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 1071961175657136190) (lf 2023623) (lf 2023623)) (lf 16577896691)) (node (node (lf 6641602578041397330052) (lf 16912449603) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019871287656606) (lf 1071979319612260414) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 855787294433984550) (lf 1826975) (lf 1826975)) (lf 1693419988264484952)))) (node (node (node (node (lf 1138821) (lf 17114833147) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 1135014320024813612) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 846770197561163784) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 12349423658) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3408153) (lf 9597722763) (lf 9597722763)) (node (lf 4228259883) (lf 112161460944936) (lf 4228259883) (lf 4228259883)) (node (lf 100344237589254090412032012) (lf 765699907113009166) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 134153036562548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724190736521) (lf 3375445) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079633) (lf 134150351650836) (lf 16175079633) (lf 16175079633)) (lf 7584211023)) (node (node (lf 10551960982613777367054) (lf 13087408144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1116998273120780456) (lf 9298276011418640646208) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761883) (lf 93469494558756) (lf 761883) (lf 761883)) (lf 139104933028083))) (node (node (node (lf 2483101701) (lf 139104664527069) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 1080971125838446656) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 8781505937789120135176) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 101167015542832) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3162407) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600015) (lf 136350985551916) (lf 7449600015) (lf 7449600015)) (node (lf 8707854109071898083468) (lf 97866064740366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 882809993186279486) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 6715425577628246376478) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 103365502828586) (lf 134704738771093) (lf 134704738771093)) (lf 1144045712696983758)) (node (node (lf 123708011454623) (lf 12215148598) (lf 123708011454623) (lf 123708011454623)) (node (lf 138551150149804) (lf 122608298491966) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728715) (lf 855787294299766820) (lf 1728715) (lf 1728715)) (lf 9298276040563618513108))) (node (node (node (lf 13221798021) (lf 140204578889967) (lf 13221798021) (lf 13221798021)) (node (lf 128654337392778) (lf 98965710602256) (lf 128654337392778) (lf 128654337392778)) (node (lf 14564335813) (lf 6272631652368769122316) (lf 14564335813) (lf 14564335813)) (node (lf 15906676901) (lf 129754989428784) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891447050372) (lf 3506487) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672361) (lf 116560447045686) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 10738630676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 130854635290686) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087049461892) (lf 3375473) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957927) (lf 9371765736944066543656) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 103366039699506) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13577312604388730732592)) (node (node (lf 29140078370853) (lf 15033172035) (lf 29140078370853) (lf 29140078370853)) (node (lf 1040447) (lf 127558314950704) (lf 1040447) (lf 1040447)) (node (lf 16980386013) (lf 801731996492890150) (lf 16980386013) (lf 16980386013)) (lf 16712130743))) (node (node (node (lf 1140924423) (lf 3178761) (lf 1140924423) (lf 1140924423)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 103366442188812) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 16375513136) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764490) (lf 3195205) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133602810945683) (lf 123158993305676) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027448525) (lf 846774596413046804) (lf 14027448525) (lf 14027448525)) (node (lf 139104396091565) (lf 134156257230956) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 153937533648916) (lf 3375485) (lf 153937533648916) (lf 153937533648916)) (node (lf 9076653869361651826838) (lf 8855364991469339918380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 13959954512) (lf 1777753) (lf 1777753)) (lf 16846315699)) (node (node (lf 8412526040113556504708) (lf 878296495940796446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028272) (lf 76974940848136) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 129753513033766) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905641238745)))) (node (node (node (node (lf 1138823) (lf 17114816747) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 878307492533633076) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 103363220209672) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1062952877561839658) (lf 1925351) (lf 1925351))) (node (node (lf 10403045515) (lf 3522841) (lf 10403045515) (lf 10403045515)) (node (lf 3288653839) (lf 131952670539816) (lf 3288653839) (lf 3288653839)) (node (lf 112713566560397) (lf 6272631653468280750094) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081641) (lf 13154844740) (lf 16712081641) (lf 16712081641))) (node (node (lf 114908697059465) (lf 3539285) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859460787) (lf 136355548954736) (lf 134702859460787) (lf 134702859460787)) (node (lf 8855446076609906966672) (lf 103365100175396) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140203907735787)) (node (node (lf 105014166282391) (lf 10940039198) (lf 105014166282391) (lf 105014166282391)) (node (lf 8254906419) (lf 9372026976508780085344) (lf 8254906419) (lf 8254906419)) (node (lf 1007691) (lf 855774093315014692) (lf 1007691) (lf 1007691)) (lf 139104664576181))) (node (node (node (lf 2483200005) (lf 1139548161054703836) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1008922877850550356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302181895) (lf 129751499767816) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 11945787440) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270329483268) (lf 3522861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288703017) (lf 105565196386356) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 12617629710) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250155) (lf 12752224318) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 7084369466302363254814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1062942981286101034) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129856946225)) (node (node (lf 123158188531870) (lf 12886237248) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362592287) (lf 122606552743972) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1098981674178215972) (lf 1663131) (lf 1663131)) (lf 9298262528114529304756))) (node (node (node (lf 4764803079) (lf 1148555360443547838) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416811) (lf 113259361976336) (lf 59926672416811) (lf 59926672416811)) (node (lf 14564237449) (lf 90169349013516) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 12751192112) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3440955) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416572945) (lf 138550679928886) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 90169885884436) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 129755526299716) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 253975) (lf 3506545) (lf 253975) (lf 253975)) (node (lf 135802505339063) (lf 9371954888128416448552) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 127555698163816) (lf 2023641) (lf 2023641)) (lf 132507057856721)) (node (node (lf 99517413531813) (lf 16107044931) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216672799) (lf 14161428530) (lf 69823216672799) (lf 69823216672799)) (node (lf 1135030266232471756) (lf 1044926379994775590) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114783927))) (node (node (node (lf 9740061023700435124228) (lf 3326217) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 112160789856286) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 1062952875548573708) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642341) (lf 1071957878330212402) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9346855575561) (lf 3293511) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 139651667968076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206735) (lf 936849887495585812) (lf 15101206735) (lf 15101206735)) (lf 130307497500845)) (node (node (lf 2080595987) (lf 3473789) (lf 2080595987) (lf 2080595987)) (node (lf 136901614297269) (lf 9150666019036560490540) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967257) (lf 15973220462) (lf 8120967257) (lf 8120967257)) (lf 66528306159701)) (node (node (lf 88859811120682653817520134) (lf 1135014319085289502) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028272) (lf 765699906710355976) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890896033) (lf 103365501911082) (lf 123709890896033) (lf 123709890896033)) (lf 1121531563521933528)))) (node (node (node (node (lf 1204363) (lf 1711436586065756268) (lf 1204363) (lf 1204363)) (node (lf 101716168335525) (lf 1116999922052169780) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953940565910645915652) (lf 1071931485487235080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990891) (lf 8707718980185845383210) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3473695) (lf 13624500363) (lf 13624500363)) (node (lf 7449485327) (lf 98967589650476) (lf 7449485327) (lf 7449485327)) (node (lf 130306155323533) (lf 828755799454334990) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 1062977067757174888) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114909770817677) (lf 3490139) (lf 114909770817677) (lf 114909770817677)) (node (lf 103916265447589) (lf 139654620758136) (lf 103916265447589) (lf 103916265447589)) (node (lf 1990867) (lf 765703206855852070) (lf 1990867) (lf 1990867)) (lf 140203907735759)) (node (node (lf 105014031999119) (lf 13087604776) (lf 105014031999119) (lf 105014031999119)) (node (lf 1414197357364723738) (lf 122605076348942) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1827037) (lf 846774597486788644) (lf 1827037) (lf 1827037)) (lf 139104933028021))) (node (node (node (lf 10000343173) (lf 9335178535360133824700) (lf 10000343173) (lf 10000343173)) (node (lf 368683) (lf 1080987068958376032) (lf 368683) (lf 368683)) (node (lf 1630343) (lf 78074720927756) (lf 1630343) (lf 1630343)) (node (lf 7852564517) (lf 127555697705008) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743109) (lf 3244337) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477609) (lf 123157382692916) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929432590) (lf 129751902421006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 15839232108) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5704425477) (lf 3309929) (lf 5704425477) (lf 5704425477)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 12349341744) (lf 729159) (lf 729159)) (lf 62129722695761)) (node (node (lf 319523) (lf 13691805772) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 122606686961702) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 129753378816036) (lf 6510321749) (lf 6510321749)) (lf 8121147447))) (node (node (node (lf 11208302727) (lf 3162371) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 136349106503696) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143113) (lf 846770197829599244) (lf 15638143113) (lf 15638143113)) (node (lf 16040927463) (lf 1071971067906097200) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3375425) (lf 87420906365067) (lf 87420906365067)) (node (lf 91882494649641645356941328) (lf 116561118134336) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192783) (lf 7010528441314304147476) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 129756331606096) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 8264952087519248678956) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728663) (lf 1507488) (lf 1728663) (lf 1728663)) (lf 132507124990160)) (node (node (lf 125906229469349) (lf 16643981379) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117023) (lf 1540179) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 7010564480006927826982) (lf 778271) (lf 778271)) (lf 13872496543863466164312))) (node (node (node (lf 92918464454789) (lf 3326221) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884109) (lf 131951999451166) (lf 130304812884109) (lf 130304812884109)) (node (lf 8634004080183119200394) (lf 107761535320076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1071960077353467954) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44533509398543) (lf 3490125) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573265) (lf 855787293226024980) (lf 123709085573265) (lf 123709085573265)) (lf 8855504637150434525356)) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 106115288703145) (lf 9371864822732938641460) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777877) (lf 846768000416923684) (lf 1777877) (lf 1777877)) (lf 68727597867093)) (node (node (lf 1035927981128999074) (lf 878307491728326696) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115691389089) (lf 6125057697579801018376) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 828760199379959850) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1121531562716496056))))) (node (node (node (node (node (lf 90119) (lf 1024123) (lf 90119) (lf 90119)) (node (lf 26940786663461) (lf 918841537910636588) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624304800) (lf 828753600028393480) (lf 106115624304800) (lf 106115624304800)) (node (lf 876647) (lf 855785095679164458) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3178773) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 98967321215016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 134149814779916) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 134152364916786) (lf 15638257833) (lf 15638257833))) (node (node (lf 10035389090457605750796) (lf 3490127) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1387172460461703188) (lf 136353669906516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 132506252353741) (lf 114359142055956) (lf 132506252353741) (lf 132506252353741)) (lf 62129856929871)) (node (node (lf 10551960965571011592206) (lf 3539327) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9150449853405433594024) (lf 9150539929242110165056) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 761939) (lf 828755800930730020) (lf 761939) (lf 761939)) (lf 68727329300533))) (node (node (node (lf 7158066364012550996100) (lf 139105067245805) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 1008913531129298998) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369674949) (lf 12349145096) (lf 15369674949) (lf 15369674949)) (node (lf 1597603) (lf 129753781469226) (lf 1597603) (lf 1597603))) (node (node (lf 42334217707533) (lf 3227941) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449436175) (lf 116559775957036) (lf 7449436175) (lf 7449436175)) (node (lf 8707800064226900869260) (lf 9529851918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 15839199340) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233928) (lf 3440993) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702591025301) (lf 9297915704756752678942) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 93469226172458) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1080995317913796814)) (node (node (lf 8191210140077751713934) (lf 12080144436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565801316524) (lf 116009483894820) (lf 105565801316524) (lf 105565801316524)) (node (lf 1827019) (lf 1062950678135930916) (lf 1827019) (lf 1827019)) (lf 139104664461493))) (node (node (node (lf 13221601413) (lf 14093884496544365527102) (lf 13221601413) (lf 13221601413)) (node (lf 128654404575394) (lf 86871082516496) (lf 128654404575394) (lf 128654404575394)) (node (lf 13356277897) (lf 87970325856268) (lf 13356277897) (lf 13356277897)) (node (lf 15638241445) (lf 104466221613104) (lf 15638241445) (lf 15638241445))) (node (node (lf 918813498284261508) (lf 3359031) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7583703057) (lf 105565330604086) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 103364831641620) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 114361960628286) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 98966046916740) (lf 3244397) (lf 98966046916740) (lf 98966046916740)) (node (lf 11437512780695877238806) (lf 8264952085320225423400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 974919) (lf 134151156957232) (lf 974919) (lf 974919)) (lf 111225344864161882050265136)) (node (node (lf 1400995) (lf 14228676692) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 14966816816) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 828755801064947750) (lf 8389369933) (lf 8389369933)) (lf 16712130803))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 11068532859376786292748) (lf 8855211853688846254096) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1044953874766020744) (lf 1062926485121531916) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040911047) (lf 1071986461069115440) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955787) (lf 3522881) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031301390908245950482) (lf 139650862661696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 1098959680723877908) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823949) (lf 130857453863016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 819742003734659206) (lf 3539321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 12751994942) (lf 1630359) (lf 1630359)) (lf 16846332147)) (node (node (lf 8412526040113757855906) (lf 16913031292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139650863194270) (lf 14161526846) (lf 139650863194270) (lf 139650863194270)) (node (lf 1843297) (lf 12617826342) (lf 1843297) (lf 1843297)) (lf 1693419988130267224)))) (node (node (node (node (lf 1204357) (lf 16980599027) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 819754099167117364) (lf 57727649128487) (lf 57727649128487)) (node (lf 614467) (lf 7010528434717234380808) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 855787294702420010) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3424537) (lf 10403029131) (lf 10403029131)) (node (lf 3288686607) (lf 113260972589096) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947084) (lf 87970460073998) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016101) (lf 1540280) (lf 16712016101) (lf 16712016101))) (node (node (lf 88520417992845) (lf 3391829) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702591025331) (lf 136354475212896) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206673) (lf 765702107344224292) (lf 15101206673) (lf 15101206673)) (lf 8523735147)) (node (node (lf 86441664369572064459407374) (lf 878307490117713936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1116998273120764072) (lf 8855446073854818779212) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778315) (lf 801730896981262372) (lf 778315) (lf 778315)) (lf 136905641320661))) (node (node (node (lf 4630585349) (lf 139104664527037) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 1135014321366990912) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670172895966150788) (lf 104462731952136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 103366038798384) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3227943) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567661961254) (lf 138550008840236) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1695823) (lf 1071957875914293262) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1044939579771912254) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 7527082316872943042590) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 855777398426681386) (lf 121510330671253) (lf 121510330671253)) (lf 1974385)) (node (node (lf 123708011454609) (lf 12214362166) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 1310803) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 936852087592583204) (lf 2056403) (lf 2056403)) (lf 9298276040563618513076))) (node (node (node (lf 7231862348606289805445) (lf 140204578824383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 100065222246416) (lf 1417261) (lf 1417261)) (node (lf 15638077637) (lf 738667307924226060) (lf 15638077637) (lf 15638077637)) (node (lf 16443547845) (lf 130854501072944) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 3522871) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416605713) (lf 123157516910646) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297806) (lf 6272631656766815633428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016824881924623630630956) (lf 134153170223166) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087049461892) (lf 3408241) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 8265069178910537269288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 855781796473192498) (lf 1777875) (lf 1777875)) (lf 132507192107241)) (node (node (lf 88253503491431971867082756) (lf 15033983072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341855) (lf 130856849883184) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 101166210220070) (lf 14832804045) (lf 14832804045)) (lf 17114783987))) (node (node (node (lf 2751537159) (lf 3211529) (lf 2751537159) (lf 2751537159)) (node (lf 130303739125925) (lf 98966650126366) (lf 130303739125925) (lf 130303739125925)) (node (lf 7181279307) (lf 1062950676525318156) (lf 7181279307) (lf 7181279307)) (node (lf 9076870068535266164902) (lf 103366442500146) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764486) (lf 3227973) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133602945163411) (lf 131955086458956) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573325) (lf 7010564470111323176980) (lf 123709085573325) (lf 123709085573325)) (lf 132507057627309)) (node (node (lf 153937533648904) (lf 3391869) (lf 153937533648904) (lf 153937533648904)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 15570567272) (lf 6510288981) (lf 6510288981)) (lf 9224480056519836713138)) (node (node (lf 1368103) (lf 878300893987373086) (lf 1368103) (lf 1368103)) (node (lf 175926223028272) (lf 720654014831771656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 134151559610406) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 136905641238713)))) (node (node (node (node (lf 1204359) (lf 1144052860663513322) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 954870335466537012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 855758700152225800) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1071960076816597034) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3359007) (lf 11476787339) (lf 11476787339)) (node (lf 7449485351) (lf 136350717116456) (lf 7449485351) (lf 7449485351)) (node (lf 130305886871693) (lf 738668407435853838) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803241) (lf 1044949475108126800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114909770817679) (lf 3359063) (lf 114909770817679) (lf 114909770817679)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 696403) (lf 1062939682751217700) (lf 696403) (lf 696403)) (lf 132507192090831)) (node (node (lf 105014166282383) (lf 13087522846) (lf 105014166282383) (lf 105014166282383)) (node (lf 1414164371210584090) (lf 1004392885984198664) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 614427) (lf 1044925280483147812) (lf 614427) (lf 614427)) (lf 134706483601589))) (node (node (node (lf 4630683653) (lf 1139548161054703804) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 1117009268907638868) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027736546106338197510) (lf 134149546344456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 12617973808) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743115) (lf 3359023) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 112162266251316) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 8781505941087655018510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 13154877508) (lf 15772246187) (lf 15772246187))) (node (node (lf 7748434236364146507923) (lf 3178857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 8264961087021922041886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1071950180540858410) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129856913489)) (node (node (lf 1008911880453079184) (lf 12885450816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8523358271) (lf 122608164306980) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 12617809956) (lf 2056347) (lf 2056347)) (lf 9298276040562678857908))) (node (node (node (lf 2617368583) (lf 1148555359906676926) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 116557896908816) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637979273) (lf 91268860657676) (lf 15637979273) (lf 15637979273)) (node (lf 7449944167) (lf 13153894448) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301739535) (lf 3506491) (lf 5301739535) (lf 5301739535)) (node (lf 62126769446953) (lf 139650191573046) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 91269397528596) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623227781164) (lf 8707908152260916215888) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 450583) (lf 3309941) (lf 450583) (lf 450583)) (node (lf 101717107859607) (lf 9372062974519473537064) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 129754721419372) (lf 1777815) (lf 1777815)) (lf 1085498367919587536)) (node (node (lf 95119098552453) (lf 16107724912) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 1507411) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 11140464678) (lf 794719) (lf 794719)) (lf 16577781943))) (node (node (node (lf 92918464454791) (lf 3195149) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460010125) (lf 113260301500446) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 12617613324) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642281) (lf 1098979476094484530) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854093) (lf 3375437) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089970077883973778) (lf 116562057658446) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16174948559) (lf 1062950677062189076) (lf 16174948559) (lf 16174948559)) (lf 139104127393965)) (node (node (lf 2080595979) (lf 3506557) (lf 2080595979) (lf 2080595979)) (node (lf 106115288719529) (lf 7822284277342989189172) (lf 106115288719529) (lf 106115288719529)) (node (lf 794713) (lf 16375873652) (lf 794713) (lf 794713)) (lf 68727329415253)) (node (node (lf 100616656707719) (lf 878300894658461736) (lf 100616656707719) (lf 100616656707719)) (node (lf 21475369008) (lf 87970057420808) (lf 21475369008) (lf 21475369008)) (node (lf 123709622460577) (lf 855777391849898026) (lf 123709622460577) (lf 123709622460577)) (lf 1121531563521933496)))) (node (node (node (node (lf 1335435) (lf 1711436586065756252) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 1135014320561684532) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 9127198728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 104465013653546) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228210727) (lf 100067101294636) (lf 4228210727) (lf 4228210727)) (node (lf 130305886822541) (lf 846770197963816974) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1099005864776204392) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817673) (lf 3539291) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916265447573) (lf 139654889193596) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728659) (lf 91270202916902) (lf 1728659) (lf 1728659)) (lf 140203773485263)) (node (node (lf 8191075032088930599054) (lf 11544059948) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138605) (lf 1004407180038225934) (lf 106115557138605) (lf 106115557138605)) (node (lf 1810643) (lf 8707664933691781955620) (lf 1810643) (lf 1810643)) (lf 136905641205973))) (node (node (node (lf 11074084997) (lf 1139544861982818492) (lf 11074084997) (lf 11074084997)) (node (lf 3020251147) (lf 1117015865977405536) (lf 3020251147) (lf 3020251147)) (node (lf 15503843527) (lf 6567707499954620760076) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 129754720993328) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3309873) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 131953475846196) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644899552838074382) (lf 765699907515662356) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722712141) (lf 15973449838) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5704687637) (lf 3342697) (lf 5704687637) (lf 5704687637)) (node (lf 34638307680295) (lf 8855446048566051340318) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 114359947362352) (lf 974937) (lf 974937)) (lf 62129722695729)) (node (node (lf 352291) (lf 13826023502) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 1004407181648838694) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 130852890460196) (lf 6510321741) (lf 6510321741)) (lf 8523800691))) (node (node (node (lf 13355786375) (lf 3195139) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 138548129792016) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766020804) (lf 8707628891700623392780) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16577798375) (lf 13959299120) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431691) (lf 3408193) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 8707628896098669903892) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127639757) (lf 130855843250256) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282159251) (lf 3424633) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 9150395803058917769260) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827015) (lf 104466222415934) (lf 1827015) (lf 1827015)) (lf 132507124957392)) (node (node (lf 99517413499013) (lf 16644595832) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551833759) (lf 1728700) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 1044936279760633894) (lf 1843423) (lf 1843423)) (lf 1693419988264583272))) (node (node (node (lf 9731907717) (lf 3375377) (lf 9731907717) (lf 9731907717)) (node (lf 846771849111306380) (lf 136350046027806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 114358605185036) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1098981675117740082) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175837705) (lf 3539277) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 138552290541646) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595473) (lf 1098981673104474132) (lf 132505178595473) (lf 132505178595473)) (lf 9298240007368015970476)) (node (node (lf 10671579283) (lf 3408255) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184565) (lf 9371873829932193398836) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885013) (lf 8560036937906308562980) (lf 16711885013) (lf 16711885013)) (lf 68727597867061)) (node (node (lf 1035920284480454790) (lf 954870334661230632) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115557171361) (lf 738665108900970504) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714698912) (lf 846774597889441834) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1121530463204868280))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1080958479508570156) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624272032) (lf 8560036922513145774088) (lf 106115624272032) (lf 106115624272032)) (node (lf 106994141370981130044981282) (lf 1062950678538584106) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3293461) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763625100) (lf 100066832859176) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 81373390077966) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803301) (lf 107764757495876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389090457605750792) (lf 3539279) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103916265447603) (lf 138552693194836) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085556881) (lf 127553281785876) (lf 123709085556881) (lf 123709085556881)) (lf 69826572574799)) (node (node (lf 10551960982613777399830) (lf 9663963152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1116998273120780468) (lf 9298113881832055013440) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761931) (lf 846770199440212004) (lf 761931) (lf 761931)) (lf 68727329169461))) (node (node (node (lf 872488965) (lf 139105067245757) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 954870336271843392) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295801989) (lf 855787292420718600) (lf 14295801989) (lf 14295801989)) (node (lf 8929278100447367282850) (lf 130853293113386) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217674757) (lf 3309861) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449600039) (lf 123156845821996) (lf 7449600039) (lf 7449600039)) (node (lf 8707854109071898132620) (lf 828760197500911630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 15973417070) (lf 16846266603) (lf 16846266603))) (node (node (lf 936836693155217544) (lf 3473761) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103915996881045) (lf 8264916051025648255006) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 801734202898137130) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1144046262788374734)) (node (node (lf 106113677910161) (lf 13087703092) (lf 106113677910161) (lf 106113677910161)) (node (lf 138551351550132) (lf 14161281072) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056415) (lf 1098979475154960420) (lf 2056415) (lf 2056415)) (lf 139104664330421))) (node (node (node (lf 11074183301) (lf 14093884494345342271550) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 92368640737296) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15638077639) (lf 1062937482385784844) (lf 15638077639) (lf 15638077639)) (node (lf 16443613413) (lf 114361826410544) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046280383705464964) (lf 3408183) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 112162400469046) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 855771900063236116) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930605) (lf 127556100358206) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116558232961156) (lf 3309933) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437512784544503480342) (lf 9150395800859894513704) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 581655) (lf 1310768) (lf 581655) (lf 581655)) (lf 13577312605488510795824)) (node (node (lf 1466531) (lf 15033172003) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 116011227922480) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 846770199574429734) (lf 15101305045) (lf 15101305045)) (lf 17114800375))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532859376786243596) (lf 8855355968876922372112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1044953874766004360) (lf 9395634188) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040911015) (lf 15838576688) (lf 16040911015) (lf 16040911015))) (node (node (lf 711647915559436422) (lf 3547567) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 100617462112403) (lf 113263388508236) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192721) (lf 9932505108) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823917) (lf 134155988795496) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 153933104447496) (lf 3187075) (lf 153933104447496) (lf 153933104447496)) (node (lf 9076653869361651925142) (lf 9297978762848117375020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 1062957274937262148) (lf 2023575) (lf 2023575)) (lf 16443662515)) (node (node (lf 8412490009117514285188) (lf 17046986878) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139650796011678) (lf 14966833214) (lf 139650796011678) (lf 139650796011678)) (node (lf 12986944728738600517712) (lf 104464745218086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775554793)))) (node (node (node (node (lf 1335429) (lf 16980599019) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 878301994975412276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 8781415865796572561416) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 936852087995236394) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3473689) (lf 11476770955) (lf 11476770955)) (node (lf 7449485355) (lf 116559507521576) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323595) (lf 1071944681774759950) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899561) (lf 1071961177267748926) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114908697059469) (lf 3424597) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995749) (lf 138553498501216) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948497) (lf 90170691289124) (lf 16174948497) (lf 16174948497)) (lf 8523735143)) (node (node (lf 88521357615247) (lf 1080971122617221136) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228276267) (lf 9150593983432754987092) (lf 4228276267) (lf 4228276267)) (node (lf 680011) (lf 101166076002340) (lf 680011) (lf 680011)) (lf 136905641320629))) (node (node (node (lf 2483134469) (lf 139104664395965) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1080976073842098252) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 107761266884616) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 855781789896425520) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483274) (lf 3424553) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11142328842870677880846) (lf 139649520484396) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 44535523139655) (lf 12349194254) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 1062953978281427006) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3162467) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 7600869293167915466782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 882798996190953514) (lf 134704470204565) (lf 134704470204565)) (lf 62129856946281)) (node (node (lf 105563922088080) (lf 13087719478) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362592311) (lf 1728672) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 1044938478649671716) (lf 1728667) (lf 1728667)) (lf 9298276040563618382004))) (node (node (node (lf 1006706695) (lf 140204310388927) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 105562780467216) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366537) (lf 846766899294666764) (lf 14027366537) (lf 14027366537)) (node (lf 16443547813) (lf 1540144) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 131953610063926) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 828752501322055700) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016382146554406048989228) (lf 114362363281476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 116560313360516) (lf 3457393) (lf 116560313360516) (lf 116560313360516)) (node (lf 135802102669491) (lf 9150512894450206359592) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 11946688562) (lf 1827033) (lf 1827033)) (lf 132507192107217)) (node (node (lf 88255274378863047984037892) (lf 16107044899) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 1728560) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 103365233475622) (lf 16980353237) (lf 16980353237)) (lf 16577880247))) (node (node (node (lf 1140924421) (lf 3227913) (lf 1140924421) (lf 1140924421)) (node (lf 103915460059277) (lf 100066161770526) (lf 103915460059277) (lf 103915460059277)) (node (lf 7181295691) (lf 12349177868) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 855785096216035378) (lf 1908841) (lf 1908841))) (node (node (lf 927828394254614662) (lf 3293509) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 819754100241744018) (lf 136353133035596) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132505178595533) (lf 97866467393556) (lf 132505178595533) (lf 132505178595533)) (lf 139104127590605)) (node (node (lf 153937533632520) (lf 3416479) (lf 153937533632520) (lf 153937533632520)) (node (lf 106115288719541) (lf 9150593961442522431532) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901717) (lf 1099008062188847212) (lf 8120901717) (lf 8120901717)) (lf 2007157)) (node (node (lf 3691323431) (lf 918841536971112478) (lf 3691323431) (lf 3691323431)) (node (lf 21475369022) (lf 78074452492296) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 801734195516145706) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136905641107641)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 1008905283517022260) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412128261) (lf 1044909887320358920) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 1098981674580869162) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3408159) (lf 13624270987) (lf 13624270987)) (node (lf 4228259855) (lf 138549740404776) (lf 4228259855) (lf 4228259855)) (node (lf 130306155323589) (lf 90169483231246) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145129) (lf 1062963873617641552) (lf 16175145129) (lf 16175145129))) (node (node (lf 88520417976457) (lf 3424599) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573477) (lf 139654083887216) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 1098968479770247204) (lf 1745107) (lf 1745107)) (lf 140203907735783)) (node (node (lf 105014032031895) (lf 11274616867) (lf 105014032031895) (lf 105014032031895)) (node (lf 1414197357364789290) (lf 122604673695752) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1007643) (lf 11006246948) (lf 1007643) (lf 1007643)) (lf 139104933028069))) (node (node (node (lf 4630814725) (lf 1139548161054572732) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962452104) (lf 1135023667417153620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695943) (lf 720654015100207116) (lf 1695943) (lf 1695943)) (node (lf 7315693605) (lf 104465953177648) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787531) (lf 3457327) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 113261777895476) (lf 3288702993) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 104463134605326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 13960183888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9150404802561591132190) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 1098971778305130538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129856913457)) (node (node (lf 123158188531856) (lf 13087801408) (lf 123158188531856) (lf 123158188531856)) (node (lf 4362592311) (lf 1044957720103157796) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 104464611000356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2023543))) (node (node (node (lf 9597689991) (lf 1148553160883421374) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 123154966773776) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638143185) (lf 765688905688498188) (lf 15638143185) (lf 15638143185)) (node (lf 7047274567) (lf 1044949469739221040) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 3522875) (lf 5301723147) (lf 5301723147)) (node (lf 62125695639569) (lf 112163071557696) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434573) (lf 765693303735009300) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091627) (lf 8781695128555888640080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3691241495) (lf 3252619) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 9372080988917983051816) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 130854233047150) (lf 1728711) (lf 1728711)) (lf 132507124990184)) (node (node (lf 125905692598437) (lf 16643981347) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691372703) (lf 1728696) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 828760199111524390) (lf 778319) (lf 778319)) (lf 9372063017957968363702))) (node (node (node (lf 9731907719) (lf 3244301) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772278987) (lf 8707718963693170966540) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 12349489202) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44531361898509) (lf 3391821) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 123159127523406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14027448465) (lf 1098979474081218580) (lf 14027448465) (lf 14027448465)) (lf 9298240007368016167116)) (node (node (lf 253979) (lf 3539325) (lf 253979) (lf 253979)) (node (lf 136902151184567) (lf 9150449850652492824628) (lf 136902151184567) (lf 136902151184567)) (node (lf 991321) (lf 747687701318516772) (lf 991321) (lf 991321)) (lf 68727329415221)) (node (node (lf 127005875314855) (lf 819747502097350696) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691421881) (lf 1062937482117349384) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764496) (lf 1071950177184907306) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1121531563521802424)))) (node (node (node (node (lf 1597579) (lf 1711436586065690716) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 1144013272338382900) (lf 128104447402149) (lf 128104447402149)) (node (lf 14295867589) (lf 103366442156040) (lf 14295867589) (lf 14295867589)) (node (lf 1925283) (lf 107763548586026) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3522847) (lf 1155085) (lf 1155085)) (node (lf 2886000655) (lf 105564659515436) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629901) (lf 93468018163726) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 15570763880) (lf 7449976939) (lf 7449976939))) (node (node (lf 720655664502898824) (lf 3318163) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702859493557) (lf 6641584558137745408030) (lf 134702859493557) (lf 134702859493557)) (node (lf 1744981) (lf 855775199403425830) (lf 1744981) (lf 1744981)) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 13087637548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 1071979316391034894) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810635) (lf 97867541135396) (lf 1810635) (lf 1810635)) (lf 136905641205941))) (node (node (node (lf 13221568645) (lf 2089087) (lf 13221568645) (lf 13221568645)) (node (lf 7181017131) (lf 1135039060579942512) (lf 7181017131) (lf 7181017131)) (node (lf 13893165191) (lf 81373255860236) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 130854232637488) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 3162419) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 136351522422836) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967755) (lf 87970862727188) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722712109) (lf 16376103028) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10182981059645083369476) (lf 3391851) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11437260579116744491030) (lf 9371954882630858309662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729111) (lf 127554087092272) (lf 729111) (lf 729111)) (lf 62129722499121)) (node (node (lf 417827) (lf 14227767331) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 1044957720237375526) (lf 8523358271) (lf 8523358271)) (node (lf 8389402717) (lf 134151425392676) (lf 8389402717) (lf 8389402717)) (lf 8523800679))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 139647641436176) (lf 59926672416781) (lf 59926672416781)) (node (lf 972891882010476680) (lf 93467883945996) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638257863) (lf 1062977062656868400) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 3440961) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 131954281152576) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434513) (lf 93468420816916) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127639725) (lf 134154378182736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 129754989854828) (lf 2023647) (lf 2023647)) (lf 132506990739664)) (node (node (lf 125906229502117) (lf 16912449571) (lf 125906229502117) (lf 125906229502117)) (node (lf 105565935550622) (lf 1540191) (lf 105565935550622) (lf 105565935550622)) (node (lf 1827023) (lf 1098979475289178150) (lf 1827023) (lf 1827023)) (lf 1693419988264583256))) (node (node (node (lf 11342585993) (lf 3440913) (lf 11342585993) (lf 11342585993)) (node (lf 1062952877763674276) (lf 138549069316126) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710789) (lf 127552744914956) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 12617924658) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44531361882121) (lf 3359055) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 139651802185806) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101206733) (lf 12617678868) (lf 15101206733) (lf 15101206733)) (lf 9298226494919463764140)) (node (node (lf 10671579275) (lf 3441023) (lf 10671579275) (lf 10671579275)) (node (lf 136901614280873) (lf 9371900851529957670964) (lf 136901614280873) (lf 136901614280873)) (node (lf 1843417) (lf 91270471270436) (lf 1843417) (lf 1843417)) (lf 66528306045013)) (node (node (lf 8486322021408760414342) (lf 1008898686447255592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118368) (lf 8560027915313891016712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013431976446263456) (lf 7010564482205951082538) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2056315))))) (node (node (node (node (node (lf 1106053) (lf 1007723) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 1080971124496269356) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115490054304) (lf 765686706665242632) (lf 106115490054304) (lf 106115490054304)) (node (lf 1892581) (lf 1098979475557613610) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3375385) (lf 2885804043) (lf 2885804043)) (node (lf 3288686631) (lf 105564391079976) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114947140) (lf 747685508603494414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145189) (lf 129754990051436) (lf 16175145189) (lf 16175145189))) (node (node (lf 10035389090457605734408) (lf 3293521) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579089) (lf 129752305074196) (lf 132505178579089) (lf 132505178579089)) (lf 8523751535)) (node (node (lf 10551960982613777399822) (lf 10939924496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1116994424628740264) (lf 9371954901322555981888) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1007709) (lf 8707628904894762926116) (lf 1007709) (lf 1007709)) (lf 112434676543674628493180980))) (node (node (node (lf 1409359877) (lf 139105067180221) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160357) (lf 1008913531800387648) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 12617580552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 134151828045866) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3326245) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449403407) (lf 131952938975276) (lf 7449403407) (lf 7449403407)) (node (lf 8707854107422429315212) (lf 846774596010393614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 16376070260) (lf 15906726091) (lf 15906726091))) (node (node (lf 3422724115) (lf 3490145) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 9371720695450234617886) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307415701) (lf 101166479573034) (lf 119311307415701) (lf 119311307415701)) (lf 1144046262788341966)) (node (node (lf 123705863954577) (lf 12214255651) (lf 123705863954577) (lf 123705863954577)) (node (lf 138551351550124) (lf 116010423418930) (lf 138551351550124) (lf 138551351550124)) (node (lf 1826971) (lf 12349374500) (lf 1826971) (lf 1826971)) (lf 134705544077493))) (node (node (node (lf 13221666949) (lf 115457101795695841518534718) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 94567664025616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15637995657) (lf 10738565132) (lf 15637995657) (lf 15637995657)) (node (lf 15906676933) (lf 127555966140464) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401546) (lf 3424567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 113261912113206) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125297862) (lf 1098966279941685268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 129755123646526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 116560313360530) (lf 3342701) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015777091763) (lf 9371756729744811786280) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 101167016443954) (lf 974871) (lf 974871)) (lf 13577312605488242360368)) (node (node (lf 1351717) (lf 15033720928) (lf 1351717) (lf 1351717)) (node (lf 516127) (lf 122608297689136) (lf 516127) (lf 516127)) (node (lf 15101305037) (lf 93469628776486) (lf 15101305037) (lf 15101305037)) (lf 16712130791))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 92369580261406) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 97865930522636) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 15972810800) (lf 16577781927) (lf 16577781927))) (node (node (lf 927820697673220230) (lf 3178821) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133602945179827) (lf 116561923440716) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716465226540220432) (lf 828760197903564820) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104396091597) (lf 130857722298476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056275651919880) (lf 3219847) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076626847213796245654) (lf 8855355984270085161004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 13154648132) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880243)) (node (node (lf 8412526037914533249156) (lf 17047249022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 720652915320127496) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 127554489745446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905775554745)))) (node (node (node (node (lf 1597573) (lf 17114816755) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 864790095440904244) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 101164196954120) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1044938479052324906) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3490073) (lf 13624254603) (lf 13624254603)) (node (lf 4228259879) (lf 123156577386536) (lf 4228259879) (lf 4228259879)) (node (lf 114912724082829) (lf 10738581518) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241449) (lf 12752191550) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520417992841) (lf 3490133) (lf 88520417992841) (lf 88520417992841)) (node (lf 103915996995733) (lf 139653010145376) (lf 103915996995733) (lf 103915996995733)) (node (lf 132506252353681) (lf 101166076919844) (lf 132506252353681) (lf 132506252353681)) (lf 8523735119)) (node (node (lf 105014166282395) (lf 1144021517400522768) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228276251) (lf 9298240000213807661152) (lf 4228276251) (lf 4228276251)) (node (lf 1007699) (lf 103365099257892) (lf 1007699) (lf 1007699)) (lf 139104664576213))) (node (node (node (lf 4630618117) (lf 139104127525053) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1135019269370642508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6912860231) (lf 127552476479496) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 1062947375842476080) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3391789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11142328850567661961230) (lf 100067638165556) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 61028331806735) (lf 1071960074937548814) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1098982775300456510) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 7822230222052832739358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 1044928582776586282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856946257)) (node (node (lf 123156108132496) (lf 12885426211) (lf 123156108132496) (lf 123156108132496)) (node (lf 532543) (lf 1004393987374891044) (lf 532543) (lf 532543)) (node (lf 2056395) (lf 1062952877159186468) (lf 2056395) (lf 2056395)) (lf 9150688575524852891828))) (node (node (node (lf 2617319431) (lf 1148555360443678942) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 112159850332176) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143173) (lf 8707601870102859120652) (lf 15638143173) (lf 15638143173)) (node (lf 15369543845) (lf 1071961172301299760) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080514063) (lf 3391803) (lf 2080514063) (lf 2080514063)) (node (lf 62125695672337) (lf 136351656640566) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 846766899831537684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630434348) (lf 127556503011396) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9150593959243499175976) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 114361558630480) (lf 1777863) (lf 1777863)) (lf 132507192074449)) (node (node (lf 88255274414891845003001860) (lf 16107462768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1826864) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 855775192826642470) (lf 16980353229) (lf 16980353229)) (lf 17114783975))) (node (node (node (lf 2751602697) (lf 3293449) (lf 2751602697) (lf 2751602697)) (node (lf 130304812884139) (lf 105563719991326) (lf 130304812884139) (lf 130304812884139)) (node (lf 13893214411) (lf 936852085981970444) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1062950679075455026) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849698) (lf 138552156323916) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 114912858316945) (lf 103366442254356) (lf 114912858316945) (lf 114912858316945)) (lf 139104127590573)) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 101717107974313) (lf 9298167914032467279916) (lf 101717107974313) (lf 101717107974313)) (node (lf 729173) (lf 15839002732) (lf 729173) (lf 729173)) (lf 68727597867123)) (node (node (lf 3691307015) (lf 1080971123556745246) (lf 3691307015) (lf 3691307015)) (node (lf 175926223028272) (lf 81372987424776) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961569) (lf 101166478655530) (lf 123709890961569) (lf 123709890961569)) (lf 136904835801273)))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 1597575) (lf 1597575)) (node (lf 10920940892388331929608) (lf 1116991674574110772) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 11953940561512599404548) (lf 1062924286098276360) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 12617859114) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3440927) (lf 11476885643) (lf 11476885643)) (node (lf 7449600049) (lf 139649252048936) (lf 7449600049) (lf 7449600049)) (node (lf 114912724033677) (lf 91268994875406) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016041) (lf 13960151120) (lf 16712016041) (lf 16712016041))) (node (node (lf 114908697043081) (lf 3391835) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573461) (lf 138555109113976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 11007164452) (lf 1728707) (lf 1728707)) (lf 132507192058063)) (node (node (lf 105014032031887) (lf 11275624488) (lf 105014032031887) (lf 105014032031887)) (node (lf 1414197357364789274) (lf 1044957718224109576) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 104576584825608356753915930) (lf 828760198977306660) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104933028053))) (node (node (node (lf 9463472261) (lf 1139548160517701820) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1144030866671910996) (lf 1400875) (lf 1400875)) (node (lf 1892551) (lf 7010402336126691033100) (lf 1892551) (lf 1892551)) (node (lf 7852564549) (lf 114361557975088) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3211569) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 116560312827956) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 9002947934765865107470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 15570796648) (lf 1941613) (lf 1941613))) (node (node (lf 5704425491) (lf 3228009) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424645268) (lf 7527136360068471586846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 11409817642) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856716849)) (node (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 14161313828) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810525) (lf 127554355527716) (lf 1810525) (lf 1810525)) (lf 8523817079))) (node (node (node (lf 10134560903) (lf 9408965512754617893054) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964941) (lf 131951059927056) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638077577) (lf 828755799320117260) (lf 15638077577) (lf 15638077577)) (node (lf 7047274535) (lf 1062963868517138480) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301854223) (lf 3350935) (lf 5301854223) (lf 5301854223)) (node (lf 62126769446929) (lf 113262583201856) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 828755799856988180) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 8781713142954398154832) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3691175943) (lf 3375481) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 6715425585324827770924) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 134152767930484) (lf 2023635) (lf 2023635)) (lf 1085498367919587536)) (node (node (lf 99517145063557) (lf 16644333688) (lf 99517145063557) (lf 99517145063557)) (node (lf 140200686117047) (lf 1827000) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 846774597621006374) (lf 1040479) (lf 1040479)) (lf 2039929))) (node (node (node (lf 11342520455) (lf 3293453) (lf 11342520455) (lf 11342520455)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 104463000387596) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960349040680) (lf 855787295239290930) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 26939175854089) (lf 3440973) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 131955220676686) (lf 1482805) (lf 1482805)) (node (lf 132506252353743) (lf 12349243412) (lf 132506252353743) (lf 132506252353743)) (lf 9298240007368016167084)) (node (node (lf 221203) (lf 3359103) (lf 221203) (lf 221203)) (node (lf 136901614297257) (lf 9298023803242437673012) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272277) (lf 828753601907441700) (lf 15101272277) (lf 15101272277)) (lf 68727597867109)) (node (node (lf 819747502366670982) (lf 878301994170105896) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421857) (lf 10738532360) (lf 106115691421857) (lf 106115691421857)) (node (lf 8302034753247350751392) (lf 11408900138) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1335443) (lf 14020088513050675347548) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 878307492667850806) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369609413) (lf 1044936277747367944) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 114360618450986) (lf 1990851) (lf 1990851))) (node (node (lf 42332338626571) (lf 3178789) (lf 42332338626571) (lf 42332338626571)) (node (lf 7449436199) (lf 112161729380396) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132676) (lf 103363622862862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 1071986466035187820) (lf 7315742763) (lf 7315742763))) (node (node (lf 936828446616682632) (lf 3375457) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1071947981517602854) (lf 64327135043605) (lf 64327135043605)) (lf 9372026984762366017742)) (node (node (lf 8191210140627843104910) (lf 12080021539) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472877) (lf 116009215361044) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056413) (lf 103366442385444) (lf 2056413) (lf 2056413)) (lf 136905641074869))) (node (node (node (lf 10000375941) (lf 14093884496544902529118) (lf 10000375941) (lf 10000375941)) (node (lf 352267) (lf 1135043458626453624) (lf 352267) (lf 352267)) (node (lf 14027382981) (lf 738678309214519308) (lf 14027382981) (lf 14027382981)) (node (lf 16443580645) (lf 134152767569968) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3391797) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 138550545711156) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967751) (lf 801728704534691860) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792478797) (lf 107764890763326) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 7527082322370501181480) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 680007) (lf 129753110380592) (lf 680007) (lf 680007)) (lf 62129454063665)) (node (node (lf 1351843) (lf 14228414548) (lf 1351843) (lf 1351843)) (node (lf 69823350956063) (lf 122608164356138) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 765703199339659302) (lf 6241820749) (lf 6241820749)) (lf 8523800631))) (node (node (node (lf 11208351879) (lf 3293443) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 6715389541134645952528) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476048404616) (lf 101164465389580) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257831) (lf 1071984262045827120) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431687) (lf 3473729) (lf 113809185431687) (lf 113809185431687)) (node (lf 7717953587) (lf 136352327729216) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192781) (lf 101165002260500) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 8781713156148537688168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282224791) (lf 3473785) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 9371756731943835041836) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 1540256) (lf 1826967) (lf 1826967)) (lf 7852679219)) (node (node (lf 125906229436549) (lf 16912769148) (lf 125906229436549) (lf 125906229436549)) (node (lf 139650863194294) (lf 1827004) (lf 139650863194294) (lf 139650863194294)) (node (lf 2089183) (lf 12349390886) (lf 2089183) (lf 2089183)) (lf 13872496543863466164312))) (node (node (node (lf 756683911430455428) (lf 3457297) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 139648580960286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162629) (lf 129751768203276) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712016103) (lf 104465550524466) (lf 16712016103) (lf 16712016103))) (node (node (lf 44533509398541) (lf 3440975) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987297813) (lf 123159530176596) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 104463537258516) (lf 16174948557) (lf 16174948557)) (lf 9298240007367613317292)) (node (node (lf 86871821664394) (lf 3473791) (lf 86871821664394) (lf 86871821664394)) (node (lf 136902151184553) (lf 9150666023434607001652) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711950553) (lf 765702099828031524) (lf 16711950553) (lf 16711950553)) (lf 66528305913909)) (node (node (lf 1035927981061849222) (lf 1008913530189774888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624304824) (lf 90169080578056) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 8707664936990316838954) (lf 843877) (lf 843877)) (lf 8523849851))))))
set_option maxRecDepth 524288 in
private def p41991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41be1d18e4c9f5f1a8c3a58faea0db04b4176506b8746357a834cf1502d1419e0a89004a0cb172441a5063857e0fba7f5c6851fd54186449897920bf23641f7505d8bb2033c0c4505b8a7a17a282cc2dd1cf9415e1608e4ca0ab1e343ce8624a08f1f142ef87890f2a202482350538bb20f1c0c250518ff218fc3d8504986720f0c82450018b7a4002827c921209b25b44b5904b9006206a824c2f705de0b7473b5047909e411638887150c493fce2eb8ff2a08725e448f50419126061281fc5e107aa40f60af819c9fe717a448f8979112625dc7f950178bae405a810c5db204140ee0be80d90335242e2b785131215232e47288caa0733bec81bc3ed206b249c49488e09ff716e47fd50338b021a443fc5031923e40be4bc8976a05b1a443ae502b8b9e1b9c41b50298bae1efc1dc88409ff704ec7fd5027923e3bea812c5d70f7e0f4442050238ae617a2810c57b0b8a17e280fc841203b25dc4bc901b91b20fb280cc7071085405e2de8fcd1ff225ac29d896d124217a280ac175100617640aa82dd07860e5c467896d112a0612809c3c11cfd40463df83b91ff1403e3df8ff89fe3176c7f8500d85820fba805c43508c54026792881aa00f25b44b550058bb20ec40ba8184a007243c4948973103540064018fff90363ff67928efa921b25744864ffb8a2615ac2928f2b1df53fe62eb87ff1f9a21047fbc96b1feb25b44bd490b8a4a05a4444c90b12da22227f9c1850a8e21027f8c57f1fbd3fbe32c884e9fdb206c2f48f259e4a25aa7f5c7c50bbe19e431288110e22213a7f4c0d102093f9e28a879b1fcb3cb43124fe38f121e54312489b9252226a7f0c7c90fe93f7e2e485f89fbb15943fa4fdb80ce04127ecc7dd1faf249c49489609fab0fb47e9c8931fa325e446c4fcf8bbe1f144284fcd8ffe206a37fc5db0dfd3f2e3e28fc98f3e3f1e2bd87f49f8b05f40ce41cd806a07327e1c5cb083a14c27e0c57502d53e6e0468f4e8cd319a433385669e5f1abc39043838fa221421aac1c107060d542b386691f350e0e0e081f907061f1c7974fbf8c32187409882f29f7b1874308805903f53eee01f80c89f7325847dbc929111d3ed6325852d0f653ece31e86989f6318fc34c4faf8c7a1be2123c1c3011a09b41234fad8d52023413882469f07197c7c14fab9056191437e40cb812e16d2063c0c70012032a7d4c5810acd3e9e3548242862f071418b4fa58c961eaa7a0c54f0aa23d027d1c6590e410c5e09683171ea53e862e285329f3f1f247cec5810d2e1fda7cdc06303f53e6604982449f2f1024242841a91db24744764f95825a3e4e01f81429f23196c312483b8e5a20ea7c7c43900453e36204851f08313e2e1d883ad16513e2604180f3014d3e1e2bc85668d971a7c31a86ca9e5f19a42b347fb808e3cba3f9c7f30aa21fea49bc955126d3e1635186f69f07017c0ff487392ce21ca7c0c5cf10693dfe4bc89569efb1864390485990b2001242dc85b00093dee0cc80e49ef31ac42da4f7792aa250a215c40d093610aa7bac1bf008a0c940f449538af214ca45ec965117922460b5886790ce224249fc6430eb91e1e2d784a489531e1c09e84a912a520ee34e86530d96181449f8965125920ce419859f10753dce206842a9ee3018c2b34f6f8cb21a627b6c1bf008209cc0f04f6b80be07ea7a8c1f703f200443088248985306fc7a84947837e30a2431c863128d22a64b288a89ed306fc024864f03cd22ae3188409005e121420d87850da1217642e88aa9ecf1a9435385b49ecb05841b44f638eca1eaa442c6a9048921862bd85348953218444244a3895216742514f618da202bc7afc94510ef247443b4f5d90ea3d6e4aa88ea9eb306fc024864f03c93d5e4a188a392aa228a7aac6b30132091a7a9c76505e53d46326876505e6002c0f44f4f8d5e0912614c2ed05de002c30581e88dff17142bb85f68df71bec30486fe983321ec609c97911253036323883081d7152444b895d122903a6074801101d5302e3b283150f5d301e6038c0b18260a8460c4c0b851a0a246144c07980e303414b8c0a9e9b02642da4f4b8c4a1c5c37c4f4981261aa41244f478cca1a8c3944f4587e23d0e4ad895d11b93d062ed85f3109e16bc2634f3f8bb615f428585f69e7b176c28a85770acd2ff6105820317f93cee2ed857f0bf13c862ee8f209e73113c22085669e6f1abc3914f358d62091274ccf350e7e1cf474c4f359c721ce471d4f339e12068c798c17d0045119621b843903fd117e232854f08bd3cbe206852d0c9610aa796c6ad0d5616d2795c9211e5325b44854f2782fa026a792c96d124112262348488920711dc267486590ca240a78fc57d0bb613c478f859d0be915062a3854110813c8e2ee843508de13a42644f21886a133278fc4350bb613c42644f1d8bb613f42e385f49e3711bc24f4f198ed20bca393c6af04911c9639386110e493c5e0b58f15912625e44434f138fa20f8a788c5d902ea20140c38f0f90823c3644d892913013c2e04b82469e1305640bd81a29e0f1b6c782c6ed0c493c0e36e86ef0c493c061d68eff85ba0d02181c2dd06053bf62ba87dc9df7174c2b585b90bd13be60ce817b02853bde0aa81849deb174c27285730bd93bce2dd85d309c217962b985e49de3022c04785b49ddf04b41784eed836e0732775c03f0185) (q (ReplayFast.packedGroup 6 0x473633687f2a3971fd43f9912f0f8642d23fbc5810d221fda8e4c811101e1c547f590550fe5068e2f081a2a38f10dc2b351c58d863b628e1c43509ea118a8e0c6c31add46fe0a985e58ae6174c0b590a10bc946f62b98efb11232244495508f82a2423a8ddc581225946e687187dca36f0f6c81e51b582a60d12893c5150f42449a7f7c7cf1fdd46ce3d0878f208946c64048382a2ab04ec8aa51af8daa43828d6c5dd086a159a8d5c3cf218946a617f8d9ea34f439c44a503b8bc240ea8d2c66d08b53dde2ed85c709fa17da475c6cd1eee23aa8d1c97311f324a447c51a1921e25ca281c5db0a05467e3fa87f90f1a3faa876d0ed0fbd467606c80dd0045466e16a8e4c9127255c4bc8893219517a62e985e8a3331de48ca51978f721f728cac8031fd9447e0a8911ea3270f24862496b92da25ac40d51918fe220c433686b70e85463e18d8380a31b17640a88184a31706c46a250af837e42ba8c4c7990fe9461e1d783eea30b427c0b55183826a41fa8c0c80d101618928bfc4ef093d45f633987b70fc145268a487f2a2f742840b251798dc245e2445c88b12ba23741f6488f9252223c0b251418f7245028bcc6d50c4945de2e490d6a2eb0c6c1d151738f221e8c82251718fc2255c4bbc9790bae25dc4204fdf8bb63f7a855c5d3100a42ac2f4516f9fae1f828b6c88722d725e44bb8ff4a2d3247c8b3c97912ee40664029018a2cb1b9c41950b38f921e641b887f4a0330f242eb90189feb201485948cf9fea233a7f9cff322c714f429d8f0ea227175c40287b70fc2444c4ab51618bbe1c6442788530fa20f728afc571100a0f2c7f950838bc210d427a9082a2bb1ee43f0515b857607b468d43838bc20f6c1c151598bc21c64070884f0ac242e2887c8050bae443a297c0bb0045148e2898522884714bc83e84230df1455e89f83f2a2ab1dfc48551538a1e06b287cc5d921f1231e44b895d118e44828a8c6a321c114ce2bd8532a29f0b4c1f8514d837e0cba899c7c50fe9217e197913306610016002891d10bd408e2ec90229e9f070c7a7514b82a205a28a4c74b10654516037816a9def17641e88ef6a26701140f250cb8bb2432a84ac4352129257e3f087052266257a487c929121d2206472888091fb25e447e48858bae1edc8a2416d838622120b2c16d0a7a05928a3c3cf224145163838747108a40bc4a451438fe242147f5514182a607b489b83451186236289fc169227b427c46e45338a2a14ca89dc53d0a760d1283ec51520f93f0e28a8fc2a273238c1f95137857244d61da83e8a2671d1c4a6c94f12993f762a98fdca263173c3738830a25f1f1c33c87f0a25b1a443f8512b8b9e20c2894c6730fc1449e211852ea24b023462f49538a2a17343d289528a671e5c299512385720fca890c1ed06893c862798f20916b253c45a511f90061edc88b4fd58bb23f5288ec7dd06c70d8c4b5511b876205441f68fd3200941e61d885d9057e033c83c83eea233401c46d511787963c3e2eb8f0ea20b15d488250fb8bae201487d5115a1da1f7280fc5d7203d444e4bc8977221d44463ff877b1fd9443e1e48840a21b158c2b08364a21711bc2da4927875e249c49488e12019442619b83490669441e3c786249fb315c477d877f1fb143162e985bd0ffe4312882c1691f721f721b1c96d12b10d861b0856506c5440e0a8890aa203200c3bd881a9e1f3c3c0c250ff8fa2433e2ef90cea1fb0db420050fb8f6e0ecc80f50f9a0c2061287bc4c301d143d67e883eea1e7249c49488e121e30ebc1f6503d8b42166481e50ef8ef2412a861c5db218543b679489589ff31edc7fc4fed8ba615c42de8feca1d70d04874c397118a439e4b688ce918725e446150e585ba39b27bfcf7f1185438e8178956922725e44898548a1c31f2c3e78624a1bf20d441b86a30c8a1be286ec2db0681436e2ca9024a1b31db43ee50d78bb614242be85f491c7239447150d592fe24064a78900a1a70b0472050d18dce141c25250cf90122142866c7a50b9a20d2865c3cd1ded43263dc8efea153175c85450c78ba61ee440283c5218b210481885e8a187143c2fd50c18782358a85fc3ad07d942f62eb83d3203142ee0708f22a17313ec26650b78ffe4092281c5c70a0617d285ac68521621892859c5d70f7e42a2858c6d5101a20c2857c64303c542b62f083d5215a01540d050ad8bc20f5481f8fc502f6008a299c5cd0a65416e46c88e112f224a4449892720b606127d0c5151f4142ae1d985d72155408e81181511256061444ec8e5113942ae48f892712f224a4466897711c20e64421828d07dd42a61e78840a14f16cc41a50a592ba231a851c1692143248c84fc95d111542763618ee8a1371f1c3e186249fab3f540c25099900a407284bc8d911c225e44948893124e06142c485e8a03b0ee480e90289fa33f444bb50958e32131a849c5df07b206742d98850a123054c1e1908ea083174c0ba85e7123e25e40a883c72081410e8218892a11f15cc2e9817520d20612846c4c30e45422e408880f0c49422601f8143210f006406450858a32203c3b548618a2a2182841c0e10991420628a85cb0a6541fe28a8532a0fb1074297507b89de11bc25045eb8b7a174c46c891f12d20fbc2f5873d103941e6470889b030d41de31e86f6a0eb0b041f950738a2a14ba838c929124d) (ReplayFast.packedGroup 6 0x1322954d0430bcd4a9e40492a58f8a213a951c5e10ac2155442b818f0b694a863df9214a53f1a34312529d8c9e3dca94dc90112494a661e1817523bd4a5e2c98182a52b10d428852938cda1a5c3a482d515014a4635186f8a15b15dc856528f8afa14242fe528d88261db4839525f8af2173437384ff1f86107492f528b87b60672944c6930fe5445688a8524a50f0f2c8c652858aca0672941c69306fa1fca444c8890a494a0609d888924ff170409d87850a4949f60af87d107b60d9293dc5af094d49e63e883db10ad49de0338460a1b3436483f521182ea484293ac7ff24c71edc93152738026050a938c79f06fa1fd2937c97d02a61522936c851109e0eac3808189096e49ae4808898a4d304ec4855267906e20d42da86450d4e1be290ec57302764872932c1690a8e1f728f2d1e508c1498e382883ea4c317242fa525f893e128c239925d807e030292dc4710c4949667838471093d495e3e682e70ed549562c8883ea1b716544204ef7a1b63bda929c77f02764412928c69d0c5219dc366891d1269493e48084b6a49b1ffc925c7b7107d492606783d303123c344205025a04a438c8ec4fb9a46a3ee48ae52478032050a922c0931e9d490e91a92419f72476291fc859113d48f6870884ea477201491cc7b7108148de3878844a3071db48c144c59e5a131423c512fa25e460441a523582a605aa48bc7b7218919d633a8917126948ce32286f6a463104c290522f80fa1a54092812308be010c916c08901913e5e0b08f96a45721144c0922991360622913c57f0be94896609891f0bd1488e41385b4a38701f48e15221a06217a28e1c5810d2e470a90fcf29124217a290ec5b90efe3caa90dc86512a148660ac8022a42f1edc90ac7ff10811ece36187448f5b1ecc30587aca42715fc2fe5211900a0f0c787520f8b2612d2795c5e71e561492099c1590265483633281fea4173cb439152099012214a002c0051231481e8c6889b130248163838844a4071f4442852018afa17d28ffc57920fd22264448166a3fb043c03c89669ecb07cc7b251fb811a03228fcc5c50aee17d28fbc76d23b147d63bc91d8a3e7012432781e8a3e3247c2f651ef8aea17b28f6c809109d47ae8d9884ea3d311a425951e7890e164440e51e58ac21fe28f1c46f099147863cb87f2a2c31c1c1e78844a0a70544829515f8d2e117a8a3c7ff2179447e0ec81d71ee5431e4528877016142e6799875a90b7009c09b807110b621aa85ac43508b542b62e285f8a12f00e401e8530a12b058402dc05b0acd416e2139072a0831c243a24fff8eda04d429a4fe78c8a191c3f8856108b53e9e3b686b7102d3e5e0ad80229ea319e485a4f4b8f163f9a211c51508453cce3518f4a9e2345648b04ef982be42b25fec5bd1ffd25e62e9909692db174c82d49678bc23cca4b2c5e11df125760ba911e92b705d48af49558f7e451a4a7c573208125062b890c6927b0f2c788493b89e64252498c5dd2171073631d81cc925f070c7a8492d83863e9a494c6331f2d23961048bfc830f17640c345ed8ba617b2171c1bd05c5105e20484168833102420c441b8812106a25ac5d50969149628985248a43144c29048418bae21020c5c5d90315060e2ec8182831317640c448438bae210a41fc5d7107d211e2eb88468977175425d44b98baa12e2259c5d5096512de2ea84b6839f06dc0e741cb836e072a458c8e51161235647288d4922b24a448a486d92aa21b248bc967122d216e4b3885a91d3259c47448a192ce228248ec967128121fe4a7887e8a9325742a448ad92ba22b248dc95d12b51a864b686a091e325b447848f592da23d245fc96d117d22be4b688ae919b25e446648b392f222ca46bc8d7127523be46b88ee886724742194907923a241a437c91d10dd18164b2860490b3259442c46a1927a1a82302c92d0c0924664988604922f24bc30245979236165a48ac9190b2d23c648b85968a9324542a4443391e210ca88bc7b703e320140ba9116837306e40f851df82aa06162ec8184a3bb15cc2f3c5d30bcd476e121861904820064179434b86161d94097834b05e141f62bc85cb20f921162eb8844a3b31ee477e51278b9a449a7f7c5df1fdd3f162f08fc4a3af06ac861506d838a41b27c1c1c11f053e660e18f98a3ab0ddc7cf4f6b83823daa7cdc1c31f353d260e18f48981719346054f53838a3d4a614c315185111960e08464a3a7199479b4f3583863cd2481c5dd12053c660e28f188e4f070c39341e9837e07a20f3c1bf03cd1dae28c876a9e17070c78541338a3604ca0f1c1bf03c507960df81e483c306fc0f041fd838207f20ffc1c103fd09060e182408bf7176c2fd45f98bb617e22fbc5db0bed17d62ed85f483f707040fd41f9838207e20fbc1c103ed14de28a85368a63145429845358a2a14d223cc41108f113262ee84c88bfb176c2fe424983860922121c1c3048509160e182448997177426544c78bba131a266c5dd0999133e2ee84ce90af177c42b484f8bbe213a429c5df10a50bce0e282f285eb071417a42f1838a0bc2176c1c505d90bbe0e282ee9ddf071477741a18bc206820cdc5e1033506762f0819c833f17840cf48518bbe214242ac5df10a93dde2be8f76a3a320247e751cf87ae43fa842c7cb21093eb60e18fac9eab070c7aa4f1d8afa3c72784c5e11e11))) (q (ReplayFast.packedGroup 6 0x1b0454e8aa715462a945559277140a2ab477d892312364c84554877925f14c865528efb12423ca493f8a9906da4c7e3e49032940b2aac55183d70fa221443fe8a0515524c363bc8feca4ef2aac5528aa316ae2a6c98b8aa9261a2a6c2dc87c5263e2d8453483d910aa1c6455084db24ee40ca98fc7c525322254794927f15320dec819531d8ef61f7298dc37307fd4c665b185e8a62f47d4979cfd71df541764958881020941461e9905c940b1f141eb8851101e0dd42c09033140a281c82852678b72179a65cc719098d22268218efa8d832a743608aa3111232e2915cc1323c9437e98488869113222455485c9035229a40d58a470bb615f478e85f509a213c455080d121be473c55687b71279437e0a88a9b0f72437c55683d10e0a48aa86fca9f08d216fc0a8872b101249b42ab87cb21be4bcc3b6890b02762a641ce926702de060c44c89010e1212da979ca9b106a0e741fb82ef15320f0c87250df90120fe41fd90df10a522262e481a914d205444ce899b0356291c2bf92f3155a484454d83750f9242cc3fa87f915321db409d856f1e3a1a5c54f8a810b7e2222908c1510f7e4842979c8090f8a474442783f907ee44cc3fc88370f2a1e2432c92f299732a7436081a9035632e298ac1510ffe1edc92453138ffe1efc9244cb9955629a4523872b1e3a1bec54f84e30d863b642788aa101a203a465c53078d1a1fca828c3750fa24c1c8289132a6231de4921530f8586033c082530d955a46ae3df91aaa6171e14825530998264a62983c7c922660f5c3fc885110aa1e74982c65921154c0e2b281a2a603214442a91330ff2204440786590c7e189297fc3cd20b94bf6845884ea4ef0dfc9748a80a3333bec5b1c3c302ea247c60991de8d832d5c54e86c10aa216048cc8aa3154a2aa42dc85e916c6247c81792fd24ee2ab297ec5e91246246c8e790cf15360f648ae8a691c821cfc4a742178ce60b54037821696c70fe48678b62a3332a94360858115462aac8cc8aa8a43b05d48dec3c7030d1b065528a9d0d8246f490e8b5715462ab42dc8efb123e24848178f2925fa4bfc292813b1532443c3db90b315514bfe3b6910f0f6a1edc3fa8aa8a5fb3bec48f902f155a3fd454d4ff382ea0f2c4028ff2a5f701040f452f98f6e1f7293bc7b7221d1a3e341868f0c493bde5518ef7204d46f690e8b57154a473c8de8aa3153616e477d892112463ca448d852523b204ec5548a990f3244ca8dec5d31012473c3b6913315462aa454d85131df61dfc0a987b9123e248c54c91bd1226246c84f839d00ce10b48ae8169106a19b433981350b9e1184540911f066d48765ab927716c62a928bec6450f5d2d8e5518efb1246246c5b1837306ea2a04556917d15512d8e77d891f0b723bdc27292e915020dfc1bc8a991df6248c84f813b243a05a40a98b629def40bc6098b6115363bdc556527796ae49dc55252f78c8a4bce3518624a4ef0fe486787cb0f9e1ed42b0880910a647448e783fb24ee1db45518efb1246246c3ee8aa8a4ef20cc351899b1546267454d862502a618f4323927723791b063608aa2a5df01bc54052e380de1792360caab0d822a92949d14716df3c348f24a5f9f6e05aa360cb6f25c603bc2e08a9d16ae297c3958efb09ca247c4908923125624948178f29200e246c440894d25e6148429280330d822aa49498aad0bbe0f5c3e8885510a216ac40881af02be0da48d686690e454a4e3ff87b7102e1f64396883e8d831f243fc869725262a0436186c125de4bd67ae8416a5e72d5c52f876d0ef23f8455452f18ce61f8a977c2d500de04140838083015d4a5e0689297096d2dbe5b78aa4a5db1a5c3fc4b6fa5c6170454e8b5714be3bec272891f1242248c8178f291236427c54d815323ea2aa4976852108262dba976c76d0fea1f147fa8aac96df05ac974806716de2a02975c3c303114ba603791bf15354b9e0688182a5cb248c84f891f1186054c0b4816b026a019c198823305b607ac1a152e3953a2d8455292e19df64b7e48f92879826414e0ba9052a4a70f5c8458850a3cb05d49434b6f8d2e47925b5c6c3153d2d961e68a9a96c3291c0d28a6896bb083c7204b578ade15cc5b54a5f95464b7c3eb872b16ae2a9452f8efb0df6248c48d8b650f5a2d747348ee90e761f8a5abc7d716de1eb45ae8e6905aa2a041b98b5716c22d643dc815324a52d5e77d84e51246246c3ee87b9243a2d5a5b7c36d06f22d94540896116de41c43bc8efb16c201bc9214a5f8fae2a9477d892312362d943d68a5f16bb1de43bf8b5c94bf1f8c3ee8e690ce61ee439f8a811dba0dcc2808a5e96cb0db41bc8a810ce61f8c8ae877916c94b7e5518aab154a2aa477d837b12422a64794927e911301bc4444b6f96ca2dbc0a9806f23794b7603791bea5b723bc45352d99ca6147c67252d795321e1455552d58e3a1c6c31252d38f721f7a966c84f10a21c041d592cd09714b464b48816a59f23e44c052cd920a22740c352cb819e061a964c6130f554b1e34a850908c523561cb88d512e94b1644e8962a5872584960d0710bd11d8e3b187aaa57f022406052bd8ffa20c295dc435098d4ae683891dca56f1c6442751af8dc246ba95ac6e70a0e1d72959c5b109494ac606f8022a43f487c29252af80be07fa78dc4ed1e354ab63e287f8a33f1f148cf52ab8216) (q (ReplayFast.packedGroup 6 0x4ec3d68cc707f633ea65fc13b219e2b2c3e5815305ba0bbc4858cbf0b6e0fec8be5241966a0dcc57f8acb027605443bf8575248205a2782c6a31e094fc62e786f3106d33ae1e08ceaa7df19dc038886f127148be286922ea7db05ec2da4511898614429f5c4d327d311a425b53e784fa4f9614293e3811a09229eec57524c944163b69104a78b1ba441b52eb879a41a259ad2eb06e60de41bf93bb278a0fec1fc8b3503524f7453a93db0efe04ec48585bf1e3a29c29eed3b515921dfc09d93db121616fc78e8ac4a76b4ee49de9298a6233c7457752ff82764ed2975c37306f20dfc9dd93c507f60fe459a81ab03522abc53593db14922adc2ba851325fe2aec9f18ac127ba1eb455f8779262239a48ec80f712ae304c97553e387a20b0c72852ff8aea1ee42ec92ff112e427c2a4816b085a019c963c57d258d4f7e3bc8ecaa7bb17248be4b35957a06a49ec8b350b9245f45678b1914f60f4467c517da19e20243e5883522fa20da59ad3d916062cd458b53d982762c0a90cc15d24314f161b9837906fe4f145818abd159e4f643c293cd162d4f660a98b03157a04ec9ec53c78b8e4f1a874c2dd078643a49dc53c5a78a4f749ef877b27c34f3458253c990124f229efc37906fe4d4c2e493b2a7bb4eec9e2813b19914f6e0a9815114d94f669a985b712154f5e3dc87b715a517e694285f927ab15442a99092a7a715f42858462a50b16842cf83d9250a4f3e1ec8850a78b4f141bf8379279a1eb49e753d18afa142c2fe53cf957e1de46b953cd8b924d4a9e5c4f90e4543b62b690ed0a494f2641a83f5219d4f1e28285faa78b0de455b53c38d86200c40e53b982aa4ee29b2c13b26c94f0630c86f8a77f11e42da53bd913623229ddc379028d46563bd9194a7730f0c86453b78b7a4d3248ac91512e54ed62e0890aa7671eb46b9506982aa41a48ef5003a00614929d8c3c10472386a9d7c8a310e924362b785c10f0a49fc486896f20954eb6364881ca75709ec7a48284a75323f425b53a78d2a143422f53a58aa617e29a6c77b26994e8e3748284a73b4e749d293a31be14e96126825918b14e8e1298c60a73b363c9ce8d84a743093412d8e10a73f0954724539d849e31329cdc12902c54e6602293978c9a07a29cac3c31a954e4e00480190291440e2dc9102a72316e44a0538f8dd209f29c6c15120d246329c5d0a5271325f47fa53878b0e17a2222c455088a159a9c2c65d0cb6159a9c1c5b90a492e362b785750ae62e329c0c8f509151f7e31f87dea6ff3af473e82fb1b654df637386e901894cf699e85e6a6f7192413b81e8a6f317842ef83e4a6ef054c86450a3a1463bca9bac15302d14dce0b490a1a14217a288ac77f0b7e44528d0d1a11f9940963ff877b20494dc63bd91b98ffe46e4420536fa0e2179a9b6c7dd26d73f5c2f353698aea246c84f87e10a8e05a29b3c00904894cb627d8124966b17043c2932d1216054459a53658b824cb29b1c4f70bf54d862c485871e1d232e4658982a6bf3fd44be935da13e05a29adc15322094d661e290c8a6af23249aacfb702d14d4e2be85f8a6a347649a7d0e31fe94d3688e9100986b1ee48dc8ff497d730d45f580fb19154d2e21a84f308c525e627291dc876f0edc0aa897907d94d26990845aa68f1e8c419534589a6253a78dc6e71e354d0e0aa92fea6831c043aa533f819e32d299ec977123d4cee33c87f2a673410c933533780de05920a6c5cf0dce127a0a3c14d0016051a99ad02f24754cce3bc87dca663247c817910ea65f1604348845aa65b054c3c2890aa3931f1442891c910a94c9e1bd87f2a63f197c0ff52078f6e0f4c90352efa00e2252974c3c71d6124f6067893ca5c70f2474752d78afe3f861ba8fe0a1230f047474ef7a2d23bea5b0c04101812d5e0498022940b1e643f947df8c7a20ca360c3d923a1119e54e86c108ce06ac0d48aa7154645dc5348a471556281455487df1536257455683d70fa221442cf90d68fbf1de42e0856f14d20544523890b02762a643dc815107864a6444b891b213e42943ef9235228a4bbc1a2866d00ce2a040f58232940b28142568a9a940b2aac2e0856f0a26054450292d724d22a62502c57f02a226744cd837b233e2ab43ff83d10f7e176497f8897113615244c0842d108e1c043878aa109ee131c2cbc59d0be9119e3608a9d140a2a9c5518aa508ce473c556859715521edc77d891f205e473c8878aac8b2f119c256c375263d119e5528aa30b7226744cd8b571536054c2338aa90f7212b45b08a6912822ab440483d9219e214c2a885610f96411438c83c11542136c93392e30bca247c4918a8100ce230c84f86892192118454c864b073a4bbc97244ad95362d5c5518aa5133a266c0c081af01de3bdc40492992122304c09d891f1532499c1ce84d120562a7c2698aa10e32213c8d7875888cf2a6c0a985b9133a266c9968aad0f7e119c5b083c5095a4c9c54c44ad873a1e641bd88330fe61b9c3498a9f1502138497444678f7e054c2e985b90a2605d41e19299112e304c44d889d123e260493384d1100a15242cb8847085a12b42338701098e2a82996c809208e1f148e8884f07f20fdc8a4532b827605a2977c37925de05aa994c76d12364762993c13b05ba05a41a093259186221a991c4ed09954c8601e8f72a4ef10442da4a0596ae) (ReplayFast.packedGroup 6 0x47441ce94451bfe2a6a716c5710ce645bc2f44dff85ba10146cdc13d070d34761e081ed1a39362e56782dd157936066c08d8b1c5e09346cd4d8b84a209546c54d819bfe37b412d8d809b9338b4144829b1b9138b671682871bb1267e2a893572832438400b899e9ce739cc67382ff1b2d511e2a890d920e6191ca0c5445a39e0e74a1a8d4ca833007c01090e0a75f038439153898c92078a9abc00d001e4382957c665255d3ffe9d78eec9347116c115845c933f050c011840d0a6124662b885e8912750ec2f448838472385a2c1c5cd0dc21e84418446b896e16142f34343826a507a09ecfff082610349ab8893283215cc48c858d0a3a0dfc1bc83730402160c53589a11346267c5248abd155e1ee40a99389123e248449185791f861094461891b213e460c55991d922ba48d40b485a10b6e1734270806d00d22afc3b7846b06860d1409383ab027a4dcc0cf819d1106017442c808100453ffe44994190ae616341bf837906e62af455781532712248c2bc891b213e47647ff8168a88716ec2f3544187b24672a1fc5bb09be179a9fdc04327930224061535786f20dcc9ab8aae92670234061446b91ea174c315865708d610cc33b848712661afc30253898ae617a42dd8fc315654d5e1fc83fb26ad2ca60e081bf0461160e48c837906e6160c1fd83f9034a2ca49abc3c11d614c6602285368b0724641bc858314d545b602280490a6142a630a861b0e451956307800d0c42050c3d5907e8b07160c9ab83d927f6100a2c7c1ff0f9e199442b458386f20dcc557837f06f22af444994190ae616341bc82012632163c2c1916d2469163e0a9916d2871160e3dc80ef0ae64e2448d87e10f7215cc32a85830bd2247c817858e8cab267c4d180270f72054c2b985d30a3a246c2a487dd0caa014431580710af23f0c43891831566235c2db85cd0cee17a455f891f12421dbc235458f8b1e42a298cc379158124664499419123216f498c491986f22afc9e483791126506448c9357158250f60aa87b90ae20f449b0d43b26c217a2a1dd16b123d4c669ab89190ae24c629e4d35702aa246444994190ae216349e48897124617a42c490caa793173448d918323b215443b693c8a3d720dc8f58834a86713fc373875ca6b7137c4a751839236427c8c14fc38af241f47e1876d026a4d6a9c0c94d0e894d2e9c08920a5d715e49a5491986f22462449c37f06f22af4a1981a906f229ac0ba858d0b8a15dc975813520fe0de41b98893155d4c26984895691271db444991d8a5d750cc1bc8373155e06a453581750aea4baaa1cc57502d150ce856858ca30715d48c191d88dff170c37f528d8b2212ca8c1d18302d11bfe3ff86c30aee171437f84d108d249d44bd88f5200e121c9468816a59f11a4382848b259e20fa777c5770b8a50c43b28eef28654d6e3dc935aa86f19143d550d9a0e6436483f543585de1da43b38850a8671eac3258530a86341fc839812d21b3011c0a150698f7215d494c8175112e41a448d813521b150be286869508c550b63ff90e38fba438c41f542ba3021d8aa14cf09284e068c4b385b1087a1322a13c56302ba1324a12c4770045508e26684cb0ac650862d881a2a83f15e47e1541d8af2118aa0dc3f91a8950661bc8ab8a82f0a2c14c8d32a82b0a4468f5413807e010c298519da6e64672a08d181106d503e90c819aa3d720248d791eaa81b0a7464f53f38c7a08c29bdc2451eaa3de28ced19d1e634dcc0d0819f02ba3cc2979d0e110a92cd603c807300452cce020937a8b1b2ccc59a83790b1a2ae2782c08901cd163659983790b1a24661bf8abc900313cc38c875a8b1b3c149f98b3306f20dcc3bc92f3155d11ae013900711ea16f42e986c309be10cc243841911ce1814400881c88671634234846b122624640288432a81716f4a04c5730bd14fce1bc93f29e0b3c145998379157d501e33b88d7114d501634a875aa807201499e4f0596662cd41bc8f05157150062d7849ea7ff024c3934f0596660dfc1bc8f051579222644491de9e0b0de478293f396662ada782cb3306f20dcc55793f30eda2ccc1bc8f0527214ff621e80df09914e469c88ac09e0b16e478283d9233229aa782c9a5134220242b990cf10a615442b087cf0f961c049fd88330d6e46bc3518f031e0a2aec8708a9915661f7c32384df0bce24944a68745059e116c2308403023629229fdc3fb21814fce9f992f3a5e647629f9cb3326af0de41b98aae96674d5c599857527e61dfc2dc813b0a4a3ca44ac891110ce49929fcc6190f5d4e9e03e93a6a7e74d5c1b993f31592054c1d593b5219229d485283d912fa3fd45834cc39a92330c17c8d10a7e70dcc9ab8ac902a64fcc58393f79fea232c9ac53f3a7e6433c3e5837306f22b2417782dd1a9a4fd61fd8e7ca7e74d5c2ba8b3306e62c143bd85bd0bd2248c48d87dd0f722b229ecc7b926994d5e1bf935716054eee3df90c4a773469c1cb535796660dfc9ec9356a6e705ec0ac819ca6af0dfc1b98acf0b7215ac9ab521f8b72487a9abc15326e52cce59a837f16662c2a920d2db082d04ce0bd8132a1d305d440190e8997f0f0c0aa93b902ea232444d818a96672cd49dd837f06f20dcc9208aff027615d45998cbf02d2221c4618acb26b22c3a65fc15315952cce3bf93f3027632fc1d583d91666054c9ab90c8a7e7)))) (q (q (ReplayFast.packedGroup 6 0x2ecaa49c00d0191267e020899ea92318240f2548f811a0902a46c64300820792a45c65f03f1522610882591501521e0ba918ca90b190c114803b03c92f261119484976b21bc4524b97864220d25c9cb93172e083c5da4b9384222e4a5d8cac9078a2c1a5cacbb1172a084c5e442e38ebe049c17154858cbe01640fe548387820f241d78b80972708545c94ba99752177c2f0946ea90319940fc547f80be07da5e0c2971781462634e86cc97c3197ca3b4bcb80b207ea5e3c05903ed2ef602c8bb98cbe07ea5d7cbb9178e2ebc1088bbc978f082c1018bb497732ec45e48207177116662d2859927892e7608d875a867f0dec8c442a5973a0cfc14b82a4867f0cfc5e34b9d973a2f8414a8bcaa8fb12cc421547b8b7a3fcaa3cc3af17c951de0fd80170c492eee43b80a69737035c0c3433f85320a4c5cd833f177551d63948754a8e70274a38c23704fd51be1d783c707922ce2a36c05928d719940fd4b998e6a0aa63298676854b0a945dc833f05522e6236fc6df0c49501e2ee85df0d5e501aa34c6590e51515e8ee85ed0b0a515aa2ec5bb1fe5515e29c84b4a4cf15ac93354198f7e15ac86254078cca1ca29f2c6651ed54f8e01681ca867f17742f0833e978317742f08289052a2f045ce833f8126017c076433d867e151c19e53c9805e105c7ae80a8a70300a47764f578c6a33e47ab86cca35f194c317940719f1423635186650e9a423267cc02d1dd9180e332840d03863d3c8c08009012e026467c85b48bff17fc30186cca2a31c3c42150e38e12136425b435d8aca213c428866506ba07fa757c76505e13aa601b810927913a5635186f49d2715ec2e6879720e5391e38b843b098d38de31e86450fe120ee314883a8b1f017c2c74e0f8a7215142f39043030937f60af83d5034a0682259c97f1302240483884b31bdb14e42f34dc9a06e17a26e0cc611b1e097c7244daba7ca090a64cce951c6e1cec7494c018d52192413586f89477131c076811e947309a402080c8944709ac9c449ff8f6e438a19aca391476288c4ff867303da376a071d0cf0f96326460080e300420cd48e782f51cf936062b885ed2702249267cc5cd0b9e3dca600c335038607040e28dc91bfa37041478dec97f7003400d80c097f3191c325883293ef27dc108820b042a2fe24fbcbfb0426081c60040e3901232646c08dab0c12474442990cf0f961f3c1ff91510b1a27dc20185610aca383c41a88330b3a16842e48f03235e1c8c67c80e31d523e6c6bace471c992fee6ba8bfa9c8f36cc12c8c7281c706bc75781a301c60912707cc9907fe16348e891cf0f460e1a6c0d1d1219e20244298c9907fe45442c689f7066a1f2c87086a30d5e20cc13e87af19f20c2c6c049f78f9e1f2c70788330d463c0c4fb4e0f8c9a0c843d74dad9c1e36b41268e46a2a3326440485cd219a45426d5c5cf0dda20da637cdab04a631ba9abc337025a0bd2955d2ab26ae316412a8c4ca6af095ca2e52ab98e236bc1298e109d5f031c9ce4ea988064e7408c92aa9c2b15c426f936c866b0cd4404885328d23264a2394669b23007400780c899f30f9c233840293ef19249ab81e493eb390c6d4825b1d59267e32481e4866b267c64c90cf0f9e1f2c40491d1239e0cd441b88350dd233e44fd8fb313ea070c78189f7135a0cec7558999040e082c6c849f79012326419a899f106e433c3e787cb239e27ec70a8de293eb473c86787cb0f9e32644048335106e267c4fd8e1523a21ba47d9883519f23aa46e2883728ae386c19d8d85040e27d44fb8f029d5332641c68eb09c2b07040fe80171e0527ee1bc83fe866b267c16d8c99219e1f3c3e5946b066a27ec7818cf9106527ee4cf8335193227ec67cc32107fd27ee4cf833503a2473c86787cf002e07f40ee85cf0b9a076c7b98c9923a220cc13586e91f660ffc18f94571c2a27ec1c68df11b8a0cec10589f693f737847218cf91d52082c28f89fa9c2b3abc1c68e14866b17344cf82db1932202442990cf27c61a8c41486ef26ae506419a53e399322024429827d050a1abc9f14f2b8ad63caaa35c5cd037e070ca35882904f951ae0df801f001a0cd60a28334a8d332647585467871a385aa2bceab071a383a99cc8811255267e64c899f0b9a47448e79456a2fb15ac99c499f9932433c4048853106e1a8c8e8917d133e26848e782dd1351519627585f4a8c719340f154618fbe1a62a2fc3c1155d517612f8d84a8b701040f0545787fe514e2c68386a2a3326486785511012214c8e8917d106e30348a84e198d5e091a6ffc2dd1ce9370e12e8e189933515ca298dff07f6473c1ce9435073e20244298e8f0512511c6fc833b1b864abc14a8c98a8b30e34704499f8aa220242e68c0d133d515e6ff83fb239e0e74a1a839f1012214ca238e2ea8ab3bc492e54539bfe0feca298e40981b17343d08c0d20e538be7148e35071a37ba4cfce2f003a267aa29c39f239e2a6ca2a94531bfe0fec1cf839d219e1f2c4048853239e26b456689a9208a511c2c1814704722b2409d8cd6a8ab0e7c8e782b71535514e8e7839d155d514617d8d08a89f3654628825d1b7151361c68d369bff37fc1cf880910a6511ca25c2391a6d51267aa86af1e173c2c2da536ba6d61f82a23c6af048551160f68dde9c5f173440490e10f42511c4184d75841a35d26ffc39f239e) (q (ReplayFast.packedGroup 6 0x184334557d8d8e318e16780a318c555ee7cb85668133026412453c18c164f02abcc07303e608b2abbc1bf038609ea984d30923b13b4e7698970aaeb07441424309825a0c2417855738c92079aab8c6110de955be2a8855306c955b630486190f5555ae06884b4aab35564a1b556980aa01faab3c3d724052d263dc87b71691559630486190f5150b6387942caac70d841b4815b05e55486117952104694b9e0a892e6aac31f4442a555f8a9a16d2aaec7652a45556e32286470a6d556630586190de9555e23484d30e1e12cc422555581a64fa29d4c46901a64ea2447c88f12c1554e2699442aaa319240f4554f811a0312958c0db256155361e99370aa9719340f353718f6e4dc2aa4c4fb0995551e3dc891b214a47641a0876d05b60cc2400c7191001551644b909f2991437e86f94c8aa870fe46af5541901220daa9fc27d101a36aaa9ec7b72a1554ee2ee8435098948f675383fb1ae520060e688010b5e11d4343923caa73093468b553787ae0ffaa9ac3c926794eb640193acaa67076c14255318db21892a97c3cb247554b61eb8400aa570de41fe55298d92028c24552658ae217a4491891b213e4992a93c0e1033d4a56230929508bd54963ff933c8a4310d4a51447da00e3ca42e1856d0ef2148423e94d6aa4719343d5447d88fa205aa90c05903fd547e2709442a7f318249fc551d837e0cb2a8dc77f0a493dfe7bf90c8aa3304f4119551784720e62211c579084554562dd9408aa27193441c55118b2a061aa87c3630fb554361f58747129a237aa85c15103e141e60ba9078aa130ef487a9216aa0f44542a39154a9330b043db8707077a526290dc4e30e12541490d87b2aa0b1c249f45503a2320fbaa80c00700120392a7fc57d09e2402aa7ec46901a2060ca7ad26b0969406e1df901b182640bca7a54fb82ea0ec487c54f985e60daa8aac5bf22a925de3db83bf07e243e446c859512ed53de3618818a9eb0efca79d2390b2a46327e0c3b31e2b43d488e4b8587620544a438f151f8125462ba87e091f323e44a84b778cfa1a248454b7396ee1dec3bc8b7296ef2ddc3bf8b84a9e3091430481e8a9df103c28b8566a9db1b1c3a254eb816602e4011511fa23e08d2a74cc8305f6319aa73cda71c823a74a448c6ca9cb3a44751848518d9538e9c481e30c9a20c2a70cc2b1d8a084c6da54df838a07041b354dd8aae146417983669b87093c6e1443988720192a6dc46308ba53663208f72a9af144c2df88f0a9ab26fc4e1802292bf26b44d480228fc71edc4af47db8fb614ec3f154d3a05e4472a68c705108a43549f454cf866e0cb43b282f4a74b067c0d085a12749533616683eaa22b15d409d9114a99713e42fb854f0aa61324a3bc5b103353d5e0e0947697c307045f04e9984be3d5a716c7b91c59326674c8c98a85b1edca1652ff8f0a4bfa9e1c5c327854a062b79280a99315d48a252438aea490a978c57525e13ee62ba8fb89fcf18f47f354c78aea4b4aa5bc37f296d529e1bc94a693f70e6c4fd51618f7e4582795c5b91e554e7e126939ea98b15d48ae54c38aea48d2938c57b24e153061ce8a08a97f1ffc81454658b8e51921aec06106b928e60468a38a84b024c120528b8afe44ca93fc15f251524ee2b7927e839b177c49d41b7836e0732494c02f12514e6609d85730b7214944848c1323190e562bb83948bf306a42fc536f86564e62946c5c9244d449e2bc9126a23b20141d9923889833cf48fc84c10cc614243914f878e0a4a344214841872e234c873889b12f62102266c4cd099610f4a124ed3929a1d2251ec7cf0f96422c8228852898b14547c340958b6a02542624a358f6e44747e64a2f9d0e31a42428e849437103420786150c1a15e47694a098f3220ca503ca07141228bc3638a3c942728d45098779143528d63bf877b1469400e3c29002945b4dbc4b94a07945a1b0c3648a06945b28b43628a02a59f135496754bd8aee17148394d7b8822186c207861509f235eaa5dc40d0822171c282849e9dab103420786150c1a15f42858ed388b6117403e86989c2b0e6c2034813902616d2706ced31caa1cc476a4d7b8e42131a60ac721099d30162d9883693ef16ec70a48e593ee30544728d7b041e3012637cc6f1c1921060ba83cb108252e62a38184a96f1a4c11954b5873e101aa59c00f003a0304064814d8a0e0532a58d4af1c0a096c6f754af849a095471d534b89da05362068411029931ae2dd84d308d24d2c9334c5f89f6374262bcc5f18d6094462b4dd18822103c65c4d938dd20e844194c1593ee30546c982051ba14cbe206840f265d52b62bd8530a95704ec4e1517da2fa0612673c13b19cd52a60af8368a94f074411a54a583a20cba7ecc7b71fb1528e06d847709911a9674a86f50d4a213a3d9c4e30f65528627990b4872b17142984393872a16541c9539ba73604a40038142a53f1a0494f549f8cb21aac31253018afe1f149804821859e527a40cc8190b0e2082a4fc6c50e8941a61e19068a93b05540c1534f8b0e16548114bc3923e40bc8a84bbf8aea4d3c8ae4bb397862ecc5df4b93a9162e4a215c0430c8e10aaa4dc067020d5246003800901d92c9e1e383c9164d2e561208243001252425c9cb93172952661f88fd11089525e1598a80a8f30f9c2ef85e107c651e2a4ac1c3048a186c0114bb3849a) (ReplayFast.packedGroup 6 0x582cb6bcf2510395b5640186c510395b4e34a845aa64711bc991510b8bba442ab68c13d07fd5b3ea0f831720f94416a0f907d026a4412b63c4990926131a94bd6c7252d5b364748934a52f136c94b56c981a25b22a76c2cf29d95b2e0fa9562ad934a5cb63c54509711d261678748ad8b0f1c81151bd82ea46f2b61c46f09d24aeab60c5bb129d5afe0c382af116a2262b5ec84f10a21c041d596b9030e16242c985e7253612dab5dc7d107ae2152b5cc8991826240448f846a997311bc2768cb8ad6f1a547ac51bd819e46f2b5ac46f03995ace27d8cb8ad6304643ae56af887624c2881c13b220545560a89154a1a3173c86856adad3a25ea442c2bd11095aae21d8566ad534e1434c55578b76555a8d9c8090b0646ccb53d08520895a96339915ca2431ee489056a38e0a2b5ab4fc809205545ce404966b22e6213ab4ac6f3017a0e84aba5655801a007c0a152e1a55e08ca788c8091e214966b4f93c722362b6cb4f969524b24b8456c561980fa586292cd655223626d44d8868f8b9e140403e907d083a1e3c22f868324b21a3ab37c76d2cdd5a7eb2a969f2d43172479f569fa2362b5456d92df2a2928f651e8850a6d34da44914429885214da932c5b902761dfc932569da1ce0e62b4dc6471ee55a662dd935aad2b5a5488d953d15c55a5e12a8d28ad2b5a543eb83891ab15a56b4a87d707163562b4ad65522361f444048d5f1ab221446a28319069e2a1cb49cd1704063482b48c25f1a7d25b64b683eeac87255cb218960a9a7534c48f568f85662ab2b46d68107d95a2e96088e0a5871edc8b887e10b0e4b0a8b8c7b722e15a262e780bd0de658c2b43c29d1a6d5a163328f56ad0315c4b405683a06a3beab40c8d911c2590e81790712c8559fe0e281c106d5430e2e490c2acfb04d49c6567b86de4abab3cc2911a4159de0f98438aceb2b0409d8b06ace7248ca8a5671869e2142b0cc5012c3159be2e691feacdb0eec806566b901244c2b34c59f10a125ae40185c112d5599e3758284accb0f4c0c3512182aa0f3489056638c8e191483950cb8ef6465a463c155079a231c8655661878e4e32482c905113a060ab2fd11b15c1597618d831d20fd59569e896552cad596ea0f832320f9596644a9052acaf446c56d51e389de478aa26d44d1a99595688d8ae10aea4b7cb0556538786408ab28c6b718ae095c12e8deeac9f054478b8182a0071704801511f80fa1a5488f93a6a04716f4811564d86da101ab25c5bd2c934b7ca0453338ada4ccab23c56d0b821de48cb8363209559162838124ac874e1c91c5641851a0e62a7dc15129f558fe6908291191d58f615c8a94ac77141c251563983da3482b1bc60d004558d62138536ac67141c09056178762585ab18c46f09de1292b17c2d707dd58b62e090eeac570b2c1f7562981d2323ab13cef108f1589603e8124ac47121cae188168097109484b941322da012ab10c2b915213d067a0871909ee16742cf84c70ac2213ab0fc91f2c1a3c3ab0ec5712c15586e2e0904aac3302f4092561792da4032b0ac8032a06206ab09d0352c15584627585f6ac1f08947b6560d8b1217a23b1c7ad0b5e167c3b184270c8a127ab05c5bd0bd158262de936d8ae24db23edc91b0fb5581e89c89629f4b14c47d2907eac0b0eec0c351e78b86479a4b8c94d12e1580e286875cac0335145fb820f1a2d57fe1f395fd874a357aafdc2d307e557e628785fcabef1b0c58443b78ae20edaaecc4692bb157d66328c1b01e2328aaf9c7d3238d57c63a58830abdf0f744284fd1a23a3f44a6643e187c2358aaf6c5c3209557ae7f78624abd31e8c3c88624abcf13dc8fc485d90ba21d2ae7c4e30146573cae355e5a0c2061aaf1c57d2bc313c42fa4f459e8a1f72aefc2d707e5122626b8488abbb0efc90b5509857e5422aedd2ef2531576626b84b4abaf181c3914fa18aee3e82aeac54323d1574e2be843509e211727c7c40f1f1d574615983f0ab9f040c44088faab9b21ec082534989e210d42be934929fd572e323863d08b521ce439886aab9323741f850db8aea1edc1df90daab8f138c05186c709153d0638c84f726c63d042fa453f8bb214faae2d045109d53f63e8884e8a7f11a406884d729fa060c29f88f191e22252ae1c4130eda52f2ae0c6950ead400e09d9002aaf30dbc0e89578ab7f11a4a6b53ad8b864eb2adec2c507e556ee3bc881a81bf037c01155b98f9e215aadbc3d3242d53ce609902f29e556d647e84baab671ee42ba88d911ba230c48d909f0682476417e8168ab6320249e255af89aa035ca8240df9f2e07cc03980df2b5b10f4032535589aa035c0c5926b2a0923069aa88c0970f0ec41e58b86ab57183c31087aaab531b94326827eab4f0104aa552c98c0e4b22ad2cd9f1cd60be467748d591aa412aad1c60d0c3e1eaaad0c6650465567e30686150d3155c630395709027187c30d8411102556761168f830469305630a840f0c36104460a559b819e32faaccc60f0c2e1a62acbc0892b2911f62ec8175100611f2acac05501c9564e1b483610f9a0bcaac8c58d080d563e0378bf2a53b012494e558d8e9a213aac5c7b7100a0f2c8b855899fde5182ac3c2490c12184434c50db8fba255c609902f21b64632ac2c07d04654d5e9ab832eab0704b417955818fa61f34781524982a24922abfc1f703f2))) (q (ReplayFast.packedGroup 6 0x5f6e83a88e120e2502a25dc54309755f660d68ff0afa35f4494657d7a032260cbeac8e320e95f4e03181faafa320243e2958d208e20c2be7cfeb101e4a92be6c5bd0ae65a2c85f52218f724eda46ac80305ba235288ec57124424472be5c8350fe61fd432d9180af931edc80f5163a2c648ac48f56f98ae65be41f657c7a1c247b2be2c3bf2972417abe1c6e30c495f063ce97bf8c7a1fca05bc1dd0de209fc05b80bf00455ef63e28854af77197c7b5541588fe105a185c63f06960c2c3b28699270a15e43d744e78e5e12bc2734e7b849609021aac35306a936c637584a29b3336646a09415191936666cc8299054e346a6cccc8b0526321a674c26b2909333e6748ccf1b620bf46cc4ce99cf633a417d8cfa9cf70bfc17c8e7aaf73351464780f3188d5ede008800900fd5ed63989188af67334c1018ce4af631cbc8c44bb580562ed403841cf8c5e073a9fdd3fb1d521172bd7c15f24aa5eb62d981a2af57069c9e852018a16480286ac4bb21aa4542bd4c3d901c55e9e149833caf4b1efc0aa8175100a0b7487557a380aa3c12a7ac17b03353f9e27c8fe69c1f035c1dd81871c1e53d287cc17521f1534626a94d0a89b51346b157a187ea0e12bcfccf705f239d2102c205041e374abceccc905f23532bcdcdb319fa0be473e47e58c7e1f943d55799802600640735797a55e199407490a90e4a1c8c1c1860921155e5639a873b1dcd5e36004978caf2704ac0bf5791aae23ecabc7c5b90b762b9a478c46911e15e36049971aaf170e7c41957898e4e1d62bc3c7af10655e163dc88c69baf0fd46eb5783935a0f0c4c94bb5976a06da9b5c57126d558263bd87b92c112e4e5c9957eaf031decb04577f997e2ae2bbec1a71e7d5dee27080a31de64ce699c81029aa3354468754978572525abbcd57305020782bbbc97320e2499ab1bc1bf2c6e079abbace511bca082c10482031d8a30ac6da977380765dc632181e6aedf07b41e08de4aedb146c28a814aa44720bc911576b900a137ca9a57698eca0bbaa4ec17529395d9e15f9134a20f17342c1910710615d96026802501e201c26e0c093049131366e08c4ca60702549815763873a4592025c579009537560f682dd1ba9534ea6991eeaec323f481784b6aebf0efc3ff88431e1a4632baec77921b543f61ea90fcaeb71c6495355d5a05e23f438795d5107d5d6600881faaeaf1ec4a5687aaa9e30c34133974905e60064a7857558642552aba9c21119f136866c68da1041635da666cccd05fa36926e0d7531b820964638575384be096c6304c4d9b5e31346e04d519a7208446a8575190124192ba7c6b1048528261d08a08a16b13a485a574d8b9a2024418574b8256050ab92c5150a321ec2806c3b520194aa627092a92685366e6cd8384a4ab1f4442b44b7897212dc2a192549fcf03847f381a70b3a168426497238ac6066a2cac4db2d72247cb9197248b2706240c385450a8e164c2ca84bb21aa211aba3c34f2e8d5d26005800904ce091430c82f2ae8f08640fb574585da0bbc009861303fd5d0e95c9160ae830dfc203573f877243d4a5f573d8a1e484ab9dc3bf07d95ce63548f98ae6f054cad983eca76f15c49db4b85876205d42b88b85231a53ec609810123e15cd60b08364ac0b05d4b025733a08e59aab64c68b0cfe422a8b1c175100a458c2f656b991fa304cb64453991325ae4480853909715c968ee85ed0b0a5c92a82c5bd23b949ae26d920f123e49aaa65c01500360392a29c5bd2da9416e3cd857b20b5501ea298384a7071354a824fe7834e532a359c5811fcd162e2b5938281331acc04c44338b1610ca19ad59f0669195600f86548c07501c301542782b2509a929c7d124a55cc633f87f0ae5f1c04423572d8a86211ab95c4710d69413e2de904f2c155ca63cb907cae3315ecb8c57278d2e1182b8fc91f2a230f4ca8857198f2e3f82ab5c7971065544660995112e3149ae06884db2e3e17b42c485850a72061c935956aae4b14f44825511819e5442b91c58923b924160688905096d4a5e06884db2e3e47741d5891f10ae304c47e8701252d5c8621684baae3f136c8ee920f123d5c7633f843708b55af606b96bca973304c8178843108a1654a5c5387a70e1502b8dc2812ae609eab8cd02f18260f4c2a09050989b09746265717923e4772b1ad3972c6a07a2b8ac411081a129ab89c7ff10395c361e9970cae231db47e6570f8a3614641784f87908a150c7c3570d8ffe454491489810a7a41c4b055229a2a2260406b9228ae03221c84f8c1312465c02b85cf2d0e415c2627292dcae0f0f4c383934f10865c164c09703a0e2226cb80d4090b1246329b0c57302a20f443df9360a10315ec84052b9a5722602b7fc017003a103c07284c8a41f23f460980d10312061c2a2920eadfb05440c456fb86f60ffaa8dc5712a35575626995d4adf340d42f65643982646f2b0fc5712c8553ce9a781510ae21edca79961eadef0dbc88f452189ea1482b75c6872dd55bd627a811eade715c48a556f186de08d2912c5bb244a46f2b77c2bb02095bb62de9100add719ec312409b88e6026ab74c6eb094a11c404c8280a4ef145c93b56e789ca17b2a4dc09d29355b96306861f0f5d5b8e37384ff093d54760e2951cadc313bcb6fc46f09955b763798838aa3716e4a8d56db82a250e2b6cc8030b7a) (q (ReplayFast.packedGroup 6 0x25522aec8c31e010b8e2e685151d261e5c29987f31f8e103432080472caa15743e387c32e9618948c082e29f03202c7c093c0b13f184c3e9989d85e60d92c4dc1a5080962660448eeaa39717342bd879723954aa62dd92a8b02f00acc0b46b58e221ad2c4bc7a52e9962562338124b127005c010816329dd62461eb8368b11f15ec3fc588d8f8a1604b6487f8b117376c1088dcab113140425253058f8a5ef49828850b10f373464f829d1be162162ef94812afe16ac95255cb83da572aae6c1ed2b995e961a79480829300e40a444258a2a3a4c3cb8533084a20ccba58f6708450f461e897a490b3216454c58838ae662060a99144a25f3a4c3cb85cd17f244ba6ecd37305da37629dec15312aa4ef4828587f82ea231ac3cc1f92902199c42a578582ea5e12c3bc6fd0ea95ae60fc94810f9e47b2b36c89b2531593e0d0819f0aca16cc9e74f3183f251fc0fb8615000e3cc2ae6c2dd2b970f046ec551b803a00840bf9276a3d70fe4071515389c24b727e9c13b2a353e369c49463106534beaa290509a5b06a45344d2981a25ae4ae64d2580de05d4b274cbba8c64c640f04bf1834a49fa235c57300de0aec26d80d3020a21ec43f88fd124a11aa5a0d5cb0eb92cfe856915323f123a62e6880923d522f628491f89153167c952485982762a8a171cf67106107f62c683f9215906ee31e874b0ded052e18282ee810f06ec043804d10b100ce11c8d291a4e23a4696863330f2342c35b824b063261dc0198225044e2fc4b368d231a5e61fc7e9814b310100ce69a83190c6607847b681e3000e002c022803b1882181c305864319762fc42428d2f0a3e00cc47388a9117a620c69a8b3f041a34640fe833906920b8c6924b3f967e41f45a0414b926a32ec020814a806700cc7c648e99a4e61e468580490496193c0f483191a51052e474814ab1070bf469282f106720d2468c81b9809e195c10681b8829700ac20c98170a3a11ec0a580191f7561fe12598791a161adcb368fd30082348c69498671a6a18c4c3f88ed1272349cc40c2010432089c68c8d2f0cae1cec33b587f804e092cc3c8d0b0d6e59b47e980411a52619c69a86311f1961f602b807eb0f70044060587984aa34dac3bc24b0c9a4becc3ad66d1fa561ce28f8d669acb147c6b25697ad2e3572c38ca5901462bb2c37ca490ef6296ac36d86d1882093461f586d84b2093c685586bb0d2311c6a2824f1a6d61a612580c6b0cf0c9c9cb44a98a3e00cc093c1270ebe0bf4254566dacda097412b8d22acdb34c41278d3e9fa7310c622825118810eee1dd8fd32cd956ce0a995b2b0cb3d6429a586392ea238c878518382a6460aa5cc3bf297112de44e8983113224040688705096d4b2e96590bd9e1a42f22cbc57d09e2165c95d454192f622544028541200961862c087c906ee4bb2c2fc63b08324b6e96d81b6b0bb017c07354718d6e51c298cc0492631616e1cf93c4b0b349fc2d99278b0af0efc915905ea0c30ec48309298b0ab1c3cc29c805108554a623495288977164425d51438f8a450ac28c4db29a5613e15f968107e1584eb0983eea3731de43db91b8b09b202c92b584b83624962998d3311231487e3bc921eb09306ac79d5847835642b2c22c1a507f9610e2bd879f30830dec899583f8fe21fd494f8380b07b44f40b255e18b8a15dcaf050818f3e4202c1dc5c709d61282c1cc57f035217f2beec1a91fbd59962e685b4a597033cb3243bb87764b2ab41d6832fb960de09d938c92ef05444bb55c9a13e5722c1ac1511e2d60ce0ba83b1204560c681b961cb05f1eb4753582da34e5f9ac15c175204560a62c087f8b04f2484794893ab04b16048d6547d8b76134ca3e582387924dc2c10c0a3188910862d885a10a02108405d84a0a46f0f2491b581f8b02118ac0ec4c30e495aa632196a8acd31f14b348f3ab03707140e08360b0332a541e480e3152d605e3168416b02b1b0c3a155b983f25204adc58138c7a1bd2c08c5cb083a127ac07cebb1c2e0a7c6f14ff98b821de47fc580da73a09ec54e55d1875e57428bdd17b0bd13c2e7aa86a91e15602e1ce87a50b9a47e4a5e8833106a191c24a880d21ae1be2c04c79925051f8e26e87e2b00f022c0615805802a006c07358038a320bcac00c3c3293a05d49dc48d582ea235250cc2cb1319284e5098a18ac4f310c0788bf2a7433d740574b89ac4e16d25c1c48527912dce5b98d0c96eb095c6bf4b739a46094c6214a3faaca48ca519cb7317122e0c3c28b74943328cc50c8785147d12f679684bd08f14e7e383870f16d13ea6ba79447109d36be32d8f389b1f1a643e48fa89b0b36149d0939f1be136166c78daf04a23612bffc57b0b9a5f2abfec0e11bf93c5e037856f1e2e521aac4c00b05e946a640495889d1333bc8d48e88a68f1b849a357fb8e264aea1aac3552afd5f462e497d0aff31c1426e87ff0f662524bfbc8fd205e47a42a1883eafeb0dd43e48364afe715cc86256118b8e5842bf8c3d329e55fbe0a38cfcae235c4496b57eda0325fae7fb93c2af8315fc1bd85c9073a53043cc97c12f953c967929442a32715c43db9192908320140ba83cb10815fa61cf83feafcf200ca8b57e59ca20fd4720547d8e1e11a4a3e4a098dd2282248bc571122d5f8eb4583eea58314ec96057e1877a5f7e2de8dc98ae63722beec3b307d9) (ReplayFast.packedGroup 6 0x5ca6a8e9313c564668338c13123e646a430c76d10c1463e0ba88889d7f646475f800f0042007400b895f13c63d5e1ed91d09d7f646475f918f323a25ccb0d876d11c2200cc8587c5001e186c30f8021003a1854306801712be26940af83db06e20da47ab90752512274ac8ed07132373bec4e55919a31e0eb475f90391395645e504899c9d7f1f14c7e991513c61f142bf98ed001e008400e801712be1f14c7e918f081a0eb42b790bf11b62374803909f2c364dd428f8d6703223afac8ad1d103223fc28c7d18f1385644e493960ab2230b741d68e6ca4e3272cbe6895ea31f1f142bd98ed0bbe53bc2068e9307ce003c010918f02860e94c888530a31f15ec3e2879f1f9649c48398535231e64462cf8d5f03222142c87c40d001e00841ca94bd321b1e7c0a1590b8ade400ac84c7312e25641e2bd87c929dd33be09d8ceeb20b4ccc3bc896b12b1487e2b8921eb20717e4c80c8092a354cc63db9330aaeb0e6caba58ff9ce633d417c8da4b1fb176c2bf94eeb1f70f540af97f4aee708a4bb958f98f623f72b4bd6971a2163de1ec8400b1eb008430f82f506f6003c1ce8799028a0cc2c79c1a531e30f5420258d3834a634ac77c7c931db17840af94eeb1d716ac2d28566b1d302ecc73c07b024963966a2820b1a414ce699c85e6980b168460258e38b9a42c4839840d0c4963862e69072aa631b94a9858df808a0c940f058dd8afe1fc2c6dc1932b295dde1129754a61716f4bbb930ab1b317142be9182a4730c7c775827a97cf03cc5f35031aeaa1fc248cc805247240c448c58d78756245a897d12f081a3a4ac6ac2dd1a994856b05853b2429634e1ce931ea25f15ec89758d187564eeab1cc5732775453603d81e490bf453442f54998eda4db298fc37b080d438e540931f0672438c0d28f312c714c7e1ec8aad07562a040f687bf1fea25f485291b4a1c72a040e081ed0782377c6f283f51bc537b6116931f046916160708724884b2ab4212818d1556526454e8aa507921c1c80c897f1302240483898d1153637f4bfe80cd1542136487184b90b0a37b2c68d01912fa4294c5c815312aa2a64540839d027a101aa4cc425031a2aac5529019130241c42b9943f1df6526454f8aa32e522aa2c67c7052fed4e1e16091c090b315cc1f688d911ba2384817909f20e24e1c0b44425884a06345558aa5154e2ab4373850710b22aa42b8875d0cda444a42cc99b133a173c42c879920d744c44058f5125692166c67885906ea41aa42cc2e310b26132c67caad15322a6caf8c3c5317142ae349875c884b06345558425154a26744cd8aa9154e2ab454f90ab15321e642b998cf1542038427d98d131a6154c2b18565126213243f8859d0b5e57c2c69c19b034216842d98835073a0f7ac68c79902be0dc49cf819b0fe616847a850ab955a16ec2b998cf154242ac54d83c521562a6cc5cc7bf31723fd2855c0e10ae6057cbfe819b153a05bc85558cfaaa6247caeac8052ba910960c68425154a2a6c5568a9f02be20141e4947d154248be070819b0b62420a212c18d154a2a9c5568a9f0b7615c43dc8ff5100a0f144be933d214a134c55080e1210648bc2d88a81033607b40a78344831b10940c698cd834e3ddac05c39d080d06365558425031a0604c058a9d1a5a3ddac05ca471eee602c2e482d70afa17d42788aa1076a034c7288193194506360c68a9a884b06345558f7714d2417c54d8425301745dc55344258356602c395842515324ed455444258356602c2e483e708ce176c17183fb0849632e07781aca0bf63245344f8785ae0ee47c3905eb18f4844534418d9556063455691cf10120e0cc6358c9a2362a72c63c5c91eee631690081acb16b46c455658ad8afe42ca84ad095212e01fac26c14719ed602e0d6980b31594e7e3c8984ca0df46f45344a638e0e2f120c6ca6321f62aac531883d031a41bc554928d09f2143c9cf92cf8e4a399a837c2b905822a0455498c3154d06360c692cf1eed298e555818d153a298cc0584671fe241bc5344a6395562a7453184671a5a5c2eb8c906f82a2445c5544a63a15a2164c5a418d831a2a740d483d5215a298c42c8147079233fa531c39d21f906360c683e71eee069c8bb8a63057e5c2c2bf90b320dd630e2bf981d8f921a4c1bb87f8ae1743ec5b853a5991e0a2c6a2418d831a4e94beb8a9ca74b06a41ea93a4978b0ef440291c0831b1c1c395815f107a17242ed981d153a0ef41608f77032606342be8bc51c9e57ccb85581d8b9206a42fd981d1ae15b6e09a96dab1830ebc75858bf8b62127ac5ec00903d162ee1eb87d106ea623442858b991963bfac5bc20d29853bfe0a98efeaff3590c48f5027a972409a7c3d02f11fa1c1426e8f86a59f0f9c0d65275afee25a248ac915278512de38284b701a2164a8e0d0f510853dde9a98f7724e9421e01f908702893dde3958f770b921bec55591c1153d49d69478aa6a49f49d42348705259e5fe44bf80f3249d62d60a38cc8b16713dc2fe58b18e0a1b0c77358af834e5cf2c56c1ad31570f9c23353218afe435c2848691206617143f98561264162a61ed9560abaf1a8caeb9290a2db45b49cb58a7838206fc117532188b6607c3259320a7db146c9f6422384462ef278dc5cf1e3562963e386790ff1628e1939462b1431f1c3e192f78eba4bdc3ad53c182a6))))) (q (q (q (ReplayFast.packedGroup 6 0x53542dc90ef13c620248544f45875a5be2191c1d1046109e63a482791daa272a13cd2b9136a1d244dd929704f20c8a722c7b9075a3d1213cc9cb1312274c26e82d70c36183413c89b91c8a4bb44f186f50ef24272976c5bf08d20b5c1f98fc12a0e236c4f389a511ea5d44ae383a11339391616b856d0a3a187c306876d0f52003c010801d002e446c1f989931f8223744f3891b1012465c1c1895e86474a5c4da87491376270c4e589d313120b5c26e8279137211ec20694bd072a274c30d861f0c1a392c4f186f50f561b0c19183291d0d09e6206800f082200742e384fd0942127c06082791c8936c60078579081a36c294bd2b9252e15c44e189d3131215e4b738921200e4b9c4f193c30b7a412c3b6907d13714b9e206800f1b6300842e68db10a614a5e95c89b51376003c010801d002e16e44e9898909b20b5c88e91dd13ce2484495900711c643bc4f18809252e44d44af52978fa226ec2dc9297132642a68549278a5731d244ed523785ae20141d98705238136c66d8907292d725ac4904e4b881a003c0108395297a36c63d28142922b200c2ea8469122934966dc8c7f04a6388a657c3b31ff12e6e0d393c694570ec45cd4a279c2e39341288eb89443233450fc3af2a2d284628380bd1b61283603f845c941313fc375981093f315d469249f38f6e27c640285712a6927be1ca936f297927b62f181b093d70f6cbd7498f881a103c2be85092da521861ed838302be5eb23a4c9bb144227cc43089eb09b61d2451585bd131e61844f691bf143d27b62c0840d081e019cb93498f9376136c8ee892b110227e403780d32ddd1d263a487c50bbe1604a77898f0042005cb5d885507b2058a4c7c7490f8a177c2c094ef13e603bc4c790a893d316041bf92ec931f1604206800f081e40cc348837f30fa1182430c7490f8a177c4c78a2110c2289c360d1cf0d821604c4948618e9227cc51089bb10c2136c95387011de64ea448f4861936a26ec26d88090f8a177c8e786c1312615a443096bd13d9218640485df0b9e546a3a4ca1110c232bc1bd8a0d137627cc4f584db1442279c07785730bda247c492922b129a392c4f889e929821e6450486b70fe627bc33687489c97278c1bd840d1d260e74c7a8d5587aa0ffa4f4c9f113da27a4637c6f3298128464f589e70b7a3fcc4c989eb0b7a26ec4f989e709b6003c010801d002e4ae44af858131dd28364f589bb13e6136c2dd91dd123e57544f34a0986f61034007861b003a183474994c10f320e74504937d25121fcc98f824503ca1d44637846693d7263c4e544b981a2201425c4861937628844c789f313ce218472544b989ba12e2430c00f00423afc0a189cb09b6008430f82f323ba3fcc95c8921200e218450889eb31f62832430c40d2616412c4308d549c97263c4e589e71c96278a739c7bf078a3bfa725c9bb13e6263c75f840d1d26269426d91dd123e40bca558e4b0a8e48da725d1dd1246427c2b981689aab003c010801d002e535251bc17525cd27ce4f989e7195e263c4dd800f0042007400b89891aaa35044e58a37138626941bd8e4b12be054c6b08a4113265e0c8be4e4b995e35544d2837b131e26ec4c489cb146e3afcc798e25929e264a6a0c00f00423504c2181429ac30f64c4d4d55995e0bdc010861f05e6003c0a18d411ac252ac6aa4d618f8a187c306837507ae473cc7c83649aab008430f82f705e6003c00e801712be0b746764d418f8a177c206857b0a62167c42893cf07ae624a51bc4d9146e274a666c2dd1cdd32cec7f8e7305f63332657ca21136927ce51089f3136932362a3884693e7262441e86150c361ca400e89bb0e1e0f2400b89f301da32346a08cb307ee32ba6a0c61b003a0924712828b1c9e0fdc7254c8d8e1e186c00e8249191a505c6a049f38e1e0f240d28d5513e6054cb154d5587aa35824f9c1a50e1e27cc6aa562b801e008400e801712bd27ce0078021003a005c1bf837b12be0f243df923712fa429477f895513e54ae695c8ff49d7f272c2de962a840b08146d34a4182ea264a512c5b31061263e4c78a21136a28944c78993144226d42bf8fdf148217e475f89e713c611ec4dd861b0c2a183438f86f53162274a520c98f144226d44dc85c71e7628960d48992931f28844dd972d144a26d47f885c9102a06042ed81ab2a361ff4404991b08d205d42ea85bf29ae14fc44a91e5131d2896512985508d2176c520815102ea06042bf85db0f8a5964c49859f2d7617d438084d1120a2622520c01d004206040bf81750a2e290440985b70a7e2622c2ac1ab27a159662bf85db0f8a559cc494a25945617540ba84692cb2200ca6b990f144914fe0a8853eae5b3c744dc44b9913a260c44c89010e0a0f2cb9684b8948320144018a40ac5716e4c8d52718f8a6454c7e4ebf8a124cba510cebf144226ea7c3c06f184d140e2bf8502946f14349974a31900a1c144214a21a236003c010801d002e28844c989e33236279c1d998551302260cc8e88e30afe3fc4c7781a712be2624c5c8f872c562694c8b89d29443647c4c988030bc22884938815f320e28c4bf08a36a4e3003c010801d002e49c2510c57f321e63bc51b901d1441647e401800f0042007400b899313ce647c2bf98ef203a257ac8fc3b3100664744c091509d7f3afc88d8992b23710340078021003a) (q (ReplayFast.packedGroup 6 0x37c262bd65118ae093c7024c5baca238ea627cc4f04b209741278d86989f3124627824d18b53126128825b18915c9e4438164ae3f181c304872081cb005c00e80e49d9b5c7c77d484d8ac221342634c7b98f631e476684831da131ee63d8ed9090231fa63dc47f090a31eab8bc01300320392b7fd0f70be93c4e78983dc8b8f171c2e48e94addf009407e80709f231f347c856e386ae5d12b69c5ed0b7a5b5a5b9d86d16e542d60a6840d0b021a5c85a498d931a28a4161898a931b0b0415f898cad7b022408684c330b951060d29440acef0224bc652c383825e5a8b1c3b122c5486e2b892c2a2e74d2c8b94ddb8586486a01ac0351bb5599e2ba9374a78f170c9e356598126636a4f6c18113d9593e28098e8895318dc25446b590221ad28a9c5bb22a558d61ec964eac5700d4c2f4fa98fa23ea2afcd34b2e6550563199414abab0964ba954dd8a36537220dc63b0835573e3e298dc83771a8c0dd414b868e052aacbc1092b2d572e23a97fa8fcb0c34ba447618ec21f92ad1c5c926c553be20894ee80ef058403b4c15982a05326bdcd7b0299564e01d9776933f09dc4cf505b8b96416a6e8cdd10299317e62f814ca6974d2c0a64433857e0ad454e440b881610caaa3c1532a8d54d616795cea437034c90d55298b9658d2a76c4e329d94c762ba931ca9bb1564a6e5517817a599aa77d6ff029950be03e942e80ef01dcb3b53c58b924f1220dc03508353dc69bc81ff00c23dc2a5dc6070c261f1c340988f0f6152660ba91bd283b0f1cc16496d82ea16f44b652d9806e4afa920c2b11a453efe11397549c73628cc324ddb8c7649040db442ba83a10aa6dec6351dd904c618881311ea536867df8f2c987f096c12e8c3e983f0be417e8dbc981f4b647344c03981e300c6e582151bb5303e60782090416307a607cc0f041a38e26bbcd77293236826bbd88b1aed526610182071c715146a288cd0a6cf078c0f0860926cd4df6a12937ca82f18d49c053c789ae54a29bec19f1a6705f41204d1f82be564a68ccd331a3e0a3468c4d3385260a1c699531f950607b4557530b8ac2607a976d37305da352a95cc1f92b9548a61e992288dff186c30686fea52f17240d685fa9c1f11a42698e0ea4c715448f651f78ce60b243a351b981a632c2489c7b902a6244a84ec40d001e00840a195a30a6940d60d2840693f31c3c1de88448dff52ec4fc86fe9dab06acb9e44b789ba12da725c5c7034e3cea712d09f26e920fe2b9900d206a50fa2c9d7612e2d12ce2dd846909665fdc41f891f0a76179a29cc0d70e1e0f4c29c85929377410ca824749881a003c010857b0b9641ccc8685cb29591bfe20684110a0a171c2504279879e58e20a6c74913b609e43a489bb029a1bfc2b889d309b2392c4f185bd0bce247c4908923205e401c48d88132daa5bb44f3899d134a177c76a87d113c615c42de85e71242401cb7689a513a6248c48d96d5133a3b541b6839b001e187c010801d0c1a005c71294d50f5205143bc833725e207444cc4e258ae2274c4f185bd0bce248c48d8921200e5b544ce96ed134a3b541cd89e30b7a178cb26909d034a389284ec40f035e057c2624ed58736003c30f8021003a005c4af96a513320de40e891f726ad392e26c8e4b123e47ba725c00f0042007400b8c13205e204c4f397a9239e264c94c895e948319cc75b49f18bbe27c2409c80524c51bfe4e5814d13a609e44dd800f0042007400b8ed529aa392c4f188030dfe17e48568a4113263c740d589b91312170c29f46ff93c617142bb85db0a2e008400e89e7102605fc0d485f70dfe13f44dc4ed58a3a187c3a4860d1daa20543d48779029a205430d860d1e3a26e437a909c9dab053413c87491daa26ea8d2c5c90bb6640a76ad1a50bb6278c2e48f1d137215f476a97dd131229044c9951b0ffa14fa8d2c5bf2e5927e605e86f6829b27e40a689caa1df0db41ff49f1af5264020a6c40d082205342db85bb0b7a26e4b7189e2829b26ec13c814d1312136c8ee891f182628dc4c9861b003a005c069824901ce27c44f989e693e30f6464e8cb50512328a0a6c00f0042007400b814d0f6a1ee43db895f13ce473c1eb885113c616cc5f88a412d8a264a0a6c40d274e26642868571081e43bc8d289e713e2444c1e484d30cda26e422d814d0af2278c8dc89c2a34b0694286840d0822103c1ec928527aa593c22e845b021219b4250936b09a626e2877c00f0042007400b8a411326414c4ad88c71826279c4af891f239e58744f150a9847228324fcc279251e06ac4c740d181a227e26dfc36d2a6d28360f682b11b7d09e695c89b5137609e450691a52152003c30f80210c46007430a860d002e257c3dc90ef13865f347e189e31372638c2dd84d3293143be28e90eea34b15e485490ef801e008400e801729aa257c7a2c3ad207128368548a0d0af2178c0078021003a005ca6a85b93232647488e899312e6279c8d890ef13c528362f18a0d0fa263b40d88993170a49644c44a0d8ae2103420789e71e8a0ecc961850d2349263e206800f081e005c2be898f0a122832854c40d001e103c00b89cb0afa263c284845d00fe446c4c981a72bf13d164c4985113cd09e60078021137626d495c8279003a005c4e984d91e8a257c2b8840f0bda534c48f892113ce304c80385df0fa2419c4c9815f098a) (ReplayFast.packedGroup 6 0x28ce0a38a33118304ec56c458b87b62024407859f2ac262e2230c0d1054e118456f919515611186068858b08c2592c53544619182118440788090b66167c488d09707ae1f447b896ba918303442c58abd08c2167c557961d1037248c2bc91828c9705d4b29458b81a2465406884610ae616f43fe858b0c961db440d960b1242401c40e88c11622242eb5d87190ec52306361888fa0fa2bb240dc0d12c9629ea3b1c3d70fa216cc5f8815f1ee2068cbcc8f188c9715cc82780d08b170344230880f1012167c5678153202a29ec1ec858b0eda054c2b985791f4a04d446083028b1715cc2cf858b034a29642bc907d1f4a2bb409a90a28b1716cc2cf819d26e6154c86c446188c22af455b80d10ffa4c32230c57301a21ff48ca9003160503464048ce7054e2b842308373152a206c67d8b170b3e03440a387ad160a04ec3bf858b161a480486b8a5b16260b54671458b90120dcc54a858b0b72242c488854710ce43b4671821502c903464048ce7054e2b842308373152a33ec58b8e2b101e167c2bc8fa5026a560c0688b0d0c962bbc83e876d0ec6140427f8a5b162601bc44792f081a317e4c2395e114fa296c0688afa8c971f4440485b30b5e16ec3258b13039a5aec57d8f7109a6253c53e464b8aea19cc9b4943e88c3339c3e88e2b101e558c4048cfb13be278c1538ae10b3e5aec332925327ea1eb4325863f08c2425eac185791f4911861b2910d0aa6056c7d28143212e11829fac80919f62c5c67387d11c56206c2cf93f506ca154c0ad90d9028e33d458253f59012277c67389e3054e2b843e88e2b101e558cb5d866524a6206c67d8b170b3e560c67a8b050a6e193c9cacda71d4e0bfc67b4cf582761dfc67a4cfb99ce20244ef89e3054e62ec5704ceb8aa652b47ee4ce79c5620241538ae11036203c1778ad105ba339c67d8147160a04ec6754cfbaf7a1f144048ad105ba277c4f1880f0bbe39b42bd8cfb14fa4e5458993b9a08a1e6c8a14cfb85ba33ea9cac8090bbe277c3e289e32f7a39b41bf8a95101e17e49ca8b0d14b615cc272806f31020b548a9888d15de21fc82d810525aa034c57d4ce79012206c40782ef15a20b7467385791012203c1778ad110360b7458b8ce70f72054c2cf8fa5026a50e444388c307823bfa673c147280e339c5825395834a0f046a54e79a76a29f2715c8090ffa206c1d582a715c20f5c56883d914fa05d416e93b92319329e73c8e2b051a0a646534f8b8c8218fc8394e6b870a39aa7b8c15f06d6068c1b2837327c93aae9fa8e7499f70f0c67d93949cdb16cc2cf857b1f8e1fe432c8f4a9bf70dd49804de19cda33ee1fd8e769093167c4048655213a212440787ab21164364331812931d5327e06982c3193d28ce3d683a5146633ea40dc809157d0a9e404881b054e2afa6d4d503103914161ee8eb0854f206c15385052f9a2ae2282c81b1bc22aba153cde110120f9c1d282a70fae6192153c81b157a15fc2cf8f3b0f8a378440d880907ce0e942d585df075e435c55d85051d6261440c88193054d14162cf857f0bea3cec6f0881b10120f9c1d28811035a14147268da91d763e2cc284da98e561cc439a8eb930263ada6a4c1b11abd206e40483e7074a0ebc758985f10120f9c1d28dfb1b5237843e285ab0bbe212c40d81ad036a064c2bf82a79a923aec65882a71bc535263348f709037212c40483e7074a35241d78dfb1b5261746f0838131ba1f143fe8e7d07da236c80383dd034e3aac40d876d05fa638c67e857b028d3aae2de8eab1595638e3f8822726fd617e1f38dfb1bc2617c0c883dcb1bb617440483e7074a0ebc40782ef068e3ac2c6dc7c50afe4a2ca56c63f0ff14e6e3e2880f102216ac2cf85df028e59542bd94ad1f8e1e6c31287f9270a4c140c8939a9b530ebc40483e7074a3a2c6d48384b17315dc7d25561aac2057c2d981a30fa220442608146b1630ec453a58a38f363e82c16c5b302be60b40d144bf8fa2203c2cf982d1e32560cbcc98a30afe63acab084bf0be960b63e8982cb1471f4440788090716558c1b28f6b1e32181c964800b03ce3a22a56c021001e10340a194acb11f5954bcd588ba0fe41ccae7840d0c825954982586da55e378ac32c3851d155e0e3f59385199e06fcbc1585f87ce20241d298c0b0bb20241f383a51d1561464258eb0b05b0dacc07d3e52ac14fce32493f2abff19243228e889d570b74c078e789bf72024aff4ca7994e37046fd4d4990120f9c1d2880f1bc20bbc56883ad05ba39dc4258e791d5629f46a4980f875a0b7473b8193194e0a6415183e9072659b646688d89d570b741d687fd02ea0e5cb3688d29bc320241d783e7074a36a64088eb11d160d3c4258de31d76603c1538249012632c2612cde11c86080c10582091b523aac612803b2e65607e0138126b007146cc014ed38d863b4c9e14e6b85ba39aa960c80507660fb480f92c111c15fee1d98a96af5f03ec05857ad80120922bcbc2192f495e361259446af07190c312577784ce511abb6c22f1aee2a02ba9c6290d995d4610d8bcaae93064c0d8567b8cca59ec7b5573d91da251449c85ff0ced5cce1139770ad3700f4b4d572d8c5e081c32b8676aca31d3c28841498a2a146c18d8148aabf00dc2aa854b00fe045c22d4e49809a03dc0384df1807e5db26c3c54b2abd31867248c6104ae))) (q (ReplayFast.packedGroup 6 0x16043e2912ca5731d940a5527386fe4a7c3f9525387f6351202ac0550986044491e51898e5a4622928c633005e105a923c72d24a148f604980e6a1db40cc2c08381063a1fc2776c62f04263bb2851c7890ed5425e2e784a4a09300cc6228d3104a6344a7bdc57b0acd017602e8f7aa027173c2505003906e173c0614f71843a4f927a5cea9184d3cae1ec81a52a4d3c9686c81469e3335141fb8e4c9e2f338c6b14ec5835e101273ec80f0fa2558cb5d866503f6004c0b0989c9ce315dc86c4e6d9d62519c73e4e6b901e204482292f29c5732c46fdc2911bc537866d5827d1b0a119a6ebc00724e535063758d29817a1292675d69d1189329e26f8f252785327e6a28a33851a35c2488c2ef1cf9242e0fa836891a30024923471d8af61c72425c40f029a317c0728719099d1d8e1fb83fb26011c767c5879b0fe1162e14d8d20897f5b5c2f342a7aff258720cfcacf232a2b2a068c0d1054e20241d2858b101e067c17790591585067e38e819f01a211842cf83770ec66314068871d08c2067c1bb876310120e942c585b3034e0f6c0af84bf03451d8e40483a5054e20442d981b1036a0f6c0af982d03463c640858dc100165de4c06471d81a22024afe419f854e034423089b513626232068c58b08c21f1440788090ffa167c0cf890b05de034442583d90e3a1d8c79d857f2516636c9cd85f50ff2112cbab476387562b2c53b82dd02ea39c41cb88d11c524294bd3471d909620442cf83f907ea3cec56582dd194d034623097bd101e242c177858b033e1f14068859f0bbe1d8c30a86170e2a1c743328911260228ca488c37f12222b2cae68a8e92230dfc2fc8f3b30920fec0748911184a0f045668a4b193e2b1a488ca67202a2a123b1c4612f7a242c2c5819f0f8a034440788110bbe33ac1bf89110bf215fc69493db3126001c009801525fe050c31298a30ec534a648581ff08c25ef4675837f0b161f14068880f0b3e177c2fc8f3b0afe61249ed83fb31264bfc69489bf1592412453a4d2988c215fc2d9859f0bbe622c7a587eb001a06fc4cb807f11c933ae48584610b16067c3e280d11022167c2ef8a330afe17d43fc84f10e9e1c8a519c9cb138e2b2c736936515fd242e1eb846106ea606c0cf890b139662ea485c3d706ea606c407880925ae4c04c6d990f0f611eae1eb8dfa833f11842c587c501a2203c519819f07ae5aec1ba981b2ac619943d58ceb1216274cc464ceb895a29e23d5c17507ae0dd4c0d87c50ffa0f1c829889521ce3ca41cb893b05b634a4bfa8ceb2115067e2c58a3301a2118440782ef0f56067c16e83d9078237849764d299a82270a0cfc46107b25ef440782ef0b1603444d48acd135a34a40cf87190f0a04ec5258ac709b63caa3d5c7ab12762424609936520a629b23d5c7ab0f8a203c2d585df0ec635042bd8e2b14f229b47f5914305ba1fe43cd837f208a55fc53397bd03da375a715c5bd202a2b346948feb129e13443ad4d2995922b344d6857b2771290616e901294671ff4068858b0ae6400c23087c5101e16cc2cf960b209e247c492876d182625345198a4120a629d41ec97bd0e0234a45298bf1034a0bbcc6a8ac89a53139416187470cda33ee2c087f094831f146a0857b2d921fc2519c01f137e15ec86c48499d5635323d5c991202a26a23b1ca75202a2b222c5c461054e2ac43d58a6b07b25ef42c58e8f027a0dd4a40931f1bc9067e407890b05de0f64bde9045102220242d981a52882067c9ea84031b82450c1d480b92b51162e3d58a6b054e2ac42c58abb1216517a2c5c461054e2ac43d58a6b07b25ef42c58ab90b660f045578bf102be0dd43b18a49034613942618e968f57162c55c964b01a1162e23082a71562167c2fc8f3b0afe612453585f514920544268858b027a0dd41fc90d715062abcbde8abb00de0b541e187011a523c5c55a95e1156d162e23089a513426232230c0d1054e2024230858b15622af455c85f914d61eac1eb96bb078e2124535984723f2292487b933e90931eb49ef8ab68f57162c1538ab108c22ae42fc8a6b02ea2af42ba80d11012366c55783c30f562adc3bc982e8f57203c404859f2cfa62e22c5c46101a2162c3d585f916161dec4248a4092232a3c1778acb05ba4ae2424c80f10121eb4230858b0f5617e458580d10b661ff42cf884912222b2a424c57502a60b743dc83c1269a162487547ab8b161184068880f101221245858a7702a243a45658a3319f64b243d5863f0c8a38ac58483c707ae5aecc288ec51d8e1cecbf24e2b82ea272c4e3880f0b5e5aec3808719078e2bd406b818b112a226487389012fce2a9497b84d127d228245744cfb8b1621242308a7701a22c2c8748acb07ae1dec1e38eca9467212423080d1161615d43fe900315fd212640488490f5a162c0688a330ef6290691e8ebc9467034442487fd32162c0a424c58b01a2611c8fc84d1109229ec52c901502ea2b3cb5d8701146613c457c4a3382a224142348f1d15d921262c5859f1466212486b8a789093203c2cf88093172560c85685771d560b7453696bb10923e2cb318a4119cf3a74751873b1c8129061b983fb1482299a671ce8f07f63ac2519c59f1012203cc5c81350aea339a2c5c461054e203c404859f074a2b6c56f8575146662e409a958319c6162c5378ce782ea5982671ce6b1585) (q (ReplayFast.packedGroup 6 0x25468b8d371a8a08041b982d9080e22e445b88a3123a06dc1438c9f1ace3484332840d03820d7c1ab8d830d9635ba150c6e9296a0e7c2cc8c05106609f41b6837527ce4fe404c880d01b71454b324095950252241a78d588123100c202839d073e0dccc2f8091012a1d543ac90af01b6043408882552c022a0206dc40506e6100c1cf839d012202543aa90af239e37f47b982a0812b100c1cf91cf012a37f462182a0812b100c1cf91cf102a025415097fd01ba036406d42a1964e358a06dc42501d90256201839f080a0dcc1ce938930be1b9c04a922d16e50256201839f080a0dcc1ce93890122617c06d80950cbe1d6c086811116e62a04a708c070542084c1078e60854336ec1508d8881b7003c0068403104e20ac20291790f9a1dac1a480958122100c1cf985f1a323512048c61d2d26156c202837308060e7c1ce809109f6036c04a8f73215e1d7204ac7170bba20bc41588270dce1b84a8d82eb02fe02542ab98031b061564b3f42eb803e3ccc3e682eb0ed502468e7840506e65a4c30e903d0ab64f94201839f073a1ca4303865903c64ad47b9882f104e0244a7c8013003203b2048c5590abe058404a809101d940f6201839f073a182436a81e31ee51876b49840506e6156c9f28403073e0dd4c2f839d239e17849b9903f207a057cbfe85ad029a53e4394861d1b4242c49fc919d06d615448b65693880a0dcc2ad93e508060e7c1ce9692a9f3184c3e994f8ad272a046a28d212912082c8578d6aa9135a4c6a2455b88060e7c202837330be0e748e78dfd313a156c7b998a3313e04843a78d451a2e35aca448c46b1472a04091874f11ca0d24a26589f9502045c3ae86591796557e59397749ee7100c1cf989e8ab720bc41588270dce1b843a6874b0242048c844803723fe3dcc06480110116023caaf8d870b6a156c22d589fb0be3112c4ecf6d03c2624e01d811cb11737dc12d8e22b0cb36246928d949b0720ac4138d82b0bf523ca12985d8a1a04828b6c5cd073e0e74a09916d21b220ac12a585189f613226c1c76b22f130ee6c18c3aa20f46048834d9782ea201411c8d97073160beb5c8a0cb05b31140468258b0270f0487257a78066354a61dcc3b1b195a4611c83c91be531160198d13188a34fa698c50d0eb1344e0198d30988b09346894c43854a0e7c1ce97a7125a316c61fd48f04b3310c61f8d1304b23112621cd0d2d22310abd3c239054a34da627d37d189d55260709548989f08e4bd34255989e0952bfcc241284a025c0cd57eb900a08e41e496ad221d5e9e1e48d2aa9630a94202516d8b9a47cc8b698e09c0f173429b4cd799ae381c17e8df89f470ad46fb4c5b8486090430498bc98af315c62d4db98f923f741b44d25849a09446dc4c4b849a096462e425384a636525bac6a30e963e8a12acd2504aa097c5ba42559896095462a512584aa39926d1ce3b2962097c89282409b0752c46c182511b455e7ebcf8da6aef30f2415a8e50ae6b04643ac56cb8032002c06042539bee094c63254af9cca097c63252ed8b9a051a7ddc08d1f75476e6288d95049e36227bac8271e1538be0968e058072050a6cbc8d31136479266dc6791fc533661e28ce299970f1455742a587ee332c1524cd58c9a4bea666cf5501960902665c3c919c530a610e90ae8f2b00ec0f042a5873e0a949768aad07f608e470442a5873a0e7c8ed82a5073a4bb41fd839f048200243ca81e90c12090a3cacac111a232ca152c39d25da0e7c55683fb07ee20b4412882b0f2a30a4665825b049a0a947024ccb955a0fec1fb8ccb1c5e0a967aa8241284a090ca23809727f20a9428a85b499970fec7a98019048230eea578dee98530e741cf92ed10560fec5568c291b4e4e5c00480410482315a614cd8d155a4e5c00480410482316a3cac82b073a4bb4560839f155a0fec3cb8795160e30a4569976905ba333466a825d04b6332c7ba92fb027630ea66ac2dd1c51332e16e8d9698534bb43cb8b0710562094416876d073a2b041cf8aad07f60fdcb9a8c29152e518c0e48d8d058e29740d581a5161e440c53f4c298f921e5c58389e715822ab44f296cb04725de466c8365185204ec66d8cd504b6332a66cc15f14fe04ec1e38cd8aef33d54a1286af04820a9400c80971ea616d42ac97f4ad971e543c48fe321365b2aba5c3c714fd5cd628e839d028d5b76a27825b04b231fa9dfc8d12e964efab4ec6430d313f5e7eb91ee830f13941e38186acfb1f14c145263a4c63f7a4ddd1bd09ca26ea82ec4e520ba3bd2b30cf0d20a157861b086652bc1594e3e8815f06d261649f281a0a707034c9c14f7d8c263df2afed5110e0e25243a24b558b9e5b72591cb2307a62d52af0c1f903f61f44b9a4b4b96a21c3c5a5520389ca28b20c3c0cf02ea061c82191ee9cfb39f490155cda95a2a5268fd37302be068468f989f1ed556a60689566aac71f140688850aac3140437984a2aa4f5fac7fa5419878a5062a56d4ad14cd249e4938efaaa07304ca4354ada95a2a12968d7e70d8a233496854ad8c962a3aa33c2c11599517e2ba934ca7eb114c3ae530ba0661a4498553df81c204828bfc46f22fd4ee60d38ff0a737411c896533f8afe5192986d02f20e24852981d09f2a8e04d4b3352f7ac0e1f82976c3f701c52cc61d783c1078e2cc296bc55726054b2604a81a2a25b) (ReplayFast.packedGroup 6 0x1d6432c949f0c3a507c58f42a184fa157c15045a7838a623c500455f95022c9cb42977485432a043aa8be12abd062e29c8091054a0f9c0c584670dd24e8c13e80b302325e220c5c53901220a94125818b189a523c6c2418b81220a842af8147054a0dd43e4824b031614e40d291cf0d6e1b9c496939d013a042c08c85a710161e243b5883522923a2416d859d09961b2c3ec884116f91f664208b7918d62dea365cb2f165631ac59645a78dce092c496939d163e52cc5d981a501161b543708b4d22f219e4c5287f30a96208c4148b888abf02441528375273e53045a18b4f169605348bc42a1831602440d282a5239e0a841b69347273e0ffc5a783ab169605345a3902b0a0e4ad437387d8854302440c58539034a0a948e781470542169c4fa855f0d9629aa2afc76d1d120fe41b9855f14761dfc54982b107a604ec67049f595822c643bf8b068b4f473c4fa85a71476440c365c3d30d9528eebf88b0293eb29fc5608b1915e2455458345a794d6157e53d8a7f1fb229d2150d02b256a1b9c40587df2f0d022e12585a10b5a169c2d98c051e164e7404582a102fd062e0c5837501220fe451d8b4b167a13ec29c81a503560a948e783e70abe27d423386e9274609f4059978893eb27d43738b208317024451d84fb0a720a941f3818b0eb21c4c6f0418b81220a941ff83ab14762d2c59e84fb0a7206940d591cf07ce1ba437386e1125a119c9ce8b4d022a042c309880b16a2001c0c5874b0996167441a87891641062e11a81fb11ca062a5a8c6e90dce4e7429080c8969714e404882a507ce0db49a3939f169e2d2c3748b4d08cd2d3e006801f028a54725a6c6e70daa24b49ce810b29662c7c79996af0c492cf604881a5035629da590cb0b15722ba48aa8afe947702440d281ab239e28ec3738b20963f006ca494a3b812206ac8e781a5054a2c848158507256a2034a3487588abf0f1c1e48b3c8a7302440d281ab054a473c1f381bf0abe4d1c9cf8a3b0a722d2c58f8b4d256a2c825a6c3e701220a940df855f268e4e7c51d853916962c7c0d281ab239e2d343ac850716412d361f38091054a06fc2af9347273e28ec29c8b4b163e05340d281ab239e527c8158b20969713ec3ae87590cb21c4c312801d081e1044124985102160a0404a8466963f024451d855f0a725304152836d07fe0eac9cf9347037e06948e7814d168e40ac28392b50fb3527c3ac453994760244152855f06da0ffc1d5939f268e06fc0d281ab239e1ba437386d5163e18945a185390eda0c543ec8b4516422d1e5a3978f15f22bb49a28a7a968f5e3c48c8afd15e24d1453f4b2195fe2bd453b8b0f02ea4794402889515d21f6e2ea95be8fb31f4c33694850ea219f432f948d06ce047c0a780cd171a1f64585978f0bd2247c609818914f51f663ec8b0f2f1e17a43ed89228fb31edc3ec933512ad14e62af836d037e4e7c04882a5268e1b5451d8b1f0c4a1ba459096eb0a712c863e9885f0662075c0fa814502b60d9a29cc1bf01220a942af9347273e1ba437381ab034a0db41ff8a3b163e2d1436a862516864a741d591cf06ae14e488f914d08bd14e608c811b04662e340f2803b1806524408f84d10e9a14e47528b4b2f1e179c48f902f24762a5a29ccb4d169e2c8429c8b52968b13ec85c4b438f324cea58fc6e70dd2003cb7b81e494770244152855f06da0ffc1d5939f268e06fc0d281ab239e1734b8c87a51066364c98c81e5147607d48bc89cb13b6264ca7989e6947717343d282a5268e364c98c81e5106643342d7836d273e06fc0d28b1f2b0a06fca4287510e9619f48bc8017003a103c51d4b1f822a52cc11988b98cfa46022afc1bf01220a948e7855f0dd2166460288330c9a22e4b58810b023202cc05c875903ce5ccc32c821d0d26537458f85cd30b63cb42d791810e52103cc284b1f8c9a079c10e9733037e5b949fc8c0b1f2e3e441b348b98122157c374891d054a22e258ec7270ea9247608d97730eb922e6140850d116f047c9ff87588abf024415291f3274e3e32175c2eb0ab7093c639435f8b5e391c8c042eb9c260a4c6e2409598c20254175824f18e10bae708809584ba094462c4091a39e156c1af8095073e0244c4e82eb0abe01e4a4281e90eba1d54303860909f61ca22afc2eb0246047427d92fb0c0e1824321947485d72cccc499550812302541cf855b06be0244077855f05d635146479447104f0a646b8455f988602522acc0190543002c06440958ab60d7c0488095080e0dcc2ac86e91066564cbaa80b9023902562af840706e6024415080948abf101c1b9837501220d3c1a3855b06be0f541d591cf0496617c2ac96970496617c9ce90c30dce157c8448cc28317062c11c9887052237122afc24b30be22dc15898868ab70db4c05435f8abe02441af824b0ab650941ea83ab239e0fd41a3837506e6209a45bcb4716862c74a798b44904f430c413969683172d4458f8175100a054411c8399234e062a413c6e7273a092c8448cc30d9608e49208b428d9729ac56094f3157918760a39655220d157e1af8c43080d0d7e04883d506be157c37494b5073e20cc1b683732cee564cbaa800701724cb4076455f86be02442add4250ab2101c1ce91f31a6e351464f82871a424e9c9f2455987ea0db41b98f8c86bf024407782a1284a0bae1f3872b102a)))) (q (q (ReplayFast.packedGroup 6 0x4e74047808b06261b2c4a987df0d6a539c45cc22f046a01649068b9c8fbf03b4048939d0116023c18989530d96157c20386b59b360bbcbcd431387ce119c203858d0625157e04880ed273a023c1f3853308ce5d04189ca811a2e35ac1088d4485d72c9c5ae8e5081db03b4047808b05d647cc286807d280a0de4970811e85d74e9c07642a188220a82076c08f07ce3e347ac934703ca001c01d804501da2dec54082eb18060c844198e070e9a6252076cf8d268e0794003808b03ee03b2175c3e705d6101c4a9846685d70f9c1908e0708ce5d1c20140ed811e3e349a381e5008a00ec7ac83e701da2a0460183211c0e119cc728d6a81db0244175408f81221f7c286855f037e521458f81a51172023c59e8227023e02547c681e50e960c840038009001e03b41af88350b3a4aea047c50d0abe2c7c0d281bf0fbe022c1ff8b43011e4dbc189883310be1d2c33e8b4722f242141f2408f96860ffc286855f163e06940df87df0122022c5c4948d008252cc33e91812056032404786b510660cc43a591790ece47b41f246b5837e57a436a86b507c92e2645c8b7b81222de62ad8e4c9687157c45c87df012230a497d80950e960bae1758e4c8ab7156c70b48b98a1a157c58f81bf0fbe0f9c23385cd0d9626745a181e3117219f48bc8836968706fc3ef90cd12a605048c0867d03c92c7ea428407167a04922afc0910116157c9ce8b7b15022c7c5bd8b430122022c1fc8b7896fb0dec2d3912e96f3522c5bc4b7b968602442af850d044208ac09283f916f32d746fb8dd3053639425aecb5d1bca0a246e34b5d850e0a3c70d4b438122157c9ce808b07ce101c233899d0b9a1b2c5a58a811686043c5e48b5396a637dc651829d1ba52d4e6588b518516385a5a7ce09195a0a746ef4b4b9b4e2d2c5e48e410406377a2afc09107ce157c20394b3022a220c23385cd0d962d0c5408b4d9b4e2d2e5ae8c2296871f7c33e822d038245e4a08455f8122220c2868b430e961b54373808b07ce2d2c540855f0d96119c58fd489179258022afcb430dce143436a874b16962c7c5408b470fbe189432e865f2912042c498855e96972d1c3ef858d0cfa1b2c58f8624968f103c20884c702992d0e2868091011620cc6c287590fd62d0c2c68379027a1734365883705de16bcbcd852d093e42225a1c3e7070e2a043d284672902522259ec227291922e60df88b903c52cbe7198c6904ba3a1a596c08d1f5a3cd441b4b2b85ba351a590c37f0fe528162698a728c3b49147aa84c88123187404886d5048527d61bd8a048c3b27d430e850d0122070c1f387590eba210435792450fbe3e6c08f9485189a119c4ce8a3b8d9618924fac09113ea14343ac92451f3604824fac0910daa3eb4122809330b9187604882a530bd16661ce8c431531062e3ac92451c320482048c091073e1ba460288330b32062c0d280990c3a564428a85cd0b6a20349f38dc104d2564c08e461d8122022c1cf86e90c3a062c0d28833070e24bc19093a31b561abc3ac810d1b3118761cf837f0c39062e04881c30c2e062c04587d9879219361e08ad28c2f0e7c37488330116317c82388e9280e4d1c3c890451a61062e048839f0316163430b861d8dd220cc3f587550d5e1c9c9f380092ea9185e048818b0b1a0e7c374883301160e1c19093a3011a1c9c698418b81220e7c37488330eda022cc2387970f4a366c0c5866d2c05062e30b861d0ae6054c0c585388c3b2c2c0a985750315185e5658ad324362b3a048c08b012114e658c83d114f5062e7bf92d281230e7c20381a507fe1ba441981c307ca317c04882690c9a062c12490e1002200248f6920d0e2a57a448e81e7116e1d3c119418b8dd21c446984091873e1ba49d18dab02321c443ac408b81220a9429c818b0b9a022c10286e92a7e616a102c92d2e9e20da045c53901220a949c782050dce022c58f939d1335022e10286d50dc202441528539271e022c3ec818b0d96189430b888313e9185e10286d501220a9429c938f0c3a022c0c586cb0abe1d6c08c811b046a539a102c091054a14e49c7861d01161f640c586cb0b9a473c41988370f4a1e8440686170c4a20a49ce8841023627d43aa867d0cbe2a041028c2293eb1964332976c90831d6432c875c90530464b5886590eb1185e30b85a70e525cd4626461d89f60244152818b0b9a14e430e8833106e1e943d087d906be36142d347d9a9664e744ce461d81220a940c586cb011614e437386e1169a1874bb6899d03822d12365c5cd10161e3c41a461d8dc20244152808b0a722d344ce899b0daa1b84312865f1c82377c1438e088abf0534b7543539b8a09346e642a1881e61440a6408b85421ba449682a10dce1ba41b6818b0b9a14e404882a501160d4c9ce8a9926fe15e4a184353a11247fa045c2a10daa1b8437386e906e60db404883f90316173428a8539034a0a948e788230f1e157c1a9808b273a2ecc77885b5169a11e21a9c78f0a2a169c54c861d06920d4cbcd852925ce18943348be517822f3a30ed55f1501157e0c5878f0542208c36a86e10dd20dcc1b6809107f2173428a8539034a0a948e7874b0abe1b5437086e70dd2022c9ce8bb324ee16d458f8ef1168a11e2150c37306da02441fc818b0b9a14e40d282a5239e20cc41b87a10f1e20346d5827d05424e7408c94b32d62) (q (ReplayFast.packedGroup 6 0x62a44418a0f15391c4e2cc80e10e2e185c150871303822cd411a874b117324c421e81fe8e2708bc116866d0d26019c59a8a0b1f72285a2ccc0e10c2e11e40d28357054213ec2cc83810cc222e43a594810e262c9c58f8a829173069445c4b1f87023a2475795a4917313ec07084cb0b5e508c8ac83de8cc3050c702803f023d16661ab84790c2e038438b81a5054213ec5a2838b0f921664a1184cb12621d6c1a3859d0b5e11d42a7863d0fd643643b581470c4a19844d04599968a0d5c23c86170b32038438b82a109f61c9c5ac8b27163e2d6c08a8b5f132e22e43ef802296bf2d6c05c888315012d6e9ce827b15012c9e0df8b272ae52d660e081fb2f4a001ca1447178e2e5aba5a2c3571d152c9e9c4803b1171198632b8ccf2a624e222ccc4790c2e069407085990cc23c8454e86e50e2e1d2c543871303f62f2c00381e716991c4e6bb8c03007655ca2ccc479034a16643308a9c8b3311e40d2838107161f240af83570c2e038415084fb0bc21b642cc9423099624c43ad83470b3a16a42d7854f0fd643643b581472f062ac22ccc0e108f206941ab82a109f61c9c2cc811f301a00ecb8d4599834a038408a80b90286166445c97a5285119861ab8617049605b4441461788f20d5c30b866109f61d645a280e109f6047c5a7871327ce3e6c5934b4f80825dc2593c7130e2e069407084fb27ce2c9c54087df153a07ec15c9886968b069408a9773189a0a145408a9d163f0ae472646618c2e11e41ab80e105422c7c7028b352ee608ac0e295a50cc12c7e1ab8b1f037e070c6c2827d13352c7e07084fb023e185c34482a1163e087445c92fa968703845a14b1f81c213ec08f86170d2611e40d28357164e2c7c5a1c719126227ac21e83851bd92c9e1258d851eaa3e6c2654b1f8c2e1a4c07082a109f6047c3368479034a0d5c7f38b1f04fa02e439384cc963f2a745528aad077a486c5544a0f96b22d7c5ad83bd2435198608a8b35189a0a145004657838a06fc667461789f61d7223cc0e109f62c7c27d80e10542185c1ab814308f116660df81c52f36283a23cc1c508f10d5e07083570b3213ec15086610cae185c58fc123006e04824a3c2a1166a048a48ed78f0bd122e6070811f017253aca1395ac906f2d2c6bb47dfa7fa11bc18943578b32198432b80e1054213ec1d183a50dd20d5ca14942301721c9c08f803b04fd0d5e2cc83a3074a1ba4330865701c213ec0c887df06ae09cc48e811e9053337c71f82fd1c510d5e1ef872707460e9437482a104fe045405c94eb0286037c21e8065069e0d5cbcf8b4d15051f7e37484fb0eb1198678883a48caf166432b86608d6b15cc8bd4661838606fc1d183a50dd209fa32bcfe7074602f44d889c713ca26dc2dd92c08b33038415084fb034a048c09080370c2e195c38c85988caf038427d84cb126216c4b91461781c2008ca13947727f91666bfe81a509f603840908123006e00544d0895f2be2279223cc1bf2f362682109c7b926d5081e69a8d15049a350a0b1d6a72f8d024623c8e74811f2d2c540408b811e0e7c048938f037e1ba414080b91066022c0b181a502325ac4414810b0eb23efc15097e9040e552caf4871107c9081e047839f01224e3c374828102c620cc08580b92d623efc10e8b4e82c7023c1cf8091271e1ba441981bf050202e40598c05011652d420186171f7e081c150940f07c9023e048808b011e0e7415281630b32084c68b8d4d2ed241b42afcd7305fe3322109c2a51ab20b6c152821288f3369c17d8ea686a751fc5e3811c82c7023c1ce808b128e0a94048816304270fd4a264163811e03b61528d58811f022c04792b501da058c02082eb268e07941bc84070232045410942ebaaa24e5c419421380821d743ad8b3306f2032411980112419081e085810d080e1d744cf83791665058e2868213040e023c0768163011602446bf875b1a1a042c649829d290235e2109c213012203b410382eb052232440858d0a85d7023c0458163040e1f7c6bc4213811e03b40458163040e0a1c6bc821302323442109d4810eb5081e045808f01da058c1758207049a02446d6872b0a1a1d6c1098352885710ac22f4213842218bc07782911936042460480290611081e28680910116023c076816305d6084c60880291b5a081c317872b01de1d6c1848353a9020d4a189c00700220322184c04f0cae4fba109c091022a045c084840708061d6cbd28353281a348a103c20704260d4c5e38c1085d72a0418483131cc2081c1098dd305d6306a189c211041e080c61782eb1bcd0c266db8d95042a082c5ff8d7d05d7045c02c920d0eb5058e045808f02c616343658379027a03b495a90892f36156417841639172101a076c08f0122022c076939d0abe0c4c36586b5163e0c241758379027a169c468937f0f4214a49738163104650ac3308755025219940cacb350461058e0768091273a157c045808f06261b2c58f830905d604f45ef937f0a524b9c3d0837911a2169c2e68515256a20dc36a8b4522f211e49df85b5000e002c03c82310cd2058c0d2819508051986411942b0eaa198c33098ea85d7022c04780ed01224e7458f83130d6a0e1c54090cd10122c9ca4481a507f20baa593ca81178e58040d283f9164e538258fc4072eda22e43efd4810a1a1d6a35acb7d23c1157e2af809101da) (ReplayFast.packedGroup 6 0x2484546866d00ce401ca5396d51545040e1ec89bf13861f14ab193cf06f6623205bc0b715b2040c88d8a748207040c05b8ad902e62c04102844916060ebc16083f111c241c48f7846189b2282a224c3db0ae64744c898b04820702dc56c8173160208143e885df0bc6294c0da84e505ae3bd448f892b124a304c440894d20ce29d41ed815f30b249fc8db81a10e0216b42d880cd0e8a040c35b809d094a129c21f84490acd02de05b8a7502ea08148e796c516090ab61eb8375179d02de10289bf138602dca20842117e102de52981731602057c10291cf160a16f41eb87d1137e270c77a891f1242248c49588b3200e22b444096d51546118458196ed156e0db4c48836503d60b941738217151a3d940e882ad016e2bca156c2c309ca1c240698d8102060ab435b9472816f3c8cb6192d527fe02da230c15f07ae1f44bde83752ac60e0cc4889fb0b664f940d14205960e05cc58082051262294a102c461160e05cc58082052fae2b62102c20502be26fc4e183d5034a4674210819c88c315cc1028b07100a05cc5808ac917621efc7fa90992be225ec4c08ad9156e401c8388ef514a606942308b0331a62c142de96d5267a2a8c26884d9017a4f7c57944619fea25f4852891b02a61efc5df96a5068a19b454681eb00fa16341194205840a2c1a0f8d22b123e5b9c29e853b03e1081653a81732e0e2c020b9c46115b2081427f857302e646c458285a7a1e6582a0b9c46115b208144df8a75316205d40b990230b4d08162308ad9160e0ecc40282052f922c0a102c46115b22c1cbf08b0509fe2f0453a815f0766178c3e4820514a606d45d696f909b6609457942058b9e2c7c6058aa3074608125e0c4611713446c56c44ff89fe2b222d3cb032bf22c1227fc46115b20eb44df97cd160a426458395f916061e44b9b8ab688c3169c58285bd137e270c2b984ff2c9629d41ea815f17822c1c3e898a907062e2484987010e3211840d28af306da2dec2f48a5301a66244551891f03d608e415a88b305592f062d38b051782464c5814bc1895a13fa5c4c3d706ea2f0227fc5a7160a2b246268c591606488455b8c6107b22e2452996b509fe2bcc26d83c11d852e261ec81a517124df49d88aa298c32b242d38b0518b22c0c3dc8b0717625fca62cc9bf138631641ec956306f6472262ccac90ae62c1c5d893ba989b169c582864b14e9169e62697a9160e169c1ea8c5916060f242b9961f1ac60a948b2876d25f131661ea85cf06ea22e4bf482a51546081610288828b4f15cc62697a9160e2b245d881530f7e169c581961f27ee1f7455b876d2ec5169e0458a530dce530455b8eff11923edcc409235151a019c2c685a6989b022c3738a5314ea178c0d7857302a2313456491cf160e445c2568b02989b4a641e18895112e439c84f9881151a1634203839d073e2adc55182dd1a72354c1288392985f59b41cb4a31946249fa614d13912e930469ff8756981702f428386eb2d1243443ac884108e21ca2604c7bf2fd5301e1cf8d5e97ff141c37593f514212f9611c8d12979f2decab14bc987b639ac1c14b1f86e21f242e7934b21664e7c3cc855329be2c7a5e0d1c92ac52ece2e7839f0de655023c8d69f074259ac3c887a31012177c9a586e70b9e45cc51e90450aae438478984712e5634cc2da4b9d8f3259aa5c4c5070dd6284405e839b170b0a049fa88b696fb4d0c82196e696f70e6c1ff4b5f81a24a925adc6d72f8502fe05f9532943b141c50e4b599aea2d167d688829687133c0a64b2989fe5702593d8a10fe52c7e7a887f2946316cc1c14a1d8dce43443ae913108e2336a50bc507215514be05a852e942b0694b27919c941f0694a954a0ba1762bca3efc3b90ae60fb43ef901c94031394ba149ed87b2558a498d1691de922e61ba98f08fbf161cb4547bda09a22523c1c3c11e2d1dd6ab1837123911c4e1ed93008cc31c1c16097c482e70f9c4f68b8524b2294a0b8c151077e1ffcb9d87750f06236446d88dd203e3f5460994b9200e427c29d87bd02e205ccb7e971302d6452c34e804d004e001232bd0f52051185e168806f07de407c46e85470a7646122d3c4ff261516669438968899b0f548ce447987364f9a20dc7050ffe170c36184692fee23cc4b4962286af0f2c51842f18aea444a06fd2db0835032627d80e105420d5c23c81a50c2e1664330893101be032459a811f05e21c643a58231099a53ac05c81f31415133607082a1166a08c411a84fb023e1c5c3ef81ff06925e6a178c0e109f6047c38b82a12646508c26584cd0b3a16bc23a80b905e2189437e88350eca5e6a178c60b27e657fc322834f05e2333a064c1c30cae032408a939d04f6169a064c00d09f62ca408f874b0d264c8cad586e90191037e27d80e10542185c2cc893108f206941ab8fe701be28543898115165219b43a5869328462d0c50b83ab24362872389c1c3273a09ec50040df89f6038415086170b3224c438984790e2e069459a80df070a1a4c11888b901c21c5c15084fb0e3207fc0038a0b87be50a206fc59901c213ec1508b35023e185c1ab80df1f5a02e44418a98926306fc5998b35023d1c4e2cc861701c20a84389815f141608bc116874b166a24c42b094de9417038438985990c2e11e40d28357054213ec7f381c1166a037c08f823501723eb4336874b0d26))) (q (ReplayFast.packedGroup 6 0x167425e509384025dd2489c57512253cc60e08f309f033e044194541879615025f5c653248d2f9e5f5962701ee2f9a83dcf8f08c50ca6a0f832920f92fb60798beca0c7460c46e90be934710744d1504d850a09ec36c82489e1b0c3c1888fa08b23034c2c849f986360c747d043579e1a0d5a2c8c70f077a0afc78b89f9238223642a185912b69411e16d8eaea08b17743e996aa8b27136c3878592a0870e1474750238dca408a5a1c40f08222d0a816c70103d60aaa3cdc7c50f361e7c3c5902ca07b570ca7b502d8f8a0344ae2502980fa457a38ece93081a14cc3cb85cd0af61f1495388092e9a1c743f886a31fde41b485196550c491e6e2bd879b0d0a1fc26a0c5071a813f560a88fd4a047077413f46578772195a804c51521293fdebcc8f089f73134c7dc93ea86ab1f242bd851506aa0d92064d4a301913f2680f83ed0a8e14ec89f435586d60ddc1aa4fb9a53647727cbc4c902993e360e188829eff1f241b88fc89ee71404b8e4f559ece1bda2fbcda90bed3d460d68d5e9e6b1ffcc854f33a9ea0322795c5a1214d3c9e15c97e29e4354c413f4f17877a418a4fcd0f513f13c4e34894a089770ef438784bb13f13c2e3178674897712ec4214ded9d4e0d9a03cc0791bd9047608e8f2700f22cd490c94f49d5f0e84a5244a58b9e41ea20fc6df0946129420f925a9d4f159c33497d29d13236caef4e87b07a577a292d1a10a4939ae7198acc9c8f1c1c5664e378e0e0ef43ff93869c671c1c1de93869c331a54b014e1381a20e0a708d447061a095244fc7191e411b7e37886de810f021c44f81ce8f470b141f846ed8f461bb48954c538536314a434c60510d1330eb3f836f06ca330c11a4e07860a0daa6f3c7d107b652a221cc15d0871379613e8b4f0501378613e95a7050122a63a8874b1152489a6e2c37106663712425c411109537161b887f30cf21a147f5908b24ad36fe804960a86670714006801f037e05141994dbba27a44da6cdc6131b3536de0f68dd29b5b16b40cd455d8a7615726d4c5a1033525c64b887449a3334649ba4d9b8c321c8a6c1c6f32255360607096e09aff03848f14d7988d2035c966854524d92236446876d129a4642515ca2b0fb71f6c44a488b91164dd26a9c2c10d8636a26a1c6c30e8134d688c93c29a6716bc9524d318dca1a243ae4d19875a572268ac1ed22765a92689c0dd00c92e5ec629352846708c41198319172d23e6a7688f92b8d34464b4971299bf1ffc1de97c8999f4f0cbea897498eb0ec40a882c121f131660518c74976308548ae4b7b8f9a0d92442c673110927b634981d12a4124ce0e89575126609f20c1cff72a5d040e15e8e60816f040c0c181a9251e040c0c181a927c2040c0c185f9160e2c0405b97ed15cd25063db84e30d861ffc2e1924e8307060c4a091770205250658081030306172453a8151016e2b9c0ba8941160e038c1d5935513d9250653a894114a6040c0c185c923ca12e44f6d5e315e51ace16195fc830729d40ba8b05100602dc57385c302062504529853f15e6060c5808f4109ee2c1c4ae8b030d2240b43599348830729d45298175100602dc57385c30a7e2bcc0a8810309c615f4af184f1086a167426480cd0306226443f9501261e019ca6d4941b0aa040a48ec6e50d0e1d722fec4f10bf91a96ad4839b1b7d13fe3e284bf9c6e1a92156d09f3101040e57f8573016e2b9c2dd894102062c1415697a9160e201427f8ac9176212fc3df8ab7267a634c66f44ffaf522c1c45c83d5054a13fa156c103160a2bfc2b980b715ce16ec53a891d1fe6247c5838c13199d040e57f8573128202dc57382ad13da2b2462c8b01287e040c48f916b160d27b61568aff0ae625045bd89ed160e12b46884b7b95fe15cc5bd4d1195fe02dc5738b0122d250fa156caff0ae602dc57385bb128229d448e8ff30c9624845838ac9200e0ab49d68aa299bf138452949f3b1024c949e04941816e2b9c57f85bb1282337c5828b030116294c2708ef3123e304c66789f3160d342e0d78d5e99bf2bfc4a08b8d016e2b9c5828b01287e247c609902f199e336e80c8b06999f5ea48e78a7525322b22661c2e51669327e1cd81a52c99250657f8b8d160625048ca8ab6928302dc57385c305ee2dec56481530c9629d464f93ad15460e6c66181a51282294c58384e125ba0f64b688a8c99871ee4ac88403151a0eac1ec81ed160e0d14465923a993f25cc838891c96f7200c05b8ae706da592c53a83d531362dec5298aa309c21b24b694c9b8b324f0a649d38b2781324640192d098d71a54a19435f89da3c6c5fc835e98c340bcadb4c4d87f2338a617c3d521dd302e9be8032947b39ac51e4bf1a88e2f3eba792a497830decab14b8987ae4ba250ac36d2b51282e1ea83fc938719cc88940b79e3a11ec05b8afe89ff0f2475844bfabe22b22230c175259511261ba8e8a840b16f440184be816f02dc57341738b12161c61740b7889229d45c48449016e2b240a98a75078605d40c28c13123e15cc10281731602192c2f68b0509b22ecc5798aa31e465b0c15b8239019a1c04b5f4449816e2b240b98b0108922b641d690370ae63bd42f6846114a5112605b8ac9040a05cc58097a907b22c140818b03089213fc529442188423caa27fc9bf13862852224d221156e1ee42de815309ca3bd496e936b0bca) (q (ReplayFast.packedGroup 6 0xf2456d8a8f15962c3c1b99536a0af393452a8cb101ee03cc6138c73006e3d46061808d16a12e3e1498de28a0b032c2828b8f1e97069c6af4ed5ad462b8a5c7cd5f03522e3c52b8add057e39325c7cd5f03522e3a6a4ca4d01a62b5a5eec3af07822b0a5ecc3af25b12e3e72688f185860b0452645fd8afa17f2358c707260114160658b090a0a357c0d2905715b5141658491e314a911263588dc081972f645ee80cb089214145c78f511a924b8428792270b6e4a347a0911b15aa2b8456b817520a6200c4784d49967e446c56a8adf15b205d40a883c7030a22548bb847d15c12e3e2248d4892670a3470b4505819611245378a770a0a2e3c5388f411266143c1d791f914ea16fc8bb8a7d1006642c53596f714ce0ae4745961506e21de453d44bf84722a72224c0cb097e3d2c8dc8ed508924ba276aced525a546e606584bf1e962c3c53b9211095a2b2a7a5c4bf0196357c8dc81ab25c639347a58a592a7a2972971c1ab25a7290c7268f4b81f23ad427b893281f303fc07c81011e9546e625f8b0b23132c3c688d53d14ed2e5e5498ff9152912fe06584bf1a223d0476a8933972e24ca688c4bf0f8a29dc1e38eb107ae27a45658a8f03da378ca40947f125e33ae75d8cb116df0a8c70b44bf819612fc5b78f411a222e5e0748cb11713033c06b8a5096df3d0449981ab251d24ce5398a4301d246e225fc0cb097e022c8e78a77161629549698acb019e1ba4658977f1c9a540415d8933151d12fe5868a7716162e240ba880315960f0c8748ab91d160de45478e4d2242459467540cb897e032c6a484b98b922e5a065c4bf01962dbc971918908921724af185c930924b4490891e5159a292c25c8ac6a5a34b4456951899322264c53f97c114d657c4536971906ea02dc09d9188a5c712fc5b780cb0b924c2c971531996221c1457c530b82a2172490095e30e4a03a475d8cb12602445c0678a58a6032c543848afca5df484456752e987ca3ac41e483c315a54b8e53f8a790e0e3aecaf1872496df032c488ca7716122c3c5b79018819712fc5ed8bdf101224442e495410196385c8e78e4d22cb0a1c145828d22c9032e354809901960922488c4bf16123a2c8e78acb23d6393415e8a8f2b2204f41bc8910a5c30f8c75892db87624b661e48ae28a0b2cc428252d3954a2ba452a80c7014631ca949cddb14e52e3e53f83b3171d47f60ba891499372b7c3bc8ad89717576c9e14b3b95aa41e452744bf9abe2e2c9498b3b14ee06ac53c899114e229f44c98a430d86138c75c8eb52ae212fc2f985f114f6326c74a908b23fa214a64dc6452cc63af43bc8a7497174a4c59d8d5f17162c345748c9b16112e2e0d58b8b14b6478c5894b8b97162e2456692d18786493a5c5cc9b15d606ac5c552cd8ef2543a949d2cd252629e45388ccf14f94b3688d9292a5974f0c9779066a52729bc56a8ae119362b7225fc7c50afe12fa59dcb3b25262e3c1d883b314fd4a4e5378ad515c22b749238ae2a3ff170cb894b8f87c63ac259dcb3b171e34460d58d5e971f2cec5c78e4d23fe2bac53c8b131a222c528ffd1ff23c6296a8ffc2c314864a4c52e4f4b99623d2c6394b8f9c9a2e3c5758a7916262c542e192112456257456689692e222c425c7cb8f0586296a5c8cb6b154e2bac3648b1296d72dac0c686c715dd2dae3628b6a971f1b0c5c5d1e3149d2cee8ff86b716762c345748a77248e2c3a59dcb9117162cec5c78d118b8648ac68851ffa3fe3ae27bcc0991ef147fe58695f715d131161468eba864b0c9c19291fe848f0c9cab28c45048e0962964c15f2ff14afea0084a3093e16a4a2a529b89aa5fda923d247278535760198d5c9eab598c7aa425f84963654632825f04a5334e1438cd2a50f092c62183a8a4ff0f54c2252779f8e02da936c6c918fd496e1528ff0a4a350c486c815b2fe9493e74595431d61491e9158968a4830bf41a05239817a58ca91acf6926fd48b60d594b4a3fb0fe474551ed87aa4b8a8f1c2c31c9947861458cb0a36f107489c51a788de60428d0c797028d462617197eea30b232c9e0517b87aa069468f495592fa42944aa51739bc60a4414382931962385c9ff8eba80f3001c0e980788837135420d516daed250c2488c2dd0d962442807c1a90805242e1e7900e8fa71f4c485425f82da097c732516b8bc24b224a8c66d12a1381e0af83db0fa2381a35dc6bb0009459675d986d1961457e71882f91b293abe757822f05b607ac19e515983d608ba150c14d01c20a8460a4f8b87be3a3a34ccf8b0d31455615c8d4483df141c373875682af07bc0ab514f817a5912661cf6502be330c11a91fd2075055e0ab8344885305042e584288a4b15b43bc85249e875a947a1914e9c0f381c6f347ddac0e1f728a6d3b51599452ea32814c9dfb0fb47a18efc92db0ec44b644b389a612ca25ec5a9097945263149188a27b0f6cb295139817a5582624c25d189144de08592be883318b420c4e39b1be38e2898c7d131213c460458f109f7709b47dd4eed80523bb2883c48524a1440e08492d8862b0c54aae50f9821e5962281c503264143d60159414a1e718bcaea4ad9816e2b62877c4f32b95434638a87110e32053431250c3a54e1c4438a975b029a3f8a85cc31b2471429e1d59818a1471e5cbff5099877a613a84ac56f306d0c2e3f5830a897b) (ReplayFast.packedGroup 6 0xc2c72680370c9206fc125826b0cf6385c759840d253a0a3475d874b0cb23a543658f0288573ad472680fb006e19240df80cb149e262424084d309be3acc5288a57253a012422790ef0d2a1d2cb75957303ca4aec3c9826b0b3a11dc74590b920fd0c2e6138e4d008631cc001803703963adc10a830b0a1a30045bc8f508617309c7268003008631cc07d81cb1d6e085401b830b148e24b42ad430b806e032c2f1824b04d6263c70b8c451961072e01b8e4d0ea2300484641b78c9206fc51d86fc809b2a7c2698aa08087393451c80039c9a309c5ed8bdf1b66083c21580ef00063ad40218c731aea2eec9718eb3114a43cc67c93e31d6e18e417b844f08823af43fd979b1d160d2c2b3834d2ed1010e613842b000636cc726804d1d6e117c02181b7049647ec44141b7841e00a40db8eec809b000c726803701962d146d9820f00522f6c5ef938b0d4e0134759840d036e4e040e5863905ee3af43fd979b038a1d94745830b0fd61a0c7819558836f22944379226809b03bc026400381de39346d9820f005200dc0db8c731aea2eec759844b1d6e18bc8798a03114a21d400141b79c9a36cc1078029021a32c4724886b10e2228446b81b71d6e18bc7768b9904964e5c44141b79c9a36cc107844b16de3acc12581b68857309c7268db3041e00dc06585e3085631cc6ba80fb149e29145dd8eb317063ad497184df114a295c87986951d6d2e0e2258b82885736cc7268c27006e032c063824b21ea3ad407c8a4f09a6137c5288a57086a4e2c21550f59b6639342f190f917073adc99d8eec81fb18cc5c14037806e31cc75c8e4d04ba43d475a848322322a7c3ac884105020a1407e9751247b4ffc71551e3852232c207ec03718e63ae4726825d21ea3ad42418a9f050a44643ae875901fa309c08f8f711bc6082434a8a88a1eb03f487a930b184d43d607e80ef006e31cc75c8e4d04ba4c84759844b1d6e08547a8cf51131e32c27a8c1131abd03f6726803718e63ae407e8eb501f2120c52740fd81fa309c726803718e63ae47a5c44d1e963aca07ec03718e63ae4726825d004a03ec07e8a4f148e3ad424282811d66112c75b873b0c5208541848a57131e378c2798cb1176b017c91e4037976a478c5da8ea9196200dc7a88e4c976b393487a8a399472010470b92d317694e867b8939c976b2ed406150f5984e393475c8db30052083c12d9417114a21bc87a8e4d244f392491350f5984e3ae47268db304b6083ca0b88a711ae229443788ed0052032c2f180c704fa023406180431d6643d475a93a11d764e9c75b873b2e5a39246f196bd19614e9eb288e4919614e86613825b041e505c45388d70c6a0a4c14c8de3196208841548eb684435eec1108e8aa73b0a1c6f142719c9a00dc08b82712a9e031470b8bb581124782138c5e3022e09c470b828d1d761d3428891e096d31d3494846a78c7a3ad49c586f925221a9c75d92bb0e6e2da2026c20f176a013491353979f363aea5b7c63d0ea21be494886a916de3aea9c5c20f0e961a5475d8a8104e224ca99dc62f041e00a445288a710de235c7248b9919624cec75d5387ae7232c287ccdb31c9a18f43a89387049643e29c3c44b1d6618ec2f1820f00524e04452886f1c9232c499d8ebb051a3eb470b4b6996ce134c5b442a98e5a0aa29bfc28d1d764dbe14582871962378c10d93e4a693029c27080aea5c7009443b886f25c6029a4c7c025131e21cc724400390de029c0018070a68f385c9a38cb10222311699d8c44a68f0a441468de325d23aea883ce4d18e63ad407f910704962de4a428c011d6e1d6c96c9245010632c2883d3350c5a3adc674cce9211b4c9470b4f4b9e9618cc883825d264223b499a932d01e6251475a80851962423470b5345a1e6084445288a710ee235c7c48b9919623aec088933b8e9a144299ac02f01fe120497a80b0a65b00bc9d08416a11b115c02a8eb722923aea501c215126e21b45cc80711c923aec0278cb1211a378a33dcc2701f64c8475c8649037e00bc2098eb508be120405888751eb6105c31b8ebd264a385c3548c0104d61bf433d8695140657a45115325850e378c145865f043a4c8e7b58cb0a64300bc12e8485220e3d740584bbb98e6393407d802f1b6635d410781b7176a22940018bbaa617046c6af52e9843651b27ffcc73004a393407d8db31aea083c31d8fff01614b8e00196ee926b08541468e170d5218b45cc89351272228443790f32eca36cc658826b1f314b860588f5f2f614b66240862d27914b4e14592279962042c6af51e3822a357a8dcc4af15ed4466241873d15d543e637c86a911050a5e87c82971d61415e1618b089e97120c2428eb5089a3aca07ec48301f9352675d80551961263e04180f1014d03f607e8a4e82e305c47e691192e7514162618f368197032c28290571e9639346af81a9131e064c7588bd917ba62a49ff82891c2d263e6588e4d1abe06a4284898f1e3e3ad46a480f90532261c75d828b05220ae41598e171bc6291452386af0e4e1994698872900222f240ff50578196415c8dc8d5f034a064cc608adaa373415c28280cb1abe069456d8e4d19620a54145829905220ae47588e171d76378c54780990d5e1c9c332801103fe0f6c5878729100a5f24c288b0b0a9e607282bc0cb14aa393482b8d5f03263ac415f82bb0782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128a065c457005102a67268037005252141348e1704522ef49ce40379d723934001847b1b66096c01b8eb501023adc0548c73005b03fc01690c721e502a66d98e4d010200dc3ae8eb91d6a1cf412d80a9019609f455340cb8d5e4f9c7cd40a99c9a3adc108825b000611ec5f58eba810339340279172807b3aec75a800319625b7c8dc40379d7239346d9825b000611ec01b8c73050a00b401e8de3009e3adc39d821121e63a64452869d0d3e21dc75d8e17015e02047a7403d805a393412d86350052000c23d82031b7a2294453887710c60a1c01e404f844600a201ecf892f6a352470b40379d7239346d9825b0052000c23d84971d66115c75b8211006900a6726800308f6309c0148037007a092c0658eb5020203e4639855b0d52013c75b821501523e6465840a9804a020cbb288730151013e61380031c9a00a401b803d0496032c75a80f90ab6013c6f18293036f3aec92291e281f3040424d899f1d66080401580f91d6e1cfc31683091bc6086474540f9967a3a2a065c24b000611ec24a84991d6631cc2ad802b01f6032c75d92451962020c05488751eb6605c75b81cb1bf5032e001849918e6125475989351d6e2e3c027c65f043a5d640b6403d806e00a46138e4d000611ec01e8eb50202032c6398025016221d443681b701f23adc10a96ef131e013c6588e8b1bc608649f240f98052393407c908c83971d2c32c86a31ee23c8c39140f9806e000c0148e4d184e00f406581b70e9609ac92280f8836f393475d89331d7639346138eb5020209acb9c8cb1023e5b7c2578a608197309c01e8003093609dc4cf845f043a378c14980cb1d7500f6001847b092a12647598c73005603ec05888751eb6605c75b803d1bc60a4c75d81b7211900f63a884951d6606fc23d865f043a3ecc2748417029a18dc9928ebd1c2e1aa482a8a22806f00a46138e4d000611ec75c803718e6009412e80fb016221d443c893710c6072c70b803d1d6a128c39e80490bfe083c1388eb70c52085433b427198e60974012800308f603ec058887910c621d443681cb1c2e09c46f1804f041201c2138c6af0cb20874bac8248841f3ad475c8ebb2f6245243188eb71d7a3efc74541cb84ba1a7c9928eb70e765d4a01ec47b04ba00f475d923d27fe32c414a8eb12f2e3a2a0dbc74f0cb2141407cccb11bf63c8c8e9403daf6a45243198eb708963aca01bceb90052393401b824b144e3e6c61381b71d6a0404001847b1d7603e47ac8201007a3adc31482a91272241c2739425196106de0018497272e03e67598633184e000c23d80f91d6e0854c0b96cd055103e6a46803d843a2e3a01bceb91c9a00dc75a873d007a2a9c3ac875d005203e4726403d9c9a309c01b8eb502023ae439e8029000602f41348a571c2e1d643ae91e100524e8472640379d7200a46138e4d000611ec24b8eb30c6600f401b8eb70e760854b9e9816806f393475c80371d7603e6a46821d1bc6032e7cd82871c2d00f600184971d6618cc0148c271c9a11ec1348e170d3e00f475b873b11d6605a01ec02904d2385c00180bd1c9a309c01b8ebb0c861d3c01e8a57019608041698b4f1ede3a2c1bd8a4c819700a47268a45043a4e7201ece4d0052309c07b93a1196100de24b8eb30c6611ecbda89431eb60a4cc0b8de31d6e197c10e948d04d2385c14593228053309c726800308f62f6c5ef8db30052083c01b803d18e635d47ff80fb1d6602c4206864710ea228c879938127c63adc31c8ebd01f2032c75d86a30376208c0db8e17050e378c8b281c116ea3e441ae8f38836f2f6c92286031c55032e14680cb1c2d03e617b840d1c9a00f4abb827b0de6032c75d86590dbe1d94bcd8fb50fd63a2a065c2991e9232c201ece4d1b66083c014847b09363acc31d8035082e092c44188ef10e239249c34037984e39346d9820f0052000c23d8eb904b636f44528877006e5ebc6394037800611ec7268eb91b6618d412d8c270052083c6de88a710c600dc75a873d0d9a1a6c34f8dab1c2d00de613800308f6393475c8db30c6a096c014820f1b7a22944768497082e3aca001c003006e032c726803d0c9200ec0db8eb703963ad407c873f04e2441c759844305b2079403e8a47149e295c2ad84d30eb6187452842d9807a000c01b8e4d04d64dfc70b41cb800600f401d80370c92393416c8b6903ca072c75d42d9800600f401b8e4d0196178c1359346852f07940e5c21b171d06de01e8003006e521422982771d66441c0e5803d9c9a000c01b80cb17b62f7c6d981b71d6a09c46398d75005a0a5c759840d08a6191cb4d803d1d6e15e4221862f0e7e43cc10891af114a229c75d887711ae1a8c7c493492e5a19dc65880811bc619440e092af0c4a1f34abd42979b6618ec99a42719c9a000c7548cb1006e3eb45a841b79b66393400180370196178c1388c731aea00b422b8eb70c5e4d12021ce17052e357a001cc27006e032c7268003008631cc1858eb508563adc22f82150e7e103494e85792016118c21b82d9036e0134354855a85b303ec01b8649037e032c2f1824b04d64b8c70b88bb051a0b6475d916507ce1a8c39187291abe2f240d8442b984e000c0218c73061600dc726842b023e110422797390ab5113e1858eb51c9a00dc2208faf1d761cdc001804318e619ec55396b71d651106001804318e6) (q (ReplayFast.packedGroup 6 0x288e3ff870524ea213250ccf350836294a4c7c98f162d188629784a28c1f183c31087a90665280eb309146896f2b8c96d922b096e25a456b884d2c222b524f0cb1513bb54f453c498f957a3cd458c49719492297452183d11495254658d8945aa7a29f2487cb19079629ea22fc5c10c8e25144b9866d121e48c422f4945a59a191a4a1c8052d5924e628a8f54926f491c56a4935a58a5a921abc35723c9241e4268705120d24ce5378ad515c63f9c36191ff0ffe2b5c76a8907a53625a2478c7b9236923be5888abb15d6541c58048ada7862bb2452c8ad11da2292475c8eb158923b647690bf2bbe292a476c8db200e23749e18aed158a58b4475d8d915cd235e6678a7091770ebc6a948ad915a22941f3802d114e236c80394fb278629c2456c7d1114a381c0af83db03d6085c453c3e7005a461a10bc8dd115a236c80388a127862bb4527962d042e2b9c5448f3d1f420dbc188910c914b2c4457588a3a23629e42ba88a5159a1ee41d6888b1dfa04d445148a58fa2057c1ed88a11146618caf648a38eda1de47d08b0091430c6c18783648bef0b3416b8a4687730ee42fb8e3714fe21de9658af08bef0ee42fb8af109ab3f9c57e84d50d864c049e182c112e117de71b83b9962a0ee453c83bf877e1ffc2a043b9962a1ffc57583e71fce17dc56694bf0772260c47183eb15ee2c541ef872504421c3c1be8e8c8bef3f9c57b8469034e2c542bf85db0f92057c5ec870f22a225fc4808f3f0a16166c2fb8567019a5c82438caad0df6031cc1047cd87ce520c3e68a4f14964f0c80388708f9b0b5cb17973f11b61f34562487385ae30a4426487192f6236ca5f95df14b921ae3619007207a21aa437ca6505962d9a436cd35217d21ae47a900723cd1e1e1df8786909b1b0c8ff47cd8d86401c8ff478782e216247ea4751963220147198b10853f054c1d682dd1e020cf41c98543053e47a235dd0fb15a5027e87d8af080d311a416b83f311ba427c48d88db11ea138c4f089dd0aea1ee49ba918325ee4764a618027160a19bc33887710a3e01a42df81370912121c04f86ba8da70ecc7e846cfa1f62c5234dc6a705ae0fcc46e90fb213e246c560869b160d1a9e87d8a5c8d371dfc34d4463885a150c4a884628d3704ec9ee467b95c21ffc323896918c229ba33bd3ad23464f1a2a0c17530ae1504baf90e72c8118ee31d8a588cd7175c3df926f297d199e6578a748cbf170c57346519636406c53e46478b8256ea31dca7b2a22236478b463794ba296c6578a528c6b2c643878af88c5f17043bc856d1469187612592451105180e3e896708c032f2c333805917722f1c1ba98288bff181c30886fc883300ac20c459d82125e8a2adc7c519f514868c0876b1e05141601d81e689cf0564a7a44c7881e10447cb44af9fc61fc223bc03b08ed1266263884d08764bf201bc0370cd5125e3c48f80892b1914bdf4295852a522a240c11903350a5632f8bb900c60a5223bc581036d113e003987a8887092c12244418d9e1804369443780825b2c0a19528885716d404b8726882f213cb9590e086bb00ecaa5430b8b4262fa16cd3272ac50b462cf87868553167c93d42978b424aca14ac0611b1d0a4eba7884e84ef5d3c42942718a2a3dea135ca9503da2b42134c9e909e6053484d42238d5e3cdc29082488443588456e402d91e200b2108d773023d083e3c58fc68397072c15f82b9148907d6086875c83972a1c15d8a4c836f40c43fc41178c863dba065d4bb0fe502c63e48371206502be90c81a2815b08bc3329520800302b400080b08153094475640818aae16ac427405d9022422c97981f507b9015650c8a28809f153c2a8866b25f9010e5278ad505a22a2201ec09300b900de2a787f0806b0aec52b402d94ae0afc56e40298d9a3d7c0428257015d000e7268003006a00dc014802d0c9200ec1359245015100b69b78e16800700dc5ac8db31c9a020475b8211007a3ad401b800308f600b201ac0370052393475d803504962d6401d8649052d00d67268ebb126600f475d803500861d6c01b8eb51c9a1cdc1358aa6808700dc0148ce91c9900d601e8eb5006e3934001847b1b66010c75b8211005b00b4639849b006a3aca021ce4d008632c40278dfa8087393475d8221171d00f601b80291c9a000c24c803d0076192402a824b0ab6079410d8de3008606da02ac0370052000c24c8c73092a3acc23d84571d6e18b402a8e17010a4cb202ac029007a010c75d80370c9200ec726826b00aa02a60f28cb1043637ea021c037007a1924014803b1c9a0a3470b826b052d00f601b8003093231cc24a8eb3005e11ec6d9863b25ea00f475d8037000612646ba8c73092a3acc01780291c9a11ec7c480af1962021402a8e16807b00dc00184991aea36cc63984951d6600bc0148e4d08f6032c75b90f3114a21dc7c480af19620214021403780523934001847b1d7200dc0548eb70e76045c75a875d007a31cc12e80ff03963aec9748de3052232c452b810f1abd072e314914925c225140008877015900f672680370052072c75c8ebb022e02a43ae8e4d1d6e1cec0148037007a04245c7803b043655a208bceb9005200dc08b8c7300523d2c7264117822e39340e5d2e91bc60a1c70b82691f35045e7268ebb171e045c07cc03b00b2086c03f40a9815200a400180cb08a6) (ReplayFast.packedGroup 6 0x14cc171813522ea0ecc24487fd1f9118ee285863b246e2c0231dc04302e2142c31b863b0ca304ec02ec3b300b918ee91b8aba8c6f2054317cf1d0742031c165c18d01460b2c632450ba2ee05c225bc7c907bd12a6833836382ea1f6a156cbed17d1090e051926c82e30e940b88ae316363c7412181ad14fe4a3c43b8b14848705c45718b1b0086090c6678b14848705c4018824315a62b8c52e803121ae140c2e2837d217e2c1c54b82ad11b905c61d2817115c2293402180310afe0d8c0d68a6f096e4a3c56e436395c20d8c56184a92a4e2b72254c3631586293486b85030b8a0df47fa8ad9150e25f4156c56f05590d8e3ff85c30afe1f240af83710fea1db41888fcd06ca25a41d5902f10864544380859715ad05c61d28805203a05c40188f1d06c60dc41b3c02d1c810d8e56887cd1599090e2bf85db0f92057cc6183710fea0c441b38bd51d4d05c601885030d2202c41be948321da1ed480f405d900a3f22021c04300623c745788f1d149e2b54946917709e22bac91b8ae480870e9478e80312622010c78e8ad515e238dc57540438a0602c41be8ac515aa2bc4021973e80633c74018805d048629642928aed30aa2c5c2e18abd163227644ea8adf131e05c485681a714f5090e12184a9048601740188f1d0a16611c5278a5d149261bc52d85c30f6e3f341b1931c8a17090c02e8031016e615452e8a491e6a296a121c0310486142c292c5c92401142e018805d0a4a090c31b86670307142c8fc405d806201740c1985514b1060e02e8183097329ec88d8ade8307017401897ab14b101760188f1d0c5e01741ce839b12a261545278a4314ba291c0c193ac80bb18bc02e91f9215a142c0d6405d89722054317805d22362b8c33d8ad8897318bc25c86368c73446c53846378ca22b82317c0310c5e42b40d381a9048518be31c863707ce2b6401898550c5e297231bc639102a00c4bd58637149918e60188525073a06a49e88a5a8a4b00c4bd582438d4e2932018c031048642b415281a923f23c742928b1716322bb453d87ff0b8618e40ba88950a7e401c57c84f7115a2c42292c031048642b41fd81a90c76149435d91f88da7200c0ba86cf8a7e2bf235dc50909e2278435d895d0b862bf45e991fc8d7729cc4a08a7e8a4b00c412190ad054a06a478e85248c7742b415281a912a114965788aef12ba29c218cccc930e635ca121c319102a090c01880b71632149455e81470f5a1e1409d893b1212304c66386398352479453d452580623c741218319102a0e6c29280ef155261c406386388a4b0c64121803107362aa40d4949914f50c66018824309522c5a121c031095200c405b852504860c643d68b1b0ef2051cb3a8d08863300c40778f1d07362c6c0638aad0ef20c62292c031016e54f412185bf0f6e00c431d86bb0ef214949d981a9027629aa35dd115157d18ee1f380ef1e3a0e6c063863b0ef20c6434dc4671eed0c6678e80a3063118ee07780c714fa06340d480a30c734a3c2ecc6fb172231fa121c031048612a62e482a526a5090e78e8af12a7a3c745788f1d15ce00c40778aef14e23cd43bc81a9156635cc1cd9565064e3eac0638a9f0486412221fc50909e22d6218cc6c9190631fcab28faa806300c456f843f006203bc78e8319035a42b456c84a92a0e17641d08ab08bb303bc54e80c70146311a254ca3515e10c6621f857500623c7418c83a115622b8c56a95f10f6e2014561911502be2b642bb8515136226d457185c90bb645dcaf191272be62d648c089ff0eda122218cc03115c63c7407780c700622a741d1843f0632028c25489f918d912a656c85bf153a17248bb95e315ba23e456b443f80622b8c18c803115c22cdc8fc850909e22b744a08ad6863300c478e8ad480630c6401891770ea10c660188b191e3a2bb40778b1710e62c4431d8b19100a2d440af83b30afa435c2cd8b1907da407c46c87b5205e46b431a884280633c742ec8031074603bc18c90ad035a0c642bb92e723f214542e485750bb645dc89395e30d9e0b5caef88dd1236427c8c186bb02be57cc87d89e5230212243b687dd27ba1ed409a8f3d087e0e52244c5150b92176c7388fa11062002c36e93be863303bc34d91770d9d049e87d8ac080633c7404f88150742063405182cb01de031c1f98c6d11b60c7418d8305063223d46418c3d18ce314431c84a90062049c2df84890b9245dcaf186cf0da62bf22eccf1d013e2d142ec91f90b8a13443c390d70d9d1e1e4358e888bb32d142ba80ef19be2c1c3bc8a5f2c5a200c033897508be238c28488a681d717640aa87b901d64a62333c66715b229d455b8b07137a27043c346678b821de402e815124d22b046578ab080bb29bc3338a7e809f01740274b8f8f8a15fcae7831d0ff103fe63b8ec301fe39425c1c9f91f952dd65248a4b2be229725b7cad327ae542c5364b69b15221849618e0696cf2f24c5488611c0e34c49f24b599daa2b7259bcb3715bd263e4c78b0296a340745674b45962e43ec58d4a378ce6562a32fc5c10cbd23e6234870511f1137651b8c1909b92cf6402839890df0b344374a5f8aea58b4c8289730a8e297a59bcae30ffe2b643238969205e2f6490b4a658aee418a530c72b114d24ce5378e4b1265137626e8fe8947729bc9088ac2947305d4bf54a35aa7a2cda514c1750a7d))) (q (ReplayFast.packedGroup 6 0x2982285c24714961ee4c828a6514a5118e07f803108c6435c451446380623c7447695df0fa2057c70383db042f07ac10b424780623d040a68e07070662a443081c10cca017c5da8f6b101e3c140e88f2080d300c453e8b170bf22b84034859f0b8a17bc2f88383160a2b4428983ad02a61ee4570857507da237448d909f22ba530c336806729fe118c57d85d50a9101a686b80310bf22b8452d80ff162615f4af18b6915f601a456840ff81fe00c478e89b71372091c2bf8f3b171e484cb34859f0cda0d5c26883ab254a2bac380850b27a21572285cf1d006203fc1238b8f0cda26dc4dc857f06ae2bac2858a712cd20eac7f88aef1e7616dc1cd9841153e1db40ba8c908abb293c56a82d72a19142e79d859f254a1c04b3483ab242613442fc8ad505825432123c24701fe4f32123cf1d01fe2bb457780310a1629c488d8ad507362a7c8568ae70ef20e6c8568f1d1ae655947d582468a1742b45738a312c8e2b1207fcf1d01fe069c0d5863915a91356193825489130dc43894357a33e3fac18e8305210903fe0188f1d01fe17e41cd839d149e2bbc5389499153d05c60378c1681ff03fc78e8b3a81ff00c478e80ff171e2e0c5738a71136e26e45278ad52d921a5c2b7838315122b146dd988081ff00c478e80ff15ce3c344fc8a7115ce49f45768a4f15aa2b1445e83ad15d658bc47588dc81ff3c7453880311e3a2bb45278ad50ada15f407f8aef0b9220249309177074246c4af184d115d62a7c4378ac515ca577c72288df0eda253441886b7208103fe78e8aed0ada00c43bc880314be019c452850908bd010e361881e8063010c26a80ff14fe05d41ab8b1b100600c478e8af10b8661542fe86cf14b900c6021803101fe0d5c58d81ab14ba135453f815102e22b0420d80b723f23c7457885c309e21b4a20dd3652502122456941718062010c1fd850301fe010c1ab8b1b1e3a2bc41cd8aad0d9206ac52e817116290d5e021925b006105c602182a501de00c41f38f1d073605c406386fb18c6119a121c0c70df655f40c640ff81fe142c02198550062090c9098ff10bfa13441ab8a5114b6288c52b43578062090c90984d10bfa3fc407f850b09aa0d5c3ff841b109a25a460998cf23ca29ca20dc03109aa142c07f82431fe217f490984d11e7616dc1ab87ff0c750d5e53e8b1315f605441ab424381fe142c021985509aa00c41fd83f70c5e090caf185970aba106c5218a570d860f2c763441b8062142c02183fb0486578c2cb855d09e218bc07f841b09c647122aec4950b8d106e02180310486578c2e280b70afe10d4c2a8f1f1e3a13c49fd82a501fe142c26a8a7902a2157402184d514f20fdc15283e71e3a0e6c37d8b9108ce0f2c62c42438c5e1ffc07f850b008661541218a51120e295a121c62f0ffe03fc2e184d504861984426841b12d248ac53946618a16135431d42438c5e1ffc07f85c300860a94285985509aa0f9c78e80b704860e6c31d884d1e6a25a49158a6a8c7729e45148af68487031c37d824308cd18be02183fb054a03fc285985509aa29f45898a5b02a2138c3178afb2bc613c42e280b70c76051c55f813b19e118ee02182a51626135453e83f71e3a0e6c37d8b6b07963b02317c4e306af11a43828175120903fe2858f1d15d603fc2fe835715c903fe01880430a163c7457584d530aa293c538857f07ee0d5c5728f1f086a13c49fd83cb01fd0d5e78e84d506ae29c2285c04300624a3c1fd850289ab010cc2a80310086135431781a91e76168481f8ad3215a02dc28593651581142e018804309aa142c317857f14ba18ec58a86c32fba06a478e839b10e118ee0d4928e8c5f15fcbee8b1a8a17135478e8af089ab1354c2a804289ab142c26a8043035200c42bf97dd30724a3c278862f1492296c5288a1914ad18be40284d5008600c40d490ad251e02dc2bf97dd1a8a0b0c589990b1575157658992ff1575142e26a8043035200c479d85a1207e16dc85680b70afe5f7478e8aef158a2acc3c2890a89ab3c740188043073615fcbee81a9251e0ee20b8c79f23f227e4a5e844b0fe5010e021852502e112ae2e485db17c631dc728825d049e3b1c7ba8e1a82e3010c0b88b1b09562c5478e8af115c613549658a7e895700c40218171163662bc59f8a7f160e054497f8ac10162142a0b8c1710062010c57084ab15ba24cc78e8936895762bc59f8a6f15b205442558ac326ca2ac4285c57f315e2cfc2878f1d0a061a441be90ed0ac2116c9e9969b2c0512ae05892ff15610ee637d8b911add05c60188043074a142c78e8171077212aa285c17100620e940588805203a446c53644ab9626198453e4171af56010e0218ae3006205c42858b150c5e2b4c0a98a5d05ae12ac1f98ac1087e23642ae91568c5f29742bf90b3087e3a1c244c06f30c22a5a21fc1350a6659d2021c489149a00c40b8928d008620143178ab12be22b0c31b84d109e210fcc308ad7150e5fdc03797268c6f04d429988c08c5f010c0b8850b0912293456e88151e3a0e84063818d01460b3c63244898a161224beb8a568913122401881710a164a342e488150afe12ac1d1862f0c6e646c74987970a6604d4b2a844b0fe21f1c3e487c329063c0c95e8fc88c6f13c4579462f8ca25f5c55d44ab82e22054317804289133c7401881710956010c31b863b0f2e) (q (ReplayFast.packedGroup 6 0x60c0b883dd166212aa0b8c031073a0e8440a818d101217247d4802d02e200c440494fd1f5220540c68f1d25221924129418381e20e8478e80c700d206041ce9297102a06340188f4103060f7459880e91712482461b94470e9a370c6504183874200c43e88fa9039503c60348181006203c412181ab030615fc3e28b8f064a0f7442888550b3e204432c93cb0be90c9678e857f006213fc5c18b8f00d203fc1b898db25161e34188832506ae26d44d88363260a13e496a8d3309310d5e2e1928b0eda636c3e2857f0bb64804c30867f0b36167c6f68295254a21440a7822307560d5c3618e231bd21ef414e818886af273c4e98b01100605d496a8a2b15ed0c964ef89e315c22c4c0a8817507624d5457d92d50b2d060e12181ab01e2060c034965f01fe0b2c2e18add19361b0c4018599103d0b2e88d806884ef5784b5d4265a88e09da121c0f100d206040188f1d04ca0f9c1cd83f7018e1bec121857d2bc63c7c2cb843509e21c6c2cf85c52a02532ca1280e529b62144233956921c2076412a424381fe3c74078839b0486170c5c886fb018e0fdc034818105960d5c2e283251e1a3a047328ec72dba0e441c78a470a7e2a821abc5c307ce02dc23385132afa47f452842cb8b86295c401863a8487296c1218b1281e303c40d58031091201a40c08b3f0a1e00c47a080ff1e3a0e9c48e82cb06c60d5c5818af9100612a21b1cad715b2414c401836286af3c7401880691e82060459f9201074e143c48e82cb0b3e053407f845f07ba2cc44298a3d06ae183a22fd2010b6e167c2cd857d00623d040a6806901fe3c742ed87d12dee53f442883ab06ae183cae2925705ce1db46f6814f0f7a40121abc31d060a0fb4b5388db08fa26fa165c14d0302277c57d8ae1147a05d41e380d707ba5794b7b963c84cb01a40c081ac81e300c42448069030206b486b859f006222f4284857d1e8205341fd83f70c1e214451e85610d0e2d02034c03100d203c42e485fb04ca143c27c8fdf0a9620241d085db24c6512440a818d1e3a575c5f2426580d203c47ef854b006220241d085db0b92498ca248f1d102a61ac0c641cb902a0e840c6803110121724ac6817189aa20c2078c06927a23c740b8857f006201a49098b8f0f8a3cec2cf884f0e9e13fc38085b701fe072c53e8a7914861b0c90984d10cda17f422b869714e6299c23482d5302a25244a588fd11ea4fa424580f117e9072e9098031171e1f1479d859f109e1d3c2fc802d1a8905c603493d102e201a407f81cb14fa29e452185fd2525072e07f80310bf2072c5708a4d15ba376c10bc5fd15ad072e0188a3101fe085c0e542479ace12146b742179e3a085c4768b10842f00c42fc8217074d072e5188a5b15a22c4c1d682d707d6236447e85fd27062bea0b8c069251d01b669082871a8901a6034852500d2069c4c88993035629bc0188f1d14fa01b42bf8b8f06ae142a036c069034e29f40d58a6f1e3a29ec28580690356069c2ba8a7d167e143c53a87791006297c033845e80d300c478e80690b9220241d0806d171e4a9c3cc8faf106101b6034839d035a20541d0818d073a172407f82f700623c748d881cb15be26cc5268ac321ae2b740b88ad900da021eaf18ad680db16fc28986c7059e138c0a980a30aea175423495352b8e23cc47b88fb11ea244c84f88b1129612c4a6194393102098c132874300da04dc04341cb806246c440a83a1031a3c7406380ff22ee05c40e5898514b2294c5258a570aea1ee41d685bf02a617dc36394cd0fba222c97b88d911b623743be87710a3e19bc47a909f298615f4205926109a2121a0e5c0ff102a0e841654171901217242ed85150aee625c60692910df248240c78f6680d300c4034824702e229bc4c989910ec505c60188b8f0afe03fc78e85f915c226d44d88a4d06ae13fc56e84e30d8605c40168e5682e3293434b8457150e072c0b84247806201a45c7866d0afe03fc1238a7d13262644521835714f2138c261424780622e0c5c780ff048e118c2608549149621b452b454987ce19b43e2857f0ada166c2cf8851254a0eac0c88701005a152433683ef11be25346a1855d09ae46b457b4549959a138c2a4456d8cda15fc2fa84d10a9215fc2fa84d10abb19b42618b01217e15bc46e909f31021a5c5484549959a130e16b8ed2898300c4244c691171d118e2bf803131de381c0e08488848f00c45c18b8f0afe296c4ef89e3160a0d5c2b78b1305ae122456883ad07d2237434b909f31022a52034c0ff00623c740348463048e29bc521839b018e29a405185d91e8219dc539424781fe00c42fc83a715be091c56187b909821714c828ad8898317e45618adf0f72435c56e93c30afa64144b7918315b1091e01885f9149a03fc3e8815f1c0e0e0c1ed98a910c2091cb3d881106ca4b0c56e84c10622130c2718c9b1db9118e03483e7074e118c0d6450b91ae29e2231c0ff00623c7410b8a5908c62b3c0a983ad11da2c447a090d715f21714581856f057e034c1f488d911ba23f484f95d902d662042168067258e2a4a231c80301fe170c12388bb1621085e10b859f0b8a00c41c183e70aea2f741f688d911b6237446190071236427c23187b911e24574a61933303d619b4033832303da2a32231d62d1591085e0188f1d08c6142c52b88ed0fa2057c70383db042e) (ReplayFast.packedGroup 6 0x53acc54838310c24ffca4f859f2ab609fa149c03114ed085ebf188d90b12161c5104207a88e5fe42b2829283ff16f4a2984d91459077e1258051074d03fe0c0984a81e3348c496948f172a096202fc5bd2406514a028c39b00be2aac554839b00622a940288aa72c9629a440185bd1fda1de405b80f107f6085a078c39b133a266c1ec8a3d00622a948488a9b10c25aec07f80cd0e021c6454f8fb9154101c63b68779085202da028c39b00622a942b98ca7153e200c7f6877900a1017e1cd807100be277c4f18a7d07b203c451e860703be51040d28d6105ae001c1bc937d15a207fc8548a9483bf296c53e83d907360cf2078c3d9073603c40d2937d289503c65898a5b059e494c720405f80e20a7c0788a7b13b6275c1ec8a3d0c0e017ca2081a51ac2001c16b837903fe2b3c68e8a9280bf0f641cd82650472017c5188d2b07822b3a02fca59056a08e41cd83d904ca276c4eb8a3d07f637cc1e08acf24fa381c43098a9061a017c38c8f0504aa3154371987081e30a7c03881df01e25874490900710064eb432380b706c6069410b40f1ac3a2484803839b10064eb432380b7040e290c4c48987149e0f6451e80f104ca4ec41fd80ff1495081e05b839b06c60f6419e41df8062271c14f89cb00e229dc1ec8a3d07360e3c0d294411ac2085c0ef831d26fa02dc3bc8206871f00c40388a7707b20e6c52a833d84ca08e47d1429f80e200c414f89d713b62c4453d8b0b28a615cc2de8973194e41c45768ef50bce296426c944108422be214fc80300e20a7c19e421787b2085c2024363865229c214fc5bd1fda0a7c3bc86c90d8a0d5e05b832915d50cf60188a770062272c4e3839b067a29540d2944100120904a25433d80622c24362839b059e399437d8329016e28fc3bc8e68864b0f1cbf3407186364b7c0188b0d2a2a3bec5778051865202da013ce2d298a530cb3389130cde009c028886900e10c6e0ba941d20a50b5e1eb836d08090b2e0708d7f0ac6068214fd6d72c39062e6938507031503fe2e580fe842f4a149ea965c831724b40c541cb8d4649520b8cd7713f903fe21387a720e614dc187956e81e3172c51e87a7084e14dc18d8d58810f0e6cb5d8e1124f901a612583a68087321465482f9192900c60189855006214940b8403180d200c40688f1d01fe021c07885f92ace072c10b8a4f14b629645248a431496170c2bf87c52ac64a940ba83c305ba200c1fb83f5072e484c94587f9119a1db43a789690086295a10bc03101fe021c07881cb00d20344ab385f9042e0a7c2bf87c52ac64a941fb83f5215a636c94587f90f623fbc30c85fd0e450a7e55e8243962e29ec80a8ace842f00c407f808701e2072c03480d12ace17e410b857f0f8a558c95283f707ea484c3a787f8842f2c5c53d8acf1b16200c067980081e3021c03480311e3a05c407882172fb2296210bcf1d006201a4043817101e2085cbec8ade842f3c740188069010e05c407891772fb229ec1218b1081e346c410b8a59149a29240788a4b0e3a0eb40a98a53005a04ec2b7913f07d1085e8d885c901a245dc10b82cb064a0a7c56f8add0afe1f14952871d0c6e138c0a9870115b200b42df856f24d222340b4429f864a46c42e480d1053e558c952871d251a0eac38084d1005a0fa446c88dd118623f484f84f11dfe151c29d854323d24cac579429f9622138c16b83ad07d2236446188cd11fa578c14f8af8864b17240688abd15622aec95284e305ae0eb438083e911b2578c47e955515690b2e5598ad515d62bb416b83ad0e3a054c1f48ae711ba04ec2b7935c842f46c42e48ac3158a2b3c566956305ae0eac1f488d911fa578c192417180d20e92043c0ff00d200c406880870bf2559c0e5817114b6292452190e91495072e40a839f031905c6034803101a2021cab385f91e3a072c0b882170f720b2cacd8a7d0b86517a165cf1d006201a42fc80d12ace085c0e58abb14d62e2c55f421783961f5c5688aaf159a1dec36182c31cca556473441719e3a01a401880870bf20344ab381cb1e8203a4165821702e22e2465f41719e8217e43eb8a7d14e61dec26b80d302e1085e5358abf042e2ad2165c0d10bf23d04ab38ad114da2b1c10bc5c302ea200c29f41cb95662bbc53890e91589021e0438a4d0596446c521408780d20e942e4803101a23c748bb81cb15aa2b7455884e3042e29bc0ba93b515861f446bc8086842f2ac48d88ac30b922f749bb88c910ca578c9c18ad683973c740188069074a45dc2e4821705964a5c268835706c60d9c19e95e303950cf616b83f311b223f446688c3067a0ec4907433d88d229b41d682dd21920cf41c98545053a12d21b3d14d14f10d8e55d8a6b155e0b5c8304357a52e13442e480d121fe53f401683ab0e020fa446c8c132752578c8de8a72864b2b349c18ac6859701a41d28031236245dc3eb838506cd085e5598aeb042e29c4121c1750775085e8d88ac52bbe0eb4ad941cb94e62ad49da8ac682e3142445e87ad196d03fe0349287049601a41d140f19e8205344c397d114b101a607893cd01e24f4478e817100d20e6c07883b880d305c4078806901fe0b2c56e8ae102ea42b456c85bf0a26245410b417180623d04078806903022e24b1440f181e21724900817083070acca7d417181e20e8440a818d073a01a40c08f1d018e)))) (q (q (ReplayFast.packedGroup 6 0x6eec198a6c82e701441f383a700a205cc0dd8a5b0ae60ec20ddc03107ce06d451883e717ba16f42b997cd2fc60afc525417383be01440dd89df13c615cc1d7826507b60dc43ba927d16260b6c160907502e65f8a132c05103760ebc0ef87c507ce2b44132842904ef0df481942658ae62c4c4459039107e04d4582908115dd06ee0ef805103760dc493e831104ca317c1b142658b7a0f9c13283af0ae65f8c160822084cb0dc493e830d05ca0b6c1ed981b100616f4abc83af0ae6582cbf1891f12420b04466900713a60e4c40e94eb28e106ee02885bd03be0f9c5ee826518be09dc4d481bb0ae63c9c5424277af9a01420ddc37d2506467c3b681ba84cb16f42b997cd28ce5f8a0efc05103be0a7c58b89d713b62aa42b9960b123e24acbe68c1311c62b3c8338a7b20ea109c58841bb8ad2413a043c1c316ae259a028c087060a01441bd81bb04ca212c14a836307ae0c4413b4295860a01440dd82650736021c14a805107362fc41bd82d9152a08e41588dee85b3212c1bd839b17e20b648e483f70472349a16cc31b13210a565558465093109961cd8bf106f63f2c3e293cf07b235842d997bd0e3205348e481bf300a2fecb1a81a308ce154c12a874b255906ee182805106f63f2c05b839b010e177c13283d705b25aecab384a9037619642d585af10223ea413b8723061e0c4418691331b72153c14a93e50c82132418c8be5006206bc08c825484cb117c182808704ca00c458680311612200c028837b1f9602dc2e08031295a0e6c24c86c5059211f43b6881f159612c44b4447d873601441bd84990fe611f40dd8e3a88fb01441bd839b2f7a4a945e78489102241da132c30500a20dec7e587c507364f3c1ec881104ca1354233847d064e48cc61d447d8b0244ca22fc30500a20dec7e580b70736021c2ef845f07ae0b64b5d9567095219642d585af102209dc391830f062244cc6dc854f052a4f9432084c909a20c642dc856b0bce247c609848b09ae253c53c431988ce0c6222fc45f060a01441bd8fcb016e0e6c23e445f860a01441bd8fcb010e13540d280b70b72117c5688a9514b65c2458944d587b2101222fc305073601443e293cf2e9e203c1ec837b1f9602dc26a84d72cfa1a2c22f44d79ffa514a26ac46726e60bd4a26430580620c1456d44b58b7a36fa1b1cf7f1b890c165708363060a021c254ce0731524f94430431dad920c74c4644298d2243b2182c305096a59f418ec31d0ab5108652684d921762b5a182c305010e522c5619445150d0c1625a8087060a0c743f78421136226d48a14421a9162b0c56e8a8707770af46db4087806210a43e8836f077601441eb981b10a2203c40882d9253e021c4e542d987ae1f4416c87f9062255ba043c4290fa20eec1eb805110a22044407836f30363dfcbde839b0d021a4c0dd929f0e46003c043859f016e00c4210876d0952278a210c021001e051420680b71b7208742028c0f035e119cb6e917f1b21021e1cd836f1462218489b808708cd0eee21083ba864b05d4192404f86de4a0cc5392ad0f1a1e7442590d1009d130e48f8c130983414c53744b5853e2b7a027c04f254912ae6bf872289130fdcbd3445f93a6273c9824429806210a42448051161a12ac22f876d06f23f2c05b85c1073600c48258969159612c455244ab80620e6c1ec87c5279e2b2c2558aa488bf0de47e580b707364a0c19987f31fba1a04346845f00622b2c2e08031093212c44b496d5161112c64668a77079a05d4bf3449980622a92244c03115b610a6210837900a23f2c05b84890eda10a424c8a7d23322b4224cc3791f96400405b442988420144244876d06f23f2c05b87c508524f3c1ec87fd093212a456884abae9e4ec2254c7fd17f9126605b85b90ad636fc5554489884201441bc8fcb016e10a494187f31fba0ccc340868d08be11f623e85b92812247c60984890917414c53e44898b725024490900728a629e43258acc88fb2aac232ca9b08c7192c534445f816e1f149e783d90b66422c0d18021001e1034a128f83028a2d7460744298736108614f8ae115be1f142b9837d0b7a582c490833da00e412c3b68f9c85af1e7c7ce429f8fae014414f842105ae10a43e885df00622c3454782b9075e446c1f58a7711b6057c70390072c5a2bfc28a833c885300c45658a8f17ba450216bc42105ae0dbc14f8031075e446c53b83db1d1d0b5e018829f0fae077c552842100620a7c3eb805115962f7487882d711b90c8e2bc8322884f381c5b398a910c22f24b5e93ff204510863eb8051053e0eee0188ada85af054c3dc891b213e4294a6294c3068a19b403382d6864701f4a17869508ca0c8a1d8c3af057e5f8c2dc85bb07762c1214fc3b1053e0ebc2b883ed2072238458290710bd216ec1ddc32915dd0ec614f87d700a22b8214fd61d1256238c878829e872341d44e9438f97ba0fb214fc7d700a20a7c1b1d64b14dd0a7e3eb8051053e29340ef8a9d006206d41b18a3115850d8eb0e8923213e246c48f88c307825314a61988311e219b40338a8705af07ac191429f8fae01440ef8a9d10063fb464d85152c3a248c84f891b123e230c4da89b10bbe0b5c56183db02be381c3e888a1053e0cf62bc8ea685af0f04a6294c311e219b403381eb041a0c8c543429f8fa20f6c0e8836f1eca330c93e82e505ce) (q (ReplayFast.packedGroup 6 0x2a9402f839b034a02b401e803116161edc11c910f2fd625ec0b79007207e4eb45748363031502b607a80ad0ffe00f43eb805f0e5600c456d89c5139229540da83bd057e470478b870d0e16236481783a7221e1eec30b8a8f0d26074469e8f0b1a1903d607a80ad0ffe00f40188adb203a2b2a0b8c1c102e103d6056803d01ea097e018965714ed03d60568031007a272c4e38adb0ffe017c1d980f50eda1e7c57f961b12d240bc42191510e022bd4aa480e10e2e11d482a40f586e2017c3e487f6815b00f402f803107360dec07a8a55095a097c1938031154a0ad45528239064a2a3c3499521015a1d543ad892d0bfe13b46fa870f15e9097e1bd829281eb00f401880f514ee00c41cd831b154903d602f80311396271c1cd8aa506f6069414f823904be1e343ce8327064a2a3c3499521015a184407a9876864b0ac46c68def125a368a12fcaa504722b2c1bd92830fe63f7412f8a8e84cb3fcc537403d807a15cc2d3403d864a00f413243258b7a4b0401e8325009e2b7c5ec8916864b16f4960803d0ae6582c48f902f1fea2b0c058805e811f02e4192403d807a0e6c0278aad2326109c1fd805f007a0f9c1cd846715520e6c7bf808e884f00f41cd804f084e2ab42de8ff314d1109e01e839b009e2ab402f803d084e0e6c8c98aa8884f0a7c1bd839b080a0eac21380b7011f1e7c2bd92830fe638e40474427873615ac9dd8a9a876307e441b425984962dcc0b6825884a7092c11f892d2dba52bca27423f84a6312c8ed40f58a0e1d643ad867916b500f607a804f007a0c6c53f4199a6fa34aa01ec03d00d101c61258d23125a30fa01ec07101ea200c2de804f0ae6582c4909007103a066401e83f714ba0ad43268e50807b16f440185732c162484803881d049608fc01983b1007a523cbdc8a5c8333092c0d2823f00660ec40cc94471e32209c647425fa9165fe4506407180d203d42b983d506da606c0af824b100616f402f804f2c1612d4490876d200e4eb440e823f034a097c52e89e715e22c6411c82b500e237dca1282410022259a210d5532c9e2bc207ac24b01ea0e9a1d8c24b18150e664b4930d12e50c9628698e681eb017c07a8573064a582c48f902f1fea0c74567436384960bdc09e83f51e624df45ae9690864b15cc401837b096a1db4149c6910fe508fe125823e81eb017c14985bd01ea3fcc1fb88030ae60f2418e84b51ca229ec3b682b12506299a149c05f01ea06940af83f7100616f42b9960b096a24843b690072e26097c18e977914b1097e1b6824b2fea4a0c3f98db9061a2ee4008844f0482312412f40f581ea02c42de8ff3063a29ea07ac3d50496313a02fc03100be2c3407a8031009e017c58740f580be03d4192804f052600c45c383e303750c9602f832500622c221abcb2512ba2db2192c39b01ea017c0188a77154a451c467832481eb03d402f803115b638dc58440f580be00c407a8b08853f0decc7840f58736017c0188aa500be00c414f80f514a90a7e362839b034a35bc496944a81eb0b3c36290190e0e08e41e4897b12fe22bc45a894d04c60abc07a882080bf013c02f8b1b00be2c4c02f829f100a38cc570433d8f6e28e214fc05f053e2c4a18ec7b707925fac2c48918853f017c0278b1b00be0e6c14f8aaa861f3bec48f902f1fea2b4214fc2b707925f9211fd7f90065017e14f805f047e16f49608adc80bf017c11f829f07360c3c18e919316e10c7602f823f053e0c3c3ff85732c1612d44909007275a2c443bc835686330694266430f8ffe3dfc05b856b096a1db416bc5811fc10a7e11f82778ae645a4b05423f809e2c5402f804f047e09dc7bf8927160d09de58c8571194e2bc4827877906522c1a132c04f15c508fe0278ae3073615ccb058921200e514c556405f80be099402f804f047e200c1d985bd0ae6582cbf185eb124240bc8039909108508febe68ad283ff06d46a2405f8b7a08fc13b805f03fe0a567f98a7883ff017c1cd85bd03fe3fcc53641ff9fea25ec8039453318d017e02f82791599017e1cd8279153615cc65381ff00be2b1456390bb149509de027827714fe192c5694277809e2c541cd804f155a15cc653805f03fe2bc452e90bb15f908fe027823f14762e043258b38847f013c56e8ae329062b0c950897b1302401c83893c315aa0ca456c926709ca10820ddc1b11ac501463398bbe809f013c0288031161901ae2c48587143d01460278051006201ac88d8a7680d7014414a806b07ce1f140dd84290f8a09da035c06b009e01440188b0918ea29da09bc37d0f3a4c1a035c295009e01440188b0910060a7c54782d32bf6236446d88dd11862334803909f27862ba41948aff0b82586c40e87730f021ae41d7806b15960f6c1b88e3480d715bc01889c9138a054c445816b026e04e403581ed068a1f04002823f02f20e6214fc0310f8a0ebc14f8aff0b820df41f6833d11b50a7e1be87c505ad0a56027829f00622c2a0efc76d225906ee1b8927d09520c449414173a2462a02027c1df052a05cc02883e7006206c40dd89df13c60c3c1b8804f06c6467c54a83270fd23542187c05103be05cc14a81bb13c6277c1f387c5063a57ba0ddc1bb10960d8c182c76d0ae6413a027c693009d06eebe681ba85b360ac536429580a205cc14a8a7d18ea2c4a14ad7db306629e2132d7cd1599) (ReplayFast.packedGroup 6 0xb341948aff01ea15bc077803115b62a940788b0f04720ebc16689c9138a46c4565815307d2236446e88b3213e4dd40b5805321762bd2029c70905560abc02981ed01aa216a07ad4fb14ed03c61668a6280e30f2459e406b90561b8436a8162809f08e40cc8be525920f7a013c011073a009c027806b00e22f741d080f101ea15c4404838f11b22384466907103f647bc2f487a50b9a160c26885890b0e16ecb3590b11ba20e5c4db82db02c503d65548acf0ae60eb41f688d911c22334838823c81e30044035804f004e0e84c048b9d042e5e3c2b985e91256238c0b94071802201ac01383a1073a00c48d88fa9036234dc88d823914d101ae013806b01ea01c481b8571004e00441d085e90b0e5f24b47407180d601c4013801107420acc554406b80e2009c00883a101ea0fcc46c88cd02fe2aa42b9806b2fc501c6008839d004e094c0279809074201c407882c5155a1f7c54d40f1952e1f7c5424071902a01c446c80f1205e1474299991b026a45d411991cb1fea26a2129c011009e42cc2b48f7f163e5e3c2f4892b11c6602401383a102e757440b9423d80d617a207ac3af004d03c646c88e1205e41c477d8b071fea2b22038c3ef07662ab4ade8a96809f00441ce802700e22f741d080f1009e0fbc46c88cd11c241c40fd821701ea15c4bf185bb0b9a2374194857923062b1210bc01107420e7429991751f9507ee77d8aa300d65022038c03100220e7403881b100220e8401380f11a8901c6038804e81eb2aa4588857320ea0ebc10b404f80220e8401380f1075e0fbc46c804f205e05fc07a8533026a3dfc1d783ef11b240bc0fd823395a615cc68c41fb900a3fd4735417f875e0fbc46c88cd0ae25a04bf1806b155903d65889019163103c615982c1154d013e46c88e1205e41c477d8cdb1601009e008839d004e00c40da804f01e203d45378573149a26c43c8922515a903d6008839d13620e8454e8791040e61aa078c011073a2b8c1d08a9d02fe013c008839d0062009c0da83a13012293454e8a87058e12fc078404f80220e740138a4d15ba13940278ae301ea29bc0fd8adf098647ba0fdc15100220e740ba880907422a740138a4d059e13943cc87c523a24a9c1d58701290e45f444c8ad9129a17342bd919081eb00441ce804f15c60e840138031036a12fc1038d36809f00441ce8add004e24c4526402780220e742b9802715aa013c07a8f1115ae554c48f8c13098200441ce8573004e2b5402780f51e222b5caa98923213e247c461880923622f745618153030a2b7c3dc94c3068a019c0f581ed150e386434a882f046506160088799225903d6008839d004e2b542dd8ae304ca00441ce8ae307422a740bf85e1009e00441ce83a1153a1e64c048a8701622b0ca4191bb0b020f7c2ab82b103da55fc6e7404f80220e740138ad50b7615cc0188add09be179c48f8c1301ea2b8c0278a6f290e0eac8e88184809f16ec2b98011073a2b7426f85e7124a2534491909f1236248447a891f07422a7436389af009e2b7c0388ac302a61ee4b3394c323b2531409a866f0ce2254c56c851f0ee20586205848680e346c4008404f802220241ce8add07422a743cc92a707061c0425f9447056e013c038874281eb16ec2b984df22d2179a013c011073a26c40b0879100220e74018802714de03d40c2c0ff15bd03d6008839d004e058440489b50f32474489586ed0db603d41ee4027865200441ce8add02c2061456f80ef135e26cc1d08a9d0ba62b6428985b91df6247c49089231236427c0fd8ac31226476421687710efa35fc0138ad70d7a1c0c403846d047a1a820fdc011236205820c2c01110120e841ce8799254e0e0c8959447097e013c36d837d22661fcc2a7868109550586008839d15c6058456e89b1136a0e8454e817f015b1e64056417f863a2b7a0b0cef706522b6207ac01110121e649cf83711efe0cccaf587f2815b173c835407186fa4732027cac3153a5ae45068a86807b20148f28175112a439c50f4011807a00c45868011007a013c58d401180220ef4056968d00e102b6008803d0fbe2b4402f87c906e202b43cf87f6815b00f41de90391609004601e801115c200f41cd8aab015a0f246cb8a7c815b00f41cd8aab015a0c7458b40ad80be00f42f0837b061e02dc28a879f0af64a0cabf826b1bbd004601e801100e22b8401e839b063a2aaa038c03d162d004601e801115560e6c01e8ae0802300f4570818501ea017c7bf80310ba202b4038824b06e21f240b0836906ca0b94188830d05ce4a0c3fa87f30a9615343428bb917c20044189824102fe3d9c12a40f581ea061602f80ad06e21f2401e804f030a0eac0b0836506224a0c1588b22830b08e453e880502ea2cf446990e7113625ec90e81850532323207ac05f01ea01c61fb82390496348c038832725062e5207ac05f01ea05861b8855302c23f74c0e98a5062207ec1b040f584960dc43e4836906ca0c4418682e725061fcc3428bb917c2004436b8241187502b612583710f92017c0af83a707aa5fd41b48311061a626c94187f31772113c129403d807a00c40278b0f006200f40568b0b01ea337c56d418b8dd602f4283829681eb03d401e839b00622a940188a5507920ad4bf240f5873602b401e803101ea0d5c07a80ad007a00c4585833d14ed03d61cd803d0062))) (q (ReplayFast.packedGroup 6 0x28f219dc33b0ad115ae1e08aca867700d4929426b81a250d4adc88511c62374c3da8d8b04d60cec2b885bd269a2aba2b4c0351c9915760d78d448ab72c3c58684ff1595155e497948128fe37dc73382a31945155653b8b0d15962ae48748b0a8a9f351401ac2bd0069132e26484cb08763cba2a6ca6715262a5c9038a908a972a5c5418fd9151d15265228a85152e2a445008a8e8a8f20ccbaa8284895701bc2554537952e29145338a95262a2a4a082c151020a2c6c6978b16820b14dc05b91f909a2054403782bb019e041443d887d1826427c82894c9163112ae15d80cf17e612ac645453782a24bfc29b83d3158115165248a5914ba290c25e8a5a8a8707e4a45957f0c0e1f1cb9287f08a3f30cc616851f17dd14fe52d8a4b14b2135452e4537957e2af47fc8ac08a4b2e5c54b452396261354566450f95e22c543618b1a89575edcaca405b895623945d7987d00b601fa285cb1b14fa4d84568450995a62b0426bd2211631121e260848714fe142453e4487890e2b449b08b1a890f4b4426b8aaf0b7a135c1e99703090e4f6c97f89812e1a019c05b9147158e2b3434892ea8a1329b427fd3c1079e232c95044d782aa255485b44d5a7820f3c852897d242d133658b8b1b2fe229f2261c57126e1130654b8a6726c22a1225fcad114b627cc58d44bd8aea5532258c2bb1c9912ae5e38b9289532c4426f8aec894f2b2c8908a7689330b0c06784e5191643dc69d448b89162c6453d8acf26c22c2a245c48b091229da245c48b09322b448888ad289334d849108b1a89172c3c5659025161912265368a7914fa1ee43bd978113ee134426c8a7114e615e421a89a281cb039460a44878ae605444489408864f1824308832688fb15ec928441f883a41f417085010f16107a23ac4f308c9094e00882531f4e09f2236c2bd19c911968198691164d040e3398102882b1054291445f9eae1c72227c0d30b2502fe00880be889307ec0014429838a06fc11e442780463e3c689441783421614764440ba4a639321f9c03b2c6d0fbe2b889c284f751fc497819b04f609f4379980687d71cb472c43e98bc251fc6d6957e87bb1f1c8e340e79fee1f2c2b285510b960ea486c8dd711a2050c7da943701ce504ca1084a6875315443e58fa4874f07ac47840db889202646e080db27f10e964418b2d1ae90e8ea58931a874301bc16a905c873b1db47e3404b8072012a0cac3d92ac606949b997a901a2317c6b092852ace4f3cb1a93d5070e501c3e580d90b1e436432a95230ec206521cdc6e90a0e02f41688a1c819313ec1cd856302b203221cdc0e120763cca1c9c5cf1afe1554885438f92fa5cba1c4c6eb20fa28243c987a70b5e0264868841686e3004437580bd1422141c5c24363883a28421b0c37d03a2094a050c0bd01410d7e404826286af0de44f687c713d10b9e1738b7a86ab00441bd903483bb004430481dd0dca4f9a19ed48129161d5219bc2bb1c810cbe1ec83fe841b530ca62832f041a374a199c70f08d50cc61ec81a508050cbe5d894c2865b0f646f3980f10c10ca63128327a116495435786a304f90c960f682bd1b990616491891b298a19b40c240cb8d02032a0abc15720550c6e008935686270044a67431180623ae2187c4c7284d0c3626394288613004442f42e18b023dca162c011141d0abe008910885570044a95429f8b4612f214cc0112f410a5e00896fa852700c4203420f8f86083a132c0312789098e00890cc84c30044198425380220cda11ec011065d08ce008832c842f00441d4420780220e8a0fdc0110749073e0088df0833300447b6418580224b920c1d7f506a905fe008930280bf017cb2641738022551a0b1c5bb1c1d055e9a5835e81eb083418440f18bc24b5a06ac3d71cf902b6c018da0814b00c472640a18dbe0a12027c4e50586013a035d1ab1599014e0668fdb2b39013e3a387450cda1adc11a949b050900f60088c2e804f43f4008c031004e00441d08aa5073a2b6c01e818314ed00f60188011004e013c01e8ae907422a941ce805304720284052806b14aa031c0da80a3040e3102035c031004e00441ce804f23622b2c0a98adb01422c2c3dc83a1154a0acc5ee89c713960fa446c88c306820b6c0358e18814b00c45528adb056646c45658a8f2d720e240f68dca81430614027405380220e74018802715b6014c5858575161200f457483a1154a1b1c16689c9138a0bdc1d7823907d6236446d88dd1166230c46688af12360e4c1318261014202940568acb0f723d0c0ab94c505c248fc0e740ad802200c401383a1154a08e41ce8adb075e013c4048e07205a49e2029c031004e00441d08aa5073a2c2456d82cd009e20249538383288e08e4029837d1bdd014e5658aa5305e2a3a027c0110062009c1d08aa5073a2b6c159804f161e0ecc06a9809151e02c456593c1118623643d1404f80620044013839d15b62c3c1d08aa501e22c2201ec0310022009c1ce89c700a61e440188011004e0e7402986e7074202b456d8b0f07662a940da803d009e29da056c011073a00c40138adb07422a94159805300620044013839d15b6271c4e580ad01ab2c3c1d98f151615014e008839d0062009c56d83a1154a2c2416685cf28f208e40788b0f1012014c0da8d23174a3332029c031004e2c240088031004e0e7456d83a1154a) (q (ReplayFast.packedGroup 6 0xdfc22b858d036e2c5c5858b11209e329c3b6888e836f001c0a9808d06fe0dcc22b813d0b1a1ee49fb8105036e2c34587877b21964d3406893cf12b216dc45f83a9026a0c0a0dbc15327ee0b749108b1b07b250d442441058aaa4ed424440db94b64edc52a408d95062a545478a91100615cc8278ca732161db4544907d016d001e082808d000e0e7c06d86e904ca364c406832127cd036e082808d0b92001c1bd836d08b206dc06d8b1105aa100c53d42d585aa01bc2e4837b09ba578c57c40db86da036a22cc105000e02340fc85c906f60db458c853f14fe100e0d4935283f317248f5935281b715d44f989c315990236003837b06da04141cf80db0dd2364c3b683210f4a4e8c9c780b7171a023439387590eaa134433681f9080612ac29d8acf08b22b2a29dd881213e219c491896324ce531c58544ab94b24d445254459a7ae16e49b54403961e29742e98ad283f30804bd4880923d65ae480195011b31036e1bd836d01b6100c0db845713e62b3c56581f91599115e2b9843f8aea2c2a201cb0f14ba2c6458a81f9a7ae165a0dbca5714b2014452540dba3d6153a003c105073e17fc06d8375036e016c05b8147000e3fc41fc81a9080617640fc8a49306a29aa0fcc5d9027607e4670440395a6163c53f843f07863382003c1b7000d016e28a857b0b9a1e5c29986cb25ce016a0dbc10501b60e7c10086e910661fac3f687e71bc21d54357872727ce00240db427b873e205405b991b0a2a15ec2e687970a661b2c02dc83510664364b2a8f030b4a04a41ee4007820a17fc06d837504f60e7c40a8201000e06bc2f0805b0a3a051c2b78403149227cc55744038276068c99b88871186100c7398acc88070b54672427b873e2c3c52e8ad3162a454cb848af10b721bccab580b683f317ac1e885d4800f04141cf80db080617fc1ba820107ca4de400381f901b60dd4082839f102a080402dc0b7323614542bd85cd0f2e3a4c29986cb106a20cc86c8bf91ed259540238f03101a056484d8daf00b507e628e81470c11001e0fc81f70c0e001c03081e704f5068eaf88a4a81b717fc0828201070e036c2e4854503462c644878a5914f620140a891e500de225c44e909f130605ac29d884721ae578c98c41a3820a036c2ff917704020e1c2a285c90346115c2ba953d0baa29e433987e32bc629ca22bcb150b1e29fc03784dd2bc62bf20d1ca5714ba290c2ba8a3681b708041c38105073e12ac1ea81a314b2057c2f082012336036c58841a3820a0e7c100838709560f540af85e108ae036e3748833180a378406d81a288af04142ff84ab04020e1c0af839f08ae29545848b0f00de15d433982d51cc22f3460d87e328c211648228af488af0f542ff859308ae00d42df4457962a163c037867309ca306c73084571cb5164e2c98a5c8b2f15c4339916f2dcd164e2b889c314ad12ae10081af0b2629642558a7a8b2717fc0d78201070e04141cf8403069e164c374883304023514690948904120d745fb4593835e165c53b8a550b262c3a2cbc6190f6e18bca8585d50b2e29e2317d53d1485186652e8b150b1e165a308cac1276a29fa307d2ef163117fe0828201239e47acb5c85ff0e3a051c05b860f0c1300d4304460f873e1ba42b490c32f1518261008cbd1a3604ec98f45ff84020aea2a2c0310a8915a600d800d037e070cabb80c30dd609f22a1ca7f15824054569426b94fe29acaf88a6c820b17fc13581050afe0dd41bd80310bb608042a1856907f21f64612456980624a3c2b445ff84d604142bf837506f608042fc8bc1310a0eac1fc9021016e17fc52d915b15a117fe2fb983514d617f69b28a6c8bef292c9b28a488bdf07b45694593a3ca0544aa242bbab520e1a082c26b020a17bc2fb82ba8a7f2974569815521bd0aee1b6853f0bfa0aec2c945f78bde09ac08281dd0bee17f61fc928e8bef3d040a68a3d014a0aec4c345f5878605d4984938d0eda1de409a8fa1016d164e72883c90b2517be01a85ee8be3506c72845ef814a09aa2f5ca4b05aa2b322ecc3cb078a29b22c9c2010b262b4a082c10504d5175652182d514f114f61e293f70a7a4dc22c7ca5d05aa2c52082c0310b1e56a4082854587aa403a082c545020a29f45358a7b14fe15d4c1145938782164a2e9c5b925b917469eb93b68b8f2c6c56895f1157d17065578ac10adb15cc44944b18ae64284c41426b84d612c41ba836d161a2ae458585752b52608c58744b189620dd41b695a90ada0aec92944b186ea0db450a84b10ad916fe1e48e508b472af49988ac08adb29741e4856c8b2f19cc272806f1cc234ec22b8bf284d709ac00183f504022954565856b0576164e0f682a28aaf0aec2ab8dd28547373c497948128fe37cc72782a3194109ae13583f524a61e0c2c9426b84d60dec2cb83f91a8a164c2d182bb0b4f296c27f8a5c8b4708045af83d92902456c2cc459784d60dec1008e4d0b260f04849892f2902386c1468ec884d709ac2d183d90b2e08042ab8dd303da16122d1d41b0b260aec2ccca5b0c96290a19dca5b148629648748a4884d709ac19d8597857614fa2c9c2bb149515b652d8a5d14b2130c524433b867608042c781dd0ada61e4bb7458f84020e1a135c26b0afa16165688ad323262b3a2bec3c11ca109ae19d82011ca209ac0ee98791ba607b42b6c9ad1352) (ReplayFast.packedGroup 6 0x4d8453c805114f5061e58a8a7f163205d41e189352319018606b806102032a5c54295f115050186003808f01160e7c0308aaf159a0e1c13d805b0276051c2364061800e023c04580d7073e04040d2838700c20eec55d95f1162901860fb947f00c2066c1f487ed1e5504061f283c103da0a8c15e8b1514f21efcc3f40d7800e023c045839f239e5ae406b8a8f16120c9456540d7811e473cb5c91eb17665ea4003808b073e061c06b837b235204040f68d1b057a2c44bc28a78830f2a4453396991511040e9ad8a6a82032b3c0818acc81af56a40c38386811f023c1b6837b02021f640cf80d7152a2b4458d8b17230a48ea0cfc55b151d035e047836d0202001c06b87d906f606942de819f0a4a265c5498a97169202dc22b940309a20aec0ed83631512555c1358a8a85772a44b2d84df1511067e2de8803011e0db4080800701ae1f641bd81a5033e2b3c4d48ad308ae4f5c8b88ff9280619cc05b84d10a460d8c0ed8ac5053f555c1358ac6833f023c080837b033e13fc58c419f8202023c1b685710b7a001c06b81a50fb2067c0ed81ed09fe23c44f288c9118641c44ab85e723ea02dc1b184d115e2134c142cafd04d70384106c30f245d076e008800903b602e4826419f83da13fc4788b151186255cb524101811e035c00380110661035e047836d2b9a035c080850b161904061b6855b06f60db42de8101159e29b44ad8ad282030dec3258a7b09aa29fa06bc08f06da57341bd80d7161a2b4458b8a7d08ae4a641e188972e02246c85283a70419035e1bd836d02022c2c22b8a771596129c46488c31136255ca4e96a5019a035c584889f15e904061bd836d08ae0404b258a6c82030dec3258a7b0c96264c4c885bd078207b447888c9118641c44ab85e72d4a47d453c80b7071220045028a70811f001c047819f04ca0dd42e3810115062abc27f8ac082030dd413285c710061784c8580b70a2a15ec13595f1150a1f64abf8101212509ae28a81a50bc22a5c56982dd0fb255fc2f781011bb109961ec8bc0833f023c1ba819f0b8e07740fecab903f30c0c56541dd84d616f47f98542833f023c0c3cbc102030fd400140e78c9629aa047c007070e039c0d283d52ffa057c81f95a9011e2c64585863515f220141e4947d15da062c20b408f811e2c3455c8b0f15ea1dec22b942c811f15c40478a9516362bec3db83c92226555c3398aef03162c4a047c571029a04044d08a83158246748898673011e2aea080c571029a057cb7693b712e61ed43db90712cfe2bf4210919c81cf039c58b8b0b14f616f415d8ff31631039e15d80e7161a2ae458784bd14ed039e4a885bd232a02365608ff314d5001e046800706fe16341b981fd0aee040456780e701c65f745b740e786e60dfc56785750b1a47e40fe813d06f22b44073982315a5040604680070b1a15dc0fe813d06f20dfc08080e32fba14e4af8861082030234003858d03fa04f41bc837306fe00c477782dd078239da073c5770b8a195484e85150062176c2fc80d110a2214c1d488d12f2616d4796829f091a438424781d50509001e046800701ce2a141ba8a93142a2a5c3db85452a16299a073c007011a039c2e481f9152e0f14626935281cf001c0468a9501ce0dec54981010bf22a5c1e28ff50a4a25f4c6c80b6820315d42fa8a6681cf0ce4541838726ca02dc81081a9202a299a046c0e7000e0234547837315950236073808d0ae604041bf858d06e60de409e8acf135a26a48ca8ad1073e1ba42e688e91066616c569876d0f42061a080c57301ce02340038a851332265c1b683752b522a0c5498a97232a3f6454a80b7073e1ba42e6883330b61db43d0942b25f221044b084d104c9039e0a9808d000e040454789cb138e0dfc2c68379027a2c2c3dc82d501ce0e7c37485cd2f5220ccc2d8b0f0f421ff4a1583c526b219f41c740e796160b5416e815306062c344018b0b0f72145419c83d901a250d442888530ad6159438c8e7721d6039c1fd816f250a45aa080c08d033e0dfc2c68379027a07741cf86e90b9a1b2c41995b102010e3e3aa90a5071d040619c82ef0eda0b74af88e311632297492191d902023f5a132d07123dd07760cf813d06f20dfc0ee95f104ca135c58d426586720f64a1a8a4083bb06bc16e83391a9a351417697452e2e58fa0cfc08d000e067c1cf86e910661db40ee97a9152e57c49a88a8306f62a4a0eec99713320ce453384c126124e6c549419f932e266419c8a952b9a067c13c8a96833f0f645e08a3d03ba0e1a0c3c7fd285627fc33e9340811b02340cf837f06e609945668a4b159e2b2c0c38a6d2f5224c45694187959a061c5254265833e04f41bf808d04ca2c2c16a97a9060757c458742d5a76a29da132c19f06fe115c046858d027a0dcc13282d5162257c45be8b192f5229ea16ad3b50b9a57c418197a905aa2c52181ca7905ab206c77a426594b2068c9da8a5d2f52290a0cfc08d000e067c0dbca45151e2a4454291cf12622a5a0cfc08d000e29145478a910ae63bd45be891f14ce40bcbd48ff5152d0236003808d06f20db41bd8a45132a2a545478a91150a2a4c22b961d0b7a13940a987b9262e247c490936d26d6179405b88f50eee1dbc336866f00ce596c2bc929502c32a2420986c302c10236003808d06fe0dcc09e81b7033e2b420dbc007011a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c548893114890e762e5847c866f00d45488a8f14ce26ec5224161806a2a540b0803505aa0e740d48a45150a299c0a9833714ce29140038f4101d2033c656439d806a2a1454785bd073a15b454b439d806a2a1400395cd04870f648484161806a2a5416a8161035200d4542824315210cde9898a968487299c52293431132240443f8f1d1512138cad7930f1516019c27894ff1e3e574c8fc950129b1058616a81af006a2a145488a8f02c22a4c1218999132e001c1ec988d1f9d058652284e52a0a248c84f891b124223d448f85bd0ae6054c4ca93170f72530cb3391d9298a02dc09a876d0eee1dbc33791050af2058429a420f841e0bba16bc01107ee558a01ac03500620b540d783f70022001c19b839d02be5fd416b8f530026002caa5807f16990e76ab1839d00de171c1d88b0f19b22b2a1d8c8030ae612d43b687f318465dcc5a5439d9492296c52a890d16ea200c2b980b70f920e7425a4337806a00c400883b1000e0cdc20b44598b7a17048ca8362882f296c20b8a5c8763001c16a803500220fdc67195a901a250d44288eab0f9e0ec4133945887f329dc53e8a6b232a29ea1f7c0071d150f762c083dc806b00d41fc800705aa06a41f78503066e115652e862f14b110863ff846087f3001c1fc441794aa29648888a48880324c458943a180de0f243008c2a870f09dc52b4035806a0b540d783d50667001c1ff403587de00d416a81a9000e0ccc56989a9135a2b445258a6d0ffe0544914838724922b1c9eb84f708ca2b3a199c5a7066613fc9de8a7c866729fc2f783cd2686225c84f90a522766202030cfc3016d00d61f78007033e00d42b4806115a626b45258333158e11d42c2406187de01842d34035884200d420b8ad314962b34383846b1dea0e845638925019a25347918400882f13fc20b44218ae612fa20bca5d163616f4258441393ce2c6c56992990786304c935891f15fa587423a822a88031ecc56243ef8d4a0fba031d567102216bc2d596bb0fa2177c89893e528d6199475380630e4617cc26443f5878e3a3a1f7c00707ea17e41fc856910960fbc2bf87c50ff2467c45497cf16965dc46f287112f590fbe19b83ee87f300d472043f585aa06bc003832e87df290c525978514b10fa61ea80271a3d0eee80c8a7e8753290c52d8a5528f629721d3ca4314b6295452e8a5707a65c148a3438f806210021c4ca4314b6592c52a438795a62b343ff8a4b27b629b485e9050864b2a54542922115050b560038d5884872a542de854884572c2c58b81f994f651ec58c4171ab3205c206dc0db1491035e6909687191d028609d86b4811f1b74781909b2e6101860f68556800f001c030837f0b1a0dcc1bc813d0142022cc238457020a06542e380d706c6174404741058aaa090c11592211cf1028600380610b1a611c0fc81a5014204f41bc83730b1a0dfc08241f9980e0c92050c0a1000e01842c69847027a0dcc1bf82d52f5207e41a1c34306c72b3caf88b18868715c49eb8343159a2b1456985bb2ed50d0e2b895f1162a2bc4a1f87d9123e230c9bb42d580c216340039847027a0dcc1bf834315960b54585434380c216342e6839f0142001cc23813d06e60dfc22b826b09522b3c53d8aed16c6510a135c33104d62b14569945d14d90cc640488350eda0cc45668ac52d3229b2198d3b50f7229c44fb8a78864b0184003858d308e04f41bc837306fe115c08283250b8e035c04780030fb20fd49b982ed1cfe17446c5432580c20dfc1b9813d000e1634c238379020a03441ec937310a64f549e792852c6a1f3c86c956d275d0c664e589db135a48844f1410584861554082822ba32a2b42050c007017a028428386eb0456453c1fd88b7050108ae05086eb000e141c030822b0eb9028605082a3873e000a135d3b52be229fa050c00700c21634c23813d06f20dcc1bf826b07f60fe40d2848b017a55dc2e585150bbe034442888532a361f3c3e583a901422344bc981d51fc909ae003961900c1035e40198470b1216f45658b0b0f72054c16e856b21d5023e56593d9161501860039855000e023c045881501ae01841ba830f05462c24587826b16150c3e4cc8997152e2a4454987b705a206946fe97fd063203348538a8b29a2593c54442d1aa7a299a151c007011e022c06b806106ea0e7c15185e1034a37f41ea97fd02be40fc06e82a126e61c942d682d1061e273c5888af7233a1edc1e495572c9e2baa187d7fd07aa0fbc31a83c9057a393a168c72513ca2c5458c8afd260253ac33982bd09b239649d58e5f08aa5aa2151c007011e022c06b806106ea0db41cf82a305a20c0e53c953d16210b46003845705762af453d890f02ea3fcc84790950b7604d405b941f15d90aee3db86730fc2562c4ab8961205e41c4409943f14e65a2453842a395822c5453f8b1924ca02dc2e6857903ee2584978876d286248d4c7041f78ae241c47db943f2de60d0c578406181ae001c047808b00c20dec0fb8a8f16122b2c5878051161507de003808f0116035c030837b03ee2a145698acd159e09ae22b89c283ef001c047808b01ae01841bd839f03ee2a5c5488a931fea115c9a889810eda41c4a1f8a890de602f428082d116a907de04780d700c20dec22b8c93000e0dec045839f162a2c64b52896120e250fc57886f3017a02fc2a34187830e) (q (ReplayFast.packedGroup 6 0x2ae4a798ac084d358645594253957e017e02f8a6a847b16ac2d29385230100d61518034846715340ba8a66845707447fa897d214a20141e28c3522e21db43368eae81ef15d489440db89d2469a05fc8f10cda4562043d3f90491018600398d107fd014eafa82ad01ee03ec61c404f83a202fa01ec3c300a64a6201ac087006a018401e986101b500f60438007007a013c586806114b6021c01a80071c2a27ec0d783d916360d5c2004061809e021c01a8007162e0184119822b14fa27ec1eb823c846701840278b17006a021c0e8800715a21ee42ba81531c2a27ec0d483ab14fa05d4a43938d112e04d485280bfa1ba08ca030c087000e018401ec03d1c2901860278b0d162e296c0438035000e2b442ba80bf1de63bec0308aee810f021c018804f006a001c55f8253052606a41ff8a7d0756521c44b90a504d2618456842699dfe1ed44f4423daa7a2c6a043c04f161a08f4043804f14b62c6c1298931095a2c4a129c04f047a2c6c0438007048747b458d8b170f6e296c49e8a7c847b56a4043c04f0b8e00d4043804f047a08bc1ec9435000e37fc568423d809e2afa117cad1162e39e455f422b806206a450541859ef2092209bc03107dd036e0038e15035200c41ff83e5010f1f144f4404f800e013c01883ff0756493a02cc40f081a116a029c17f112d013e01a8007009e021c00881d100a61a4cba08137294e08bc02c80db241a00f601e81ae81b71a4c2b487550eb61b641344053810e0044029800701b606145878b0b12ba355453b418581b6014c0438011000e06146aa81af0456635c1fe41858022001c52e8b19054e355453f40db80a600d404381d1000e036c5878b0b15964f5c1e28ff502a64d444be876d214a437411e40db80a6021c01a800701b609e42c240db95a62c642b880da810f013c04384ad000e00d4027808725121db434980cb00a606145878ab915960b741e287bf1dfe231445f8301038e54820c2c007006a013c04383052511021e0298087161e2c2c55c84573045050629e8b0a810f014c043814101f2001c8f640f981f22c620a0c05308b1022604489172222332a044cacf0112115c9dd4089879e2b3a043c053009e02240a084ad010d05060038035009e0224944876d00a60504c0e857b035e02dc20283ab202e297453f8ac102a2106a0a0c035009e014c044800712e206141d592890eda1a4cc539017028106160038ec48283104c53f408980a6022453b8b0f12ba2c2a044c053011103e68ca8ac0811308ac1d482a707f1014e00380530022385419781ae80a71a9401a800700a60f6416a943501122b2c2b590e515710226121808880a7034402786a5006a001c42580530d261f1494480cb035e629ca9092b70f365da4ba0826704e603a405b85f717ce03e40a080cf191632241438c86828329b45958a6a80a7014c2aa83f9054e2b3c80a8abc81b7587405fc7b912464ca40c24089959e46545574087959629dc58783d11571018e2aa810500bf192c55740538676292a027c053009e017c1ea8063010e2c2458782c30b7d021e0318053009e017c0af85bd01121f240438b15089e2bdc05f803d157502fe486953b016d021e13b84e502be001c1ea87c9006a3d94bfa85bd0fa6606c4f38ef51006248480380db03a20b947cf876d062e415440b82530d52143c05f808681b715cc560890d209e081405b876d073a143a044c5bd007a168ca059195123e2c648b38b1080c7013c52a838714b9017e1d3805f14ee2c242108b0e80bf16f402f82951629017e2729505123e40bcb2183ba809f014c01a805f009e272c06d95a8809f00d402983d705aa017c03180070b7a022400881d1281624ac4928881129a036c4ed8571009e274a06dc3d7000e057c17381d100221f4c6f3981b0fa23d94193832908f21bc4322863d055e5bc401c89671d524eaa027c4e5009e0b0c38089eb019a4eac04e9338811356a4029406380a60f5c01a800700be057c3e9927d1bce0b54c0d87d11eca262452c80630022074417382e5064e0ca49f386450c7a0abcb7880390046259c04493aa80c729548ca8a4880bf00d402983d705aa001c1c481af00be0fe4068925500c62c241618d3880c7126458891951575014e003806300a62c241618e4080a7018c02980db15a624c456640db8782036cb1c8b1481b70f0416197e5249d018e0298a5514ba09e4525405380c6001c1ec80db00a62c24161856b1c69014e01a806307b20b540038053159a2c4491083c102c22aea029c5bd01b600d403183d905aa001c2728337135226b456782c30ae2179c490892b124a401c440894d22022abc00881d1009e014c38087091e122b1c1898135243e02dc0a083b10ac610f44b343b19206133c2d880ae866f036c03183d9058615f206dc03500c60f6416a80db14b10b564fd956281b7295452580070f72036c1e08161ac3a05fc491406380c629e452182c30ab9018e0d78d4500c646f4609891f2816415a031ca550b32292a01ac035152a058403186a5006a0b5400383370352140c29b4337806a058403186a5152e2a3c8c984ad1525018e16a83370352058401a8997148a26645488a6702a2018c3d58a03152d018e16a8337035200d40b085370352299c522800707ae559c2cf80632d76033c1e385532dfe32d219bc035000e058419b832d152e) (ReplayFast.packedGroup 6 0x49fc03a805b020629ea02dc05b006a018c1cf800702b649fc8e7971918de5e3c13c4103820601d4b838b1080b700d4031839f000e056c93f805b14d6018c0818035073e001c0ad927f239e05c40f6d719030e02da0b8c05b00ea5c1c5bf415b8206056c031803502e207b463798d314e229b42dd856c83db040c0ad807500c600d45678b110ae63fd44be8981214a41c49e0943f15265a5457641718206056c41e807500c6183c6378ff3242216ec562415b80c600d4003815b034a52d20adc10300b6056a081c07500b6018c01a810302e207b453f98d3163107b603a80632f5229ec3cc8581308105c656097a914d5040e03a8063020605c40f683ab290e304c48f9515163231bc57841ed873e0cca0b8c06301c620241d58263016e3beca81891e8207016c03181030756521c609891f2a2a2b045d98ab28207038c560407583da05c43db8103006a018c1cf800700ea49fc2b881fd14f248ec4be8981123641c407b943f05a25a5453841fd83da53cc0b841ed879205c20c3c5b904f105c603a8171006a018c1cf800724fe473c53f94871826247ca8a8efb15e246dc05b4171806a018c1cf800700ea49fc8e7974a820700d4031839f000e01d493f805b020654f45354103a39e2b0203ac1710206018c1cf8035000e4f5c03a98450756061c0f68acd1fea054c9a8897d0eda42949e08341208e2a420f6c187006a001c031839f020605c403a984507564f5c2b8920512fa260448d9071287e07b426c9267110a02dc0fe87a520f907b62b880f703da07f6544822b158907b6b4a96891515061e01a800700c60e7c081817100ea61141d5857115a62c540c38af1287e137c48f89231186246c47885bb042634540f5866d2b0a2a5a0c3c03500c65a5405e81ec80eb01d4bf880750ae21f5c536818704560b4203aca7f15a601d414941718206018c003880904c602dc07183ab2f523bec48f8923182605fca438a6c8207016c0b8810300c600d42b88ac1155e269455d89a100a23fd454189810d1e41c4a1f8ab282e3018c08185cd00b60e7cbd48809106a1db4557930914d5040e081805b016e4e44557410380b6018cbd48bb315665e3c0818aba82b72abc9b08a6a80f305449a78f0e80b70bdc031839f00f209ec02d8147073e0b9a03cc063073e00d4003807902b649fc0b881f796225c1c53d4171806a018c1cf800702b649fc03c89dd0ae201e401a8063073e001c0ad927f107a499405b8db12fe2264415d8a670d1e05c4538415b80f220f41b18079107a018c1cf8035000e056cc2283ab03ee1bccb44872503fa0816af88acc83fb15c43db8707240a25f448d87e11c7a1cec74f41f780f220f41a1415b80f21edc031839f24ca02dc9ed91050b9a09aa03cc063073e205401a800700f2473c93f89e7162a279458c8a7f24ca02dc2e6857903ee25840ad830f0d1e2bc40b8c5bb04f1056e93280b705ee493c97880f707561db43da90d92862056c1b2407980c601e45888b152f520d9a03cc063073e00d400380792f52611456989e713ca2c641d5857326ee231446488c31e5241c44ab8fd3287e5a9405b8af10d1e2a5a03cc063073e01e45d9817124ca02dc2e6833082e329ec57684a92d8101e60318b1915a649949ed93d7016e44142e6857915e2460cb39406382e201e40318003006224420b8c07900c60af203cc079022f00d400398f281cf02f42e5841e80f301e40318003002200c40fe407980c6000c00885c70006018c00885bd00f22b045578abb0ffe0f147fa897b1302401c838881d2a0a1cf4bf240798b7a018c03c8ad3159a24342b980b7194e2b143ec82ad12f6401c825876d20f901e6af8800700c6000c910836305ba00441578205016e172c2bd916d1ce901d62ec8ad3078629fa031c003002256a40318003002201d41ec8035034a4dcc176800715a2604c55f407580c6000c003807505ae356203ac003002208ba031c003002256a4001801101a200c400380630f8a558c9e783ab00f201d203dc76d0f0a49da03ac30515962ae405b82dd00e901e616c80e705b20b7448680b700eb083c73a4063800600440188035000e018c03a81a507b24dcc03c8143006a01ec4d289a1288101ee1ec8035034a4dcc1768007063251040df95ab196501d6001801100621554001801100620414001801104a5018e001801101a200c401a800700c606941ec8f31059601d419a817128822a3c19481170076300a03ac3d9006a06947988003002203440038325064e0ca408b8c0326e601d403d83f3003a467208bc1172d3a196c42b4329806a001c6bb959f2f22510400480b92b0e09fa0b8c1bf02e10b2e1ec8035034a0b2c0a68007064e593ca204325864a2a4a193c1bf2b3235dc4cb4063800600440188062862f20dc5e38b4c80c704140318a6a83db00d40d2835303d908162b9820483db001c5698b1503da2a5a102c50f15e22c5426f820485ab0b5405b4313883a1404814430595722c349b28aca85cf04ec67e42bd84f216f415e42798ae617a448f8c13205e09e4b2483ba85ab0b5417242bd94fa2c6cb838b1283db07b415e8dca85ab16e416a42e5816e16e453e8ff316350b56046982728110abe4868ac0855b1ffc9508e4710850a9ec158a7e854713d450d4295879a0a4e2b8817f112e248cb0691de84f3414c53c427794d6))) (q (ReplayFast.packedGroup 6 0x16e4b858aa280f301e42f18d0a80f303b403ac007042e01d403c83d5263501e601a8007042e01e458b89452a6e2c6a03cc075000e085c03c9537006a29f458d82e51fe616ec1898aee80f300d453e8007042e178c52d81af095a2c4c0f8952d163501d603c832d006a01d405b85b92c9229f203cc03500ea02dc2dc8b1b00f24cc458b407980ea00d4172815f07aa2c6c0038217016e01e43e4836906aa2a541d08a5a80f32afc0a38cee80eb01d403c807b0112069489e4089806a01d403c807b07ae0fd453e407b806a2c5c0038217163649fc4a24079800e085c2f18079065a06bca964079806a01d41218b1a80eb00d47bf8a95000e085c5558abf0392367c7ac93670f2a07840f193891d0a380460e80410c4e08ec0378c69145e4f22031ca5914ba3f645244061834a0f54ad4836d058a44f202fc437018d016e049937a80a347cc283963b0eba1a2497d404f84ae37da01ec011000500d640a8007042e000a013c5df1272598c2d981cb0ded001e09b8035007a022c0138b0d004e04dc4e589c700ea009c09b80070d4a2c3c01a8051193e29dca9e8b0a800f009c0288137006a00f404580071596013c6b08355161e15ac58592a112fa246c852819f03a2016a027c04f026e009c4e389cb00e9013e0138137087e2c2c09b802714ee2b2c1e181750f7205540288035007a022c003804f2531016e05f94c4804f014401a803d0116001c03081a51ac2009c1aa87d900b62c5c58d923b12fa4294568805f27822a5202dc061006a001c01e8d61034a014401387d903b60a841aa850d00be01ec031805b016e01e44d48acf158a4f5c14f40798ffe15cc2de92a10f7e13fc4be933d1526265c544817309a604fc54592b10419016e02d8ff9159d016e2b984ff00b62a4a031c57300c200d40d2803d0a1a01ec0038051004e358402f87d903b60d545698b1915e2279454b85ef11e22324838955305090186030803d006a018c04589df13c601d601e8035000e14342324061807a014403180b100a20044031829707560b6403a8061054d01d6003803d00ea018a030c57300c1013e44b938d118e429409a804f2b99018e0318035007a022c53e8175162e02243528b1b0f6e0f2c03c408980c600d401e808b162e29f40288007052a2b42031c0630d4a07e48c986a52e960a9a03dc051002200f401a80bd2c8a284437592390502114c608406380a2004400383ff07560b640b080d480bf00440e895170646447a02dd2a112fa246c3bc919680a3016c09b8ab900b604dc01a803d01162c340288035007a022c003805f034a3584064814d00c61a4c0658407022e629c03d406380be00d40038d6100b604dc0448b0a80bf016c0288137007a018c02f808d303a15ec05b893b1212304c09b91e514ed023653b83d11595017e02f805b026e2c3a031c05f00b604dc5878137161610fcaa68a7680bf016c0288137006a00f4045800718be1a9408286932512629c3cd8305016d016e01a803d0116016c55f85bd00b6017c56087ff00c62abc08b808c80c7016c2b98051007a00d49b087bf14d606940648ab5078a4cf4269826880bf016c01a80071ac21a9402f405b80a200d401e808b00b6018c58d88050202040c0d280c9207e2bec0c5870f09662bba081c035007a022c0038a7d02a205d41e59117162e4a24c0e876d0af64e6405b4101806a00f4045805b0b8e018e01a803d0116016c4f189df00a204dc0038d610d4a29f408283c702ea4a2484a879b016d016e02d803d00a20404c0e857b022e018c01a808b05a904060318051000e00d401e805b0d26629c04580cb03ba06940648407029a01eea90826704ea09cc85587550e521ab408e8111255e52da031c051000e00d401e805b0d26629c9448d6118be1a943cd80b70bfa00d401e800700a2016c35292892ac60eac6b0876d0b7a235416c405b80b6018c08b805b08b1018e8ca81f880b700d401e808b026e001c6b086a50209014601e8051095a016c09b8ab900b604dc547805b006a00f409b808b161a018c02d8035007a04dc045819e80c7016c0038051026e2d7c3e2948100f603e4bb4806281f32a3c55c8dd51595016e01a800701f2040cc4d83d5020200d401e8103034a001c203989b07aa016a081c03d00a212b401a803d0116001c02880f90982016c24340f9800e00f402880758f8a40ca028c13700a200d401e808b161a2ae458580750d4a0226587843f304501d60288ab9006a00f40458acb0aaa00d401e808b161a001c6b08141161d018e6ee8e3f040608241058da518425dcc74d4051806a001c03a917b006a00f40458063099a03e40fc805101110356c158a7a8113130c13b4075806a00f404580630b8e02242844063806a00f404580071ac20354ae683ef00b70c5c720826704ea382419e82871bbd01461e4974a807b018c03a805b000e040c01e8799298210a437786dd1396426c2c0833e807b018c03a805b16160e7c01a8007007a2b2c8e7927f231100f6031807500b62c2c5848103000e115c01e8b0f00a208ac547403d80b6018c03a8103000e5ea401e8a768207018c03a805b000e040c13d82e3157204ecc26410380c601d402d839f006a001c55c8b0b02062c3caf88acb24fe3442081c06300ea016cbd491cf14ee4ed45654075806a001c916405b806a018c1cf800702b6) (q (ReplayFast.packedGroup 6 0x32e026802701622a9401a8a9b21c629a404580e88163009c0d58f76809b0134552802731926334534404d953a009c05880cb1552081c02680d514d2033c55384df153e470c7919497019a25b4b028aab18265ca448f8efb1545033e06a8a69009a033c074d82b1555033e4cd80cf225e2ab40ab978f1fe503560268027133a266c06480e1154e1c5c2b997df1556033c8978aad02ae5e3c4498a9b0b021a4487787c9095d0136550804d0ae61364553869101d2035482781df155903a601392b5155503563ff8bc32c15032e0588a9d040e032c54d97cd076e29a40648aa70f7215c455580cf155a587c91d891924364be44be85b90c56054c84f90a502d60d04c0f8168819f009c788969f0099032e2f18a9d004e03fc53480cb30622aaa065c57123622ab4b0f891925f216ec2dc876d153e41f455140c9804e136426f8aa121762a7a05fc5890b0e0e5a058d6f9153902962de9524811b0994c7b4027814a2aa452385810162247c609906f014a2aa42c0802701922a74058892b11c6291c219808d086a02fc2ee81b5226a2a6c0af8bad0acd03260528aa90b0202fc0138aa5148e00d454d80b11246427cc4189e9150102fe0528aa90f8a2ab43e48a9b079e1f1c3e187b50aa202344ce899b0162247c81792a1108a45845558701154e45e434884f30ea502c60528aa9004e2a940468a471de63bec05f8a9f1546139420e8f13154d02960138aa5019202c45518efb1242401c052962d155502960138aa501962a6c01a80c903660294c5a40cb804e2a942b88a47019629a49549343153e225c60990a5123e4484b73960b15022a9c6358aaa8197032401380b13156009c55280cb155a291c84c8a9c8197009c55280c901622a8c77d892b11c6291cbb380ca8193029455680cf14d2032454d8a4721820f642198d44819f291c0138aa51756032454d80a5155a15c40468b7d253203ac5538c13085a247c65c951f153d03260528aad004e2a9401a8a3120bd02963db8027154a15c40468a471336029454d8035153a081c1d9911d29a643142dd84e515562a7c0ab8aa6814b009c5528571148e3fd44c09071014a24c455340a5804e2a94523951f2c163bec54f8aab24be2a8a013c0a5148e03240138aa88193032455680a5153a063440a808d148e4cfc06781a908ce29a48fc84d109ee2a9c5c886b2819f023499f857f031a2054c5983b88193063440a808d148e3d0455380c915524cfc37d8b9105863992064c0a5148e009e013869a814b291c15f80a4817f499ca8291ef1de62a8c5558aa92e522a7a046caa1017e2ab40648aa5019e291c069808c819f291c55284db0ae617b448f8c13153a00d454d934314d20f6486080cb953a0f6423380b11552610cab140c9817e2ab45508a4701a626744cd818d019229a407480cb153a323c233802715521eacc218a9b202a2a62065c3e7035a323a064c0310bf22a740658a9b07b60ebc0648d5a819717e454e8031076a3ddc064ccb103263ac205fcaa1148e034c38780cb154a02fc53480c91eee06a454e8433077a4702065c4db0ae65d848f840c98b0e1ffc0c6844f154902fe387859502a22a9491487ff031902361f38a470866136c046918681632a9452380bf036a004417b803501622a6c54f9153150204f474540bf954a15c45238a99017e2a7c77989231236427c0da80351536599c9109197026a59bc55540bf954a06d4058c0351f862a6a049d5dd21b625f43b6909f2db63e82013c5c5004e063440a90d70df62e44188402781262a7405880ef031a20542bb85c50bb613f420e8fc3283e2a6c95f80bf155a435c1ed8026817f54240c640b18126632c7bb40939eee34b483c8a9d0062024c05883d7142a0ffa058c18d262a2ab2049c5770b8a41a454d408d91b2238447e907128ad012e025806280f302d4239909680eb01d472a8e5d0e5e397a03ac0750e721ccc731407587d6395a031ce0d0e6e1cf476f404b8e6a1cfc76b4035806a01d41b9804b152a102c00382b11555012e01a8075239e018c1ba8007155a2aa4a9e8a6900960694212404b800e018c8e78aad00ea0dd4554953d14d20db454c8fd9016e17341b9899d13362a04523806f00960fec001404b97ee012c77c406380f6057c1ea807506da0dcc1ba91cf011a022c20585e300f202dc03182c70a962a4a03cc0070b9a32ec03c8d171f8a093412d82591a6e3eb46b7408d867201d41b98375239e00d42f1808d061e06da046c2b1081601d203dc07506e60dd48e7808d011201ec119408d8116115415a840a81130c0c58a407b8592102a03cc00707f60e9203ac07b011201d48e7808d14fe05d403c8a5d04720f1c15a80cf2d7e49acbbd870115fa5b0c578407980ea473c046808900f2022c4f389e504f216ec2dc8af10d1e02da046c07b063a01ec11c807b0112001c2f1808d035e34dc2038241125a004462d982c811b022403a808b011a07da03dc00700f6022603a807907aa0e8a03cc07907aa01d41f482a507fd01e603a80790116023404481f705a21edc04983c92c3e03da049d50b14f1022603a8079011a473c0448b18811b022c8e781ec811301d48e780790112022c58a8187016e2a5c33982c90b9a15e4046907d20fe2bc409a93692a29023654b80070f4a518c56081c91b290226003807b94d201d48e78aad1fe6) (ReplayFast.packedGroup 6 0x1c3068055029a003c30d8021081e007400b805901c632e406286fd292a03da071c035016e279ca0c89ac80b3317c150805913cd035602a89e280ff103463d407b8f523af202ac05501c60354019800f0042007400b89e713b653544c989cb00fe001c013807b287a26b203fcecd131200cc4ed89b524b2409c3808b4702262d0a02ac0d500aa35ec07180e480ab172407180d500660534206934b2b4613dc03f94ef00aa279c4ed8993137231ec4bb86e90566009a064c2490191038e06a80e3016e03f44f382a1000e003c00e80c1139600d44d68989020250ec9334101881a104426884e1202626e207ec0e3000e009c0a6800f0c36008400e860d002e17240d493630bf6525427586f917c9038e06a803313ce276c87d89b481ab053400784110042007400b80d501c653544e58efb1256238c0e683911369038e046814c81ab469407183ab2f52473c0078021003a005ca6a89ad1326463c4e5408d8b92578a03fc14d09ee53bc8eb89b480ab046408584c6806701fc003801d0206186c30680330df2364407e403380fe001c0818055029a103430d840f0c2a18342778d7f098e2d1c390808d0dee128c0858032811b173c4f8407f820601540a6807f09de023494686fe811b26d402a814d00fe040c2078d7f13a60b048c5407f820601540a6807f139626d44e989b909be0b0427a8e5a80ff040c02a814d0c36183401884f9251a131c5a386f52426042c9ff809480b300d44d693611325015608185810202262402c813513a601fca5589a50042005c007801d29aa15bc4da805501aa041404689231256427c4718107132605448a283611331041ec77900d1359041606a81011312016409a89d300fe52ac4d280110042005c007801d29aa26d44c6914b020e06b4c7789ad020a1724938883513ce1ff432b41059372274c30d860d020a278a083c9b913a6103430d860d1fe2278c37a86c31aca35b206ac98900b204d44e9807f2956269430d860d0f32278c06a914b1372041637a86c3062103564c4805913a604d403f94ab134a1e644f18021002e003c00e94d50eda25ac046407f9312103428e857b321e1d2429a991b011a26e43b689210d86401c40c4059829a1034007801700b201fc4e9899900de059484f89232ba602364e58ebf12f101660a685dd0a2e103c04680670b021a5c02c84d109e2272c75f85730bce248c84f8167029e054c2b387c9135902360a6840d2ba60534206840f0b02023422e40558202003c010802700aa04440a280d5036a041c0828cbc820f26240138055001e005c03f958f133104164c4810101aa3afc4e989cb12f224ac44084e5004e01540828107014642d44dc41058042005c007801d0222535409d89a506fa26244e9810101aa272c27281b5029a10340338d4f0b020236274808c81ab003c00e80c1004e186c30680d50df20412088c61b0c1a103474986f70202009c02a990f0e9206d45038d3e8203040c30d8007003a091430681010dee0442080c1010206039430d8007003a091408880030a2e104400389e7004e05342ee800f0042007400b82a5244622e40b78c0912bd0446003800f003a030407b41059312274cabe89b882070534279932e8203187c311860d0202434442583d92f7904060a687c50bba1b0400e80070482003c060861b0c1a1bdc07b4033800e009c00b8021003a003ca4a80330c36183442586f71add03f612280f7800e009c007860d012a095400881e88107001c10b40539cca31947298ca300a6020c07e40edae2a128427686f681d7186c00e82450191025604a80e98502009a06ac14d081a1044c1d405580aa0b3c166898a819f0bd413040cbaf1e4772064c2832556009a05fc3ad05ba0fb446c88e1119a41c405f85e88163054c99540a5af3a345a046c697252901860af83d5034101361e589432475009e01380611539009e026802707922ab2013c027011a29a40d2804d0756038c2fc8aab154a00d454d90e305562a640ca9563154e2aa40649608811b01345b2804d0756009c01a8aa5035602345568a15071d02361e9804c80c3018455683b3009901860308a69078e0132030c04d004e0f041d78a9b00c22a72026c0a5009a033c0588aa50196035455582173056023453440d5814a013406780b1154a00d454d97a914d205d44448aa330861c72067c04d01622a9401a8a9b0196009c55680d5084a033a06ac04d01622a9401a8a9b2c722ab2067d36114d102c60658f76814b032c0528f7715490296554804d006a2a6c3dc857101622a9c01380cf14d2032487180a52f520f6455582c52f022a62052c0b1154e03240658027155a029421240cf82a61ee42b897032e02423ca6189611192033a065c0b1154e013401381ab034a2a9401a8a690ae64f6cb8197011536258446480cb15521ee4b3394c3019f5a94a6291d911e2019c540866d248207aca8c40cb804e01340d58aa5006a2a6c0d28a6926c22ab41f3846730861c7407440b1809a009c0458aab01622a9401a8a9b0196069423140cb819e2aa402680d506fe032a06ac027011603aa067c0cf004e013404580d501d7085c20340d5809a02c455280351536009c0458aab2442013409e80ca819f01340588aa5006a2a6c3dc802701162aac0d292212c3a29a454c891f1246054c0bf8c13118606241a282910be1)))) (q (q (ReplayFast.packedGroup 6 0x360c01341eba7e2009a0f4c24b0f29079612582ea83c72ffc01341e1849633520efc24b16c10776125910283b75a2401341d5a272009a0e9c24b2d9505b6125816c83a3092cc6f41cd849642ba0e5ca11004d07261259866838b092c8f941c384964bea0e0d6e9004d06deb0c8026835f092caa841ad849624b208cc119004d044e08980268357092ca4241a9849649120d3c24b271106861259088833f092c7ac41958dba009a0c6c275004d062e0e980268313092c0f4418784e6009a0bfc26d004d05e6137802682ef099c013417383a2009a0b8c24b03c9059612581e0827f1bac013413984fe009a069c6ef004d03360ea80268173092c10b40b38496081a047c0b3004d023605c802681132c54077802d0b222f1457b87012d8501fe3798026806700140108b0901122c4c56e8b15160215bc03f8033162203bc0168fc0806715fc01998ad06fa2b344f98a9080ff2c0455d88ef0276023403f8af711fe25f406984ba811300840028b150cbe02243ff80ef2a122c441d9901d0c2e2b34548802d2c2a1db48ea407f8ade427c03f937515226184566407f80de427c0b240618b8a15dc01887970d96018403f8833101a023c211409382be57ca030c03117f21e84a5e400580c22c240448b1514ae024c58987ff076600145758e4b019900160498b1307661ffc002977d019b150453c40058766024c58987ff13a227342bf85db0b3616842e28b01077e29e40d38fe715ee11a40028acd0f92057c2b3819b085a033438790d4800b11a42b785130b861ffc2eb94bf202219ac4bd87810ee610bc2188f29200e535c8ff817702f21afc00281390829024e9dc911b14f102260108adc80c3295c0308b090126069c04440bd817a009a049d6a1161101860108b091626295c5888b1527a2069c0308b0115ba024c53c406195ba5d7453c4021961261540308b1314ae001c013803100423c745754061962a04fc55d80312be22b340308a790796493a030c007006206a41ea903f00c24dcca128f2b1ea639b209fc5c9139e04fc58887b72a16100c53c416f805a0fc20b5cefb1de62c04b948aea82d30b74565416782762ae2075cf592712516c075404d82ea0132007c00f0479039e00780e6811f003c0474161801e109a0adc00f0735055e0078520815f003c0574155801e1b7a0a8c00f0a5d053e007909a829b003c51e4145801e2cd20a1c00f2bd105060079218827f003cbe0413d801e510209bc00f23650476007868e8233003cac04117801e2dda089c00f29d50446007929e820f003c8ce4105801e4602081c00f21c10406007908a81fb003c4b340f7801e3c1a076c00f0c49008e007802281d70aa4a7140e5801e1882023c143028e011cc7040e3812241b49ca40db8362356206accc11aae0bfc68740cf810607ea064ce8f05123822063ccf31cde0bf475040c5854a020a061c007004e310c10b40c1aed24e5203fc03120c901ee007800d307d007e3e284b680371ba4013400d80f626c400d800d00f607ea00dc00d13be268406081c3037e60cc4c883af003e006c4f2401f838a030c82c89a8801b007c4f290fb0019007e06089a10ae602fc88d89a92362264200dc3990b7a5c4c35b807e802b345c6a682fb1ae50036060801f001a006c00a89d7028614ccb4194d4818303044e340c38fa207040e283db02be0daa060c9a1037e0714006801f028600c4bcd40a3983e514203fc27d1b0a009a03dc07f00f6001c621802680ff020c03dc0071f1a009a02cce2512f901562cf9400803b003c0088035000e1e641bd89f5298210a424b863d2146015493986db0d5200742ac9087019d015618d83092b120792019c00f139e00443cc8833092a428c580856f00662c242dc85e9123e40bc8598ff5159900ce0078833092a17242bf97ca804311ec05186c90df6031c6384017900a04d400b901d15b9005e9a8876d078a054c3dc8ff512fa42941a082db27ee2aec13088f1213e2efc1bc98b71521003e00b8db1001d00760038b79004d003e4f1800f00aa05342088021139616f400e911d039a279a010c021001d007602c89b4801f003c00b803305460532007c60d00f6186c37a80170066103400e800f006215dc1ca94bd213a3bac19580c8801f183403d861b0dea01ec02c840d001e007406181b51372091c623407b802e053403d857728c901ee00b85cb029a1034208807b09d2128203dc07b00b2272c02a8575029a186c207860d2d8e1c044da89e32c16247c817924d13ce32e437b89d3017a0b040ff407b802e036c0a6405980b201ec003861b0c1a1bf46c889cb002e103401889ef01d5016603d8007002e003c00e80590182611c4e5407b93c600d402a8571000e009c30d860d135a01ec02c86fd137201fc4e9943f1246246c86596a5134a26640088379165d01fe0a684f300fd016600b814d081a104430d860d00b101ee00b814d081a003c208861b081e00743068d910182172c6bf917f13261bdc9b096b313cd01662e580ec80ab00cc4ed4021802e579c0a64017802e0084018861f0066183402a807a8043016400bc0550066003c010801d002e278c4ed877929a90166019805900aa187c30687a903f63af202cc9cb000e009c06a8059018a1b144e940c5800e186c306805500b21bdc30f80330c1a01543d48ee91426004475c405981aa) (q (ReplayFast.packedGroup 6 0x1240138ae32176001416092ce804f002c0028b9b0092009c56d90bb0e4a2b5c26c85011db5009e013800b1c6e0012013c00b000a2e6c0248027161a2c6c57080610b962c1438383bd1df6247c817985280c3009c0058049163600143838061017a01a475d90bb0e490186013800b009200140df806116362b8438382c11ccd0186392971f1efa35fcb18843b040e0552013cb9b00c2076c013800b000a0b0439286b11ccd018602480598166000a028c01100a1009e0248adb00922b8c40280590b9e012400581bf004e07140758061017602cc0f24061956200142528ad700c2136456f8e930c6e051c2808d02804f0164013805b9ed20752013c00b0092076c0df818b00c2009c56f405980922b8c008880500b2014603f80bd03d6014441940598092016456f800b037e016c85d806195c600145ac8ad7249613644c0907124ce047456c405b8b9e067c543805b094a267c8bf405b95c600145ac8ad7249613644bf894d23ed016600885cf001606fc3cc81f9106a20cc07b880d00b2067c170405986fa04443f94057837e039c0a3405582ce2bfa028c5af0b9e208cc4440498016012439281a5000a1ac46b84049834a002c27780e108de35fc9fe84cb09ce022402c85631b51009e28085cf001606fc2f0807f03aa076c01380790c9e00142d484710282053c1ee8f390e3e0122025c10d0901012603a804b0e76018a009c14f04e1002e00980bd0016141c0f1811e80432b0c57195f11561004e005850700421b9c0098049023d004e01081bf0a0e1b9c03c800b00ca0504028808b022a015c02a81c50c9e0044b4f80130b660414057867d03de08241b783de8027008402a81c500225a7c28386e70016019402b8491037e01e40a08051022a173c045806b1072004c02d807708722ca434a907b0d5e361c0c794830135015628380210dce002c0328057037e01e40a08051022a173c78d849f00aa11c402d88392cd600440c486070c861ca40f7405b837e078419081430cfa08240f740578b9e067c0b8819900aa544a010c00b0a0e06fc01081a509ce0484091805700a3141c0058065037e016c0cd819f00a20c2a010c00b012a01cc283866500425d4408f80611e8e124c841406180e65e34030409b861a382c7218f4701510256005806900e65e345a94089816a05f404d405780ae054202dc507024202d402d4073801601cc05a80b91cf633aa039c5070016047c0d5875a80cb010401d811e80b7139c4a34021837e002c01080b5017604f402d8e7b00d233aa02dc02100b606fc05d813d016a1c44221806180d2289a02dc0bb016a002c28381bf0bc2192424e80510926016c38a90d1029a040428c806b0b6a004c0c7894680b706fc02881410a0e016c03081170eb501860058507037e01ac009807300ca4a8c4a3405b8a0e08743ad40218016141c08f8021035a0126b1d807d033d0086283800b02420694034811f00760254028821b00d22d4a005c0d9004204fc0b6800b0b9e01240d28069093a2de2024c0d9004204fc0b6800b093a192428380f50249008600580210b9e02e4024810b2c7602540cf81a916510126283800b0b9e008405c875903523572010ce19039607f47b4400b80420124005805100b607fc0e580bd08e23da40088dc10129016e010804900160144283893f02e101463248171027d01262838021037e03740a880d9004601240e584a3034e004406c816d16f1008606c80dd0a0e06fc030802100460124072402180c2141c01087570c8601440b58229044e002c0c480bd03e2064c0e08007241202645ec8e031d1a0a3471a405181ba0364030817303ae06fc011817b0bc2146c02d8173002202540858d5c804305bc03080e101b2037428381bf02a60144008817303b2075c0d48023012a00840ee82090e5203b408181012d3e0ba4044876a841319f4ad040518a0e018442080610a0e054c02880cd01c206fc394875d029a5dcc0c981f083830704102c00703f505be0308a1682d7141c0ff81c5093d054e06c80dd0d5a1aac035408986560c54099406181b204fc0b6864901ba141c030806b0926022407ac03b031200445bc408981ba018406c813f0dae110c28386e701ea01ac249808881eb036409f86d70886141c373849d011304940d2806916f101ae2f093ed00b306fc011815100b1018609f86490a0e018401e818880c316bc2cf804100b301242504021863e0c1c099401d8c5a03d200bcc67187a0bf46414005800a008400b8abb162a00d41024017802e00140108b13162a15cc01a806a802f00140108573006a2b340a98b15003a2c4400b935e800b2b7458a83bd000900ce02c8ff4800b2c540448033000a0184bef8b1280c32c54019800520722c04299813510b100ce0198b1501de0ef40b58b1100c205ba0b5c0ef2d0205ba030c8d911c240bc838816b242a2c4a019cb15161200cc0308b130ffe082480e8acc8413082458880331612176c01885770b8a1f240778e8b06ee2a448048f8684132c54584803300c254245894061939e0184044d0fb162100ce044803281d7092c075420784963e1202dc24b00b5009e694802680a3092c02840e781ce009a0ffcd41004d001e003802682b7056c01341fd86e2009a0abc157004d017e125805e83f3092c24b41f7849649720f8d14f004d05560aa802683db) (ReplayFast.packedGroup 6 0x48c2bc96cf0a624e1434c844b1e721d6408080f0824701f431f80111ec620b43b282ef0bc21ebcc0182f3025e048c2bc85308247114c79c835b045904867af8000808301043218188809b2b8c56f804d14dd025e778809702710476145828d1955040e0ac8f2481ab06d4ba4811e81732c2c81c8b02808b00bc31984851ec10076028803103620352004d6dd001202e408e8c812eee31ca004c25d049e3ae4711805100123ba400e80450fca040a00ec25d1d7200440e28ed1031205943218ee11d46034c10c8c31003a37a208ed6dd017231fc398869d18e600440288009038a320c63c863108120484100811d0312182c32194f118fa319c32981bd0ebe31b433a8605044a1dfc473841917d10476028804502390486028801102ca074408ec7e5002d04664168825013210aa05bc051016e1e143bf8b16822f089c0e64097812e3d3201ac03514b904467ad892880ff20c403f8104814316e405041039d020bf46834035806a068c0284035822200d4526803503f620141d9810314a614cc09a8fc882075a0c0814111806a293487d8a58806b00d4081c03114a9007607d82b7003904061ac87d480ef191424d807681f32c2c57f8533161900de3e380368057102c6ac401d80560072058c56f016103de0ae8d1281eb0d7c22f40eb82166262074c2550271039e4048263001a04dc2c1876521a1039635880048177446c53f80bb14f502e662e825118fd0026004882b0171002605981c9001239ec00881e118ae0fecc3a40c3818602ca069c22503d103361af871c817720f487d8a7e816b00c40da40ad819a1db401880ad223602d453b8a790f2e15ccc898a7c815b001c0668add017602b400d8d6b1ade1cec6a240cd819a1604c0e40cd8062001c0568011001a014410287890f2e430ca3783e305de051c6628d4b0c6e446c0b48a752d0629fa05dc7eb015a356205ac0510062446c53b8ffb14e902b601880070361026e04d87370e7a3b9a04dced90e623b6a049c3810d260e1203fc5e1012501f6bcf8050803701f400d820480fb01fc03e409580225da203ec07d031a001c0fd80511056019203fc09b0bc201fc0088007015a02541a381910296063cb8782990c261d9c3b481fb07be20bc952982524150256003809500fa05e40c68051011201cc14480a99b1202a466e40ad813601f403f818d00a2028c03340a985fe389a051c34b0eca04c40a5819c813701f40c680510062001c0d88cc91a2e0bfc6b98095905607ea044cd9519ca0bfc734407d80fe05e40038089012a022404d815f0022051c2f0800703f615ec28a8011001a20ac417943100f9026e044807f02f206340088007012a384c04d805103f62f644158e51068e022a04dc089000e05e403f80950022384c00282c115be001c008808902f201fc04a8e1315c600c456d85e1028e1454006805122222b84415882f01a604642bc80932862055a04ac031036234dc6a281b1050e0a24690834f0375022e6ca8e6905f638c203ec19501a6053c03e87f0811301fc008800d000e051c1c283810af6081441580d3032a053c34b87f080ff033c0c68051105602449ca812d0022011c2bc814680fb4e140ab40778eca5d5a03ad15f19c901960518d9d00ca3a0a039cecb1b6a0bfc67f406b80a2019e2af8d1680cb0bfc6764063b0062e8c5cf82f9174d0186052805080bb02b40764051802200c40288ab880b71434b124057806206c2028c0510022030c558405187ce07ec02d8011157a01440c080611582015c299813500b90186028818100b6004455e845f00ad014602d8011157a0f9c02880b303f605d40308abb00c62b0406896170b7216ec55b8ab30f2e07b2031d1631fe6137c2dc8ab32e522ada030c051002205d41f381fb0166016c55e806100c6615c5604063801a5d6cafc8ab502c62aca030c01b001a0afc15c8a491506056c8558ab309f6058c55a405b8022049c2b8801100b62abc1d690bf207223744708ab7123641c48cb85e90eda16ec83e8ab280b7004406883832236014202cc0cd0271015e0288011156e030c0fd8ab100ae3d5cb418ac080af00445578f45156d01460088a6a80930504689802280170164224800b02e6009c02491d101a20e0c5ee90428093002c0248193036d012600580bd0a0201f408f400b8016014402d400b817a012400585e103f6018c07493ff0132015c5708add0b7a140411198891e46128c08f859b15ae114403384d9012646fc5614057809207ec05e806301d215cc00580610132015c58982d3075e0fc447090710bd216dcc444057809215cc005806100ca088402b4065809215cc169805680c7002c02480610d6e0124380800b037e15ccb6c8b1315c20b4c1d783f111be23844a690710e823bec3398b0501ce2c5a030ca91150e5f6c54a4057875e584a024c00303f6009c001801101a2002c0248d9b0706018c05982ef2eee02f40f680650112015c099806b037e0182035c501023d019601380030022034403180b3001601246cd838305de00c40df80dd01b24abc02b81330046062c1c080f880c7009c001801101a20e0c02485cf001600c458483850a02018c0a987230cb202cc03f8c9880c70044059807f017a084464c4061828a0d72024c46f09de4ff401385cf10120e4c0be806a804f002c00280270e02360435840278016))) (q (q (ReplayFast.packedGroup 6 0x1c5ec800f046e00c456f8ae315b615c491d897b1302439c838960d00e100b60618011028e001c0078047009a0e2c00e85150a5a018c0958e05070a2344393802d0d2a01ea016c07b0b62030c003801b02fe2f640168e51032e014a016c00502be1784016809b2106111407283511d9101ee061801b0eaa0084002404d81860044003800f11a205dc00d803f163a030c003800f02ee00fc00d804c80c7004406781470b9a1454468801d0bc20612026cce70009011e06780110186051c2e6851511a200742f0801b01ee061200ec0c3019e001c00880310362007446881472f2614542e6804707c62ea40c24047819e173403d401d8062030c00380cf036205dc0318081006e011c00780590bbe4a9c1a381190039011e01880c3000e06c46ac8081006e030c00380cf046e0d1c1a690cf0176013201bc0c302ee001c0089769006e0e1402340818186001c01881b102ee018203dc5df030a1c9c040401380a2004c9ca402180423b8c77087311cc101be01789291eba029a034c0510022019c7a980a48083001c008819900822c8202cc0112ac6003a023c0510022038a01bc00700a2004400780d1254a033c35780cd0492051c00c82ed00c900ce0288c6718a20be461e4021af2a3994396873b1ccd007e0288bd1176e0be45d04013868e0192007c011007a1784019857b019e14cc3cb85cd020601a401e8011006615ec06785330f2e011c0078f0907561734059801b1062202c40687fd102a0084028807b0f6a03b42b9901f017e2b4a007c011006615ec06785330f2e011c01e800f00264dcc2e681030bc2007c0924013819e17343cb80b3003620c4405880d0af60044a18853302060b8c2f0819301d6060c6e0838100b204b2007c033007a033c82d85cb0af614542f08011001a14cc3cb80b3020607b44068105001e004c3348663006d008601e80330af6178400880cf0a661e5c2e68103004201a63e48124806700c4034806f014202b41bb8033160e2bfc3ef8ac8806700c42b780b1161e00cc56540b1a90640e2056c011028e01a467b40a180de00440a3806919ca028415c8a8c8143014401880a10ca22c3a050cce520720ae4bfd406f80d200440a3805100622b6456d8ffb0eda02b45438ce519ee028403782151a0902b6018805115b63bec491909f01626184561406980a22304008803d028e00c403481b5027659d457f87df159202b45468051077a0ae46e48e411ca25e3c1a3802700e902b60088051027600c457f88c12cea1f7cc308ac880d30144460801100a200c409d96751ab22bfc3ef8ac906ee4554546403d80a2004401881b100d2051c01e8cc880d3045c097803103620144034853301e2019a034c0310362345c100857b0a3a014400881211ace3a4c034801b015a037c6b78015090a3e54623412f806206c46a28d5906ee0864690828f07c1045e01881b1019e15ec02880110f2e173474994311ed20052037c2f715b2051c67e812f19a2045c1138f69169e5dcc00d8a871a02147c61e8d0719ca01bc990412f85ee071c0328697150e0e041a497b2825b00340a7807a80c701440088062824f00448d080ce824b00440a385150af63a4c3cb8f390fe10486296852b2862005208ec1f501d104066be82ff1bd503e6768873b1d9d03de2d08a2481e301a405640c7a0fa051a04bc097018d02be085808f011a02ba076c05100622c3c40283b321f619447e4813501f1036e06c8a6c813f027c57640d98ae602fa06ac121088101260af836b0ac2012407b80d901f900f601e88c0812f20a41288cd680b700447ca403da23604ec53a4023812e061c06c80dd007a00340c5802307b6064c07080cf01ea051c09982ef00b6366a05cccd319b9025e1ec80b30c39021e008838500a200c40439769012e05a473a408780220e14059801b019e0144ba68147010e2b7c67a8ad8810f00441c280b30036033cba680d500620eb405c83ad010d0356008814700a22b3c67a8ac8812f00441c280510166006c0678815001a5da404b80d5159e26ac4d38e9d1d4639d493282df10762b24752813721a62b3206acdff00a1025e0089769070a01446ff8ac280fb02cc3b68051002219b41c2803f038e5dcc03e8adf1586531c4ac88bf05ba0c0203ec0b302ee0044bb4838500fa02cc0c3817700225da404b8e751c120e34747409780620eac0438acb1ab25be426880d4810f5cdc028407d80220e140288d8b159e38a46fc99111a8e0a2c0c98ca4807f00c400380db00ba0474008803f040203c40a3403f8022003402e8087039e033c08e8bd7105a2094778803f0282390431f814700fa1e3c29685291b4e025c9c28b4d040603b47de8dde810f017408e801b0022048c7208087028e14742968da71bbe5394748820301bd021e02e811d00220494100808701e3147429680f0810f4e4c043409780ba033c08e8e4117ae2094416801b0a3a145404b8100824b00446eb8bb88247006c09c411d819e017400d805100220244ac1876925da20c2080c01b1b4e3a8c74880df08f6539423f8eeb1f763a5c704874f021a0472078cda72c563a4202ec05100ba4e5203ecfb10cba196c5eb84c480bb18fc008800d00fa3d8c3b2882d104a0bbc07885df1fde0174a7e40f1800e00c406d807d026218fc0088f63003620b43b287af30060bcc09788250bc2) (ReplayFast.packedGroup 6 0x9c709800500520e2c01a834903e604cc0894027804a030c0088007070a00a2012c01d002e030c0038051002200c40078e13019e18dc1608acd01b22c2200ec0170186001c00c8011003a003c3e280d11c26213c06780f5028e3374672828b190a4abc05c401d804e009400b8011003a384c0af80c30036001c00a8001001a0e2c015802f011a023c0168005006a0d3c0f98107021603f201ac15f0462004400681610d0605ec01a804b013500d639287210d5a420a016c0150186006c70c402b8022030c00380270716005c00e8e1300360054000818703165ccc010ce19000a008439280e12de9009e01280170022007470980c3003600540778019001a3a8c7048bd519ee051c28e8029030e009c636808500de3a44067864f0a561fec293807e8053005400c8e090186006c000828b195a001c017803f021a08d408e8c990441009600e83390186001c00a801100a239041c5820119ca051c28e801f030e02f47ca808b1b2a1fecb158e52803f000400a80c3183600646fb801b01de03a46328219044e02140128dd31cc2029c42e81b8803b007c061800729063e2c008801c803f00440618007070a033c0618007002e006c00f974d00fa021a00fccf70022051a00ec0070709005e0618007003a446c0fd80c3000e00c400b81b1007a006c02880110c6e3324093974d028d0076061800704be005c02c83ab007a006c5378dc9207216f453a8a7d0f2e5d3200bc0c3000e006402880110062097c00b8a6f036202ec06d8d591a6e0344301806c802f030c00384b9006203fc00ac015018a02d400ac0191a6e00546238017000e093c0154017819e006469b80b3274a00045fb80191a6e005462380171a8a03ec01a8a3300022fdc6a280fb003635bc40a8025003234dc018801d08f612142418d671ad24a7428880e72e99007634f8085015621e443182870da234843148f711ad5005e0178015802a005c0088015000e074c7c9986907f60a9400e81e11666017c02080b7005900760288011003a4e54bcf849d00ed005e003801900222f945998038802b00640088031036a005400b818716662f9200bc0191a6e0144008803100ce356405287650146052c0dd805900520e1200ac031036a0004028801111a2051c7ca81f71dd614740c3847b2c02345c00a80df0a5a359a000c017003e00040228d588003005c0008c6c803f005c0008c6d000e005c00c80510022007c0f08b330386182c01b81df03a623441798096806f007c00380111666006408a8be4805b00647138ee904a239a200fc01f003a001a00fc017003e01449ca805b0121007e4158082802f005c00f802d000e0fec01c401d8032619400e988a806700441c0402d80a2005c01b802d003e00cc08a80a48073006469b80391a2d00ce01987650296005c01b81150212004402c8c8f1a8a0e2c10f9678806f00cc00c8011016a00dc3b2814b00b20e2c10f8b5d1a8900e61268d44806f005c05a801f005a0182019c033016a01440168017003e019a019c017003e00b408a806a803f0044b074017805a00040288011006e00e4019801f2b26182c00b814b00b20e2a019c001005a00cc61e805118a20bfc6418039006e1d940a58c770032317400883810692314a017c019005d00e600c8011007500b600c8011005a00e401b838b0077001c069823e807300b4008803b070a01140218f930252051c01c84e712ca16741a8953a808b045405a4043802200b401d838b043e0064acb805701ad00ee0088019000e0fec0698d372a7200aa016c0190022049c016800706fe07a411f80c7034100b60938149002200b401d8f93028e003c094857b0f8a1fc42238566807700040938051002200dc1c087c9007653a4628977308ed00ee0088e2e806f0064112802f847e048a016c5df001d00a61a4858a8013010c02840018002027400c823f0002027400c812280030274008803b2ee6002400d802d03ce552c7b48627006e021401780ef008e1a7c0228001005231ea023c0ef010a3b8476892d91db200a608d8028808b01447348e53008a1e14037402f813a00ec0048007016a00dc0089773013a00ec004801b005a3da40f386270051000634f801b000221d443c8f5b10c61b3402380f8805335146b78d6b1ace1a7c39d802f090a00a2023c0510d3e1cec4558ee4806f00ec008802d1ed2552c04e800900365dcc00c80511c42388c6fb80371c4e387439d8047003200ec0168df701de03ccab48c9c808f000406a88750f0a0442016c09d0076002400c821b005a37dc6e38291193a34dc0878007016900de00c809d0076002400d8e230906121470f844d1c3900b604e821b0076002401b8dd3053a328c14d8e51005a3512004c011035e002201bc287049e086c00c828b16ba325c690802d800e00c40c9810f0365007e1128504803b0064c328d252249002600c80091cca013c63240198186033c0bb80070022007400c88091c26007c9528385007e021a00fc0c3019e007400880191c2600dc2f0817700a21c9c468801f0232019200cc0c3000e003c018809917b2011c00c807b0cda00b40618007019e003c00d817f1b925be42dd84d1212e027a016cb0b05e22c3a00cc0cf008e205407680c3019e1c9c00c8007001e011c5ec802d02ee006c0188dc92df201a42dd84d1036a01e404f40478186)) (q (ReplayFast.packedGroup 4 0x540008051002200c400683ab001200cc1c2800f0f8a0344427800b019e008c07a8637023e13441f688e120e2032c02a4009818600140c380170036001c00a80010022384c0078009071500360618005030e005c00d8007002a00040088059070a0e2c7098009844e0082002c01d026a005c0618007002a0004008800d005e023400f80130266044c0028059070a0e2c0f98048800b007409a801301860014008800d00a2019400f8007019e00241a783df21860e12004c01d026a004c00a8017018600bc008800d0266044c06e800900a201d400c828b0522371a009c01f002a030c017808d003a04d400b8019002200340288025011202a400981072dc60a1c0808050802700540618017000a00bc00f8025003a04d400d800700a20044b5880931c26004c5ec8072804b004400680a3257204c4057401f802e00540618005005e023c008800d011a050400e81350036001c00c80512f3e4e5409880951c26003c02e811d2d62066a002c01d026a005c061800700a2004400f800f1c260014060979e800b030c003801f00b2001400e813500a201d495c8088803f001400e8135002e030c0038015002200340288e41070a0e2c19c801f00ea02241a38131015e028a002c025002a030c017808f011a007409a80170036001c0008011001a) (ReplayFast.packedGroup 1 0x18019000200140648e40800b000400b80191c8238241458cad03263562000c0c3000a061c00e8017000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41991 : (runProg 6 (evenMask 217) (s41991,get4 s41991 0) p41991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h28 h29 h30 h64 h76 h78 h87 h88 h93 h100 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3113 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,Z4318,Z989,Z989⟩,⟨(R Z1674 u128 128),(R Z6794 u88 88),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2491 49),(R (R Z7588 u28 28) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3399,Z194,Z194⟩,⟨(R Z1145 u88 88),(R (R Z5073 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R (R Z7035 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2663,(R (R Z7729 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z372,Z3684,Z372,Z372⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z5179 u14 14) u78 78),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u100 Z2088 100),(R (R Z7277 u64 64) u128 128),(R u100 Z2088 100),(R u100 Z2088 100)⟩,Z2787⟩,⟨⟨Z724,Z3885,Z724,Z724⟩,⟨(R Z1460 u76 76),Z5671,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7412,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z2963⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u30 30) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1024,Z4492,Z1024,Z1024⟩,⟨(R u100 Z1770 100),(R Z6846 u28 28),(R u100 Z1770 100),(R u100 Z1770 100)⟩,⟨(R u113 Z2519 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z257,Z3489,Z257,Z257⟩,⟨(R u23 Z1163 23),(R (R Z5095 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1991,(R Z7110 u88 88),Z1991,Z1991⟩,⟨Z2705,(R Z7764 u28 28),Z2705,Z2705⟩⟩,⟨⟨(R Z403 u88 88),Z3759,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1348,Z5205,Z1348,Z1348⟩,⟨Z2176,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2176,Z2176⟩,(R Z2835 u87 87)⟩,⟨⟨Z775,(R (R Z4138 u14 14) u78 78),Z775,Z775⟩,⟨Z1563,(R (R Z6230 u64 64) u128 128),Z1563,Z1563⟩,⟨(R u109 Z2317 109),(R Z7448 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3234 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1089 u87 87) u93 93),Z4732,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u100 Z1866 100),(R Z6919 u16 16),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2551 113),(R (R (R (R Z7651 u28 28) u64 64) u88 88) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3569,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1210 23),(R (R Z5126 u14 14) u78 78),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2029,(R (R Z7178 u16 16) u28 28),Z2029,Z2029⟩,⟨Z2745,Z7804,Z2745,Z2745⟩⟩,⟨⟨Z505,Z3811,Z505,Z505⟩,⟨(R Z1383 u28 28),Z5346,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2221 43),(R (R Z7340 u16 16) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4167 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z6440,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2335 45),Z7490,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u43 Z3019 43)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1117 u30 30),Z4806,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u100 Z1887 100),(R (R Z6973 u30 30) u88 88),(R u100 Z1887 100),(R u100 Z1887 100)⟩,⟨(R u113 Z2612 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z335,Z3618,Z335,Z335⟩,⟨(R u29 Z1266 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2064,(R Z7230 u88 88),Z2064,Z2064⟩,⟨Z2771,(R (R Z7845 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u107 Z558 107),Z3863,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,Z5449,Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R Z7374 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z930,(R (R Z4183 u14 14) u78 78),Z930,Z930⟩,⟨(R Z1621 u93 93),Z6620,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7531 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3134 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z4364,Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6809 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3433,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1150 23),(R (R Z5080 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1965,(R Z7055 u16 16),Z1965,Z1965⟩,⟨Z2667,(R (R Z7739 u28 28) u30 30),Z2667,Z2667⟩⟩,⟨⟨Z380,Z3707,Z380,Z380⟩,⟨Z1336,(R (R Z5183 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u100 Z2092 100),(R (R Z7292 u64 64) u128 128),(R u100 Z2092 100),(R u100 Z2092 100)⟩,(R u23 Z2797 23)⟩,⟨⟨(R Z749 u16 16),(R (R Z3980 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1464 u76 76),Z5786,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2301 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2973⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3201,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,Z4576,Z1031,Z1031⟩,⟨Z1775,Z6860,Z1775,Z1775⟩,⟨(R u49 Z2523 49),(R (R Z7633 u28 28) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3498,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u23 Z1168 23),(R (R Z5099 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1995,(R (R Z7127 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R Z7769 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z5235,Z1352,Z1352⟩,⟨Z2197,(R (R Z7323 u16 16) u30 30),Z2197,Z2197⟩,(R Z2839 u87 87)⟩,⟨⟨Z813,(R (R Z4142 u14 14) u78 78),Z813,Z813⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6264 u16 16),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),(R Z7453 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3248,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4755 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u100 Z1874 100),Z6933,(R u100 Z1874 100),(R u100 Z1874 100)⟩,⟨(R u113 Z2555 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3578,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1214,(R (R Z5132 u14 14) u78 78),Z1214,Z1214⟩,⟨Z2044,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2044,Z2044⟩,⟨Z2754,(R (R Z7816 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z509 u76 76),Z3826,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1388,Z5362,Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2866 u64 64)⟩,⟨⟨Z894,(R (R Z4171 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z6476 u88 88),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2358 109),(R Z7501 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3351,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1127,(R (R Z5058 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u45 Z1892 45),(R (R Z6992 u28 28) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2617 113),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3633,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1290,(R (R Z5167 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u100 Z2076 100),(R Z7239 u30 30),(R u100 Z2076 100),(R u100 Z2076 100)⟩,⟨Z2775,(R (R Z7851 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3873,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1411,Z5490,Z1411,Z1411⟩,⟨Z2242,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2242,Z2242⟩,(R u113 Z2937 113)⟩,⟨⟨Z934,Z4196,Z934,Z934⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z6730 u64 64) u128 128),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7563 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3145 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,Z4432,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6820 u30 30) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7601 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3439,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1154 23),(R (R Z5084 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1976,Z7069,Z1976,Z1976⟩,⟨(R u100 Z2671 100),(R (R (R Z7753 u28 28) u64 64) u128 128),(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨Z386,Z3715,Z386,Z386⟩,⟨Z1340,(R (R Z5187 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2099,(R (R Z7298 u16 16) u30 30),Z2099,Z2099⟩,Z2815⟩,⟨⟨Z756,(R (R Z4122 u14 14) u78 78),Z756,Z756⟩,⟨(R u29 Z1479 29),Z5865,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2309 45),(R Z7426 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2979⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3205 u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z4676,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1802 43),(R (R Z6880 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3534,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1202 23),(R (R Z5117 u14 14) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2015,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2015,Z2015⟩,⟨(R u113 Z2725 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,Z5248,Z1356,Z1356⟩,⟨Z2203,(R Z7328 u16 16),Z2203,Z2203⟩,Z2844⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4150 u14 14) u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u29 Z1575 29),(R Z6304 u88 88),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2326 109),(R Z7459 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z2997⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3260 u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1099,(R (R Z4761 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u100 Z1878 100),(R (R Z6945 u64 64) u128 128),(R u100 Z1878 100),(R u100 Z1878 100)⟩,⟨Z2575,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3593,Z309,Z309⟩,⟨Z1218,(R (R Z5136 u14 14) u78 78),Z1218,Z1218⟩,⟨Z2049,(R (R Z7201 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2759,(R (R Z7829 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3831,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1393,Z5411,Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R (R Z7357 u16 16) u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2878⟩,⟨⟨Z920,(R (R Z4175 u14 14) u78 78),Z920,Z920⟩,⟨Z1591,(R (R Z6530 u64 64) u128 128),Z1591,Z1591⟩,⟨(R Z2381 u78 78),(R Z7507 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3359,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1131,(R (R Z5065 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u109 Z1924 109),(R Z7005 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2639,(R Z7694 u28 28),Z2639,Z2639⟩⟩,⟨⟨Z354,Z3649,Z354,Z354⟩,⟨Z1304,(R (R Z5171 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u100 Z2080 100),(R Z7251 u28 28),(R u100 Z2080 100),(R u100 Z2080 100)⟩,Z2779⟩,⟨⟨(R u45 Z631 45),Z3877,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1443,Z5503,Z1443,Z1443⟩,⟨(R u43 Z2248 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2949⟩,⟨⟨Z960,Z4248,Z960,Z960⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6766 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2476,(R (R Z7569 u30 30) u88 88),Z2476,Z2476⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3180 u30 30) u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1017,Z4460,Z1017,Z1017⟩,⟨(R Z1755 u36 36),(R Z6826 u88 88),(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2515 113),Z7608,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1158 23),(R (R Z5089 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1985,(R Z7097 u28 28),Z1985,Z1985⟩,⟨Z2676,(R Z7759 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z394,Z3739,Z394,Z394⟩,⟨Z1344,(R (R Z5191 u14 14) u78 78),Z1344,Z1344⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2821⟩,⟨⟨Z767,(R (R Z4128 u14 14) u78 78),Z767,Z767⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z6124 u88 88),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 Z2313 109),(R Z7435 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2985⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3209,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4696,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R (R Z6900 u64 64) u128 128),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,⟨(R u49 Z2531 49),(R (R Z7647 u28 28) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z285,Z3547,Z285,Z285⟩,⟨(R u23 Z1206 23),(R (R Z5122 u14 14) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2021,(R (R Z7169 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2736,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u12 Z474 12),Z3799,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2852⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4160 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,(R Z6356 u88 88),Z1579,Z1579⟩,⟨(R u45 Z2330 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z4765 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u100 Z1883 100),(R Z6962 u30 30),(R u100 Z1883 100),(R u100 Z1883 100)⟩,⟨(R u113 Z2602 113),(R Z7675 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3614,Z328,Z328⟩,⟨Z1227,(R (R Z5151 u14 14) u78 78),Z1227,Z1227⟩,⟨Z2057,Z7219,Z2057,Z2057⟩,⟨Z2764,(R (R Z7839 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),Z3859,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,Z5438,Z1399,Z1399⟩,⟨(R u107 Z2234 107),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨Z924,(R (R Z4179 u14 14) u78 78),Z924,Z924⟩,⟨Z1608,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7514,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨Z179,Z3380,Z179,Z179⟩,⟨Z1141,(R (R Z5069 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1939,(R (R Z7021 u64 64) u128 128),Z1939,Z1939⟩,⟨Z2659,(R Z7702 u30 30),Z2659,Z2659⟩⟩,⟨⟨Z363,Z3677,Z363,Z363⟩,⟨Z1315,(R (R Z5175 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2084,(R Z7257 u30 30),Z2084,Z2084⟩,Z2783⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3881,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1450,Z5631,Z1450,Z1450⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z7402 u30 30),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z2958⟩,⟨⟨(R Z984 u87 87),Z4276,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1657,Z6779,Z1657,Z1657⟩,⟨(R Z2484 u128 128),(R Z7578 u28 28),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 (R u29 Z3115 29) 45),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z990,Z4340,Z990,Z990⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6796 u28 28),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u49 Z2495 49),(R Z7589 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3412,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R (R Z5075 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1959,(R (R Z7036 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u100 Z2664 100),(R (R Z7732 u64 64) u128 128),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R Z377 u16 16),Z3686,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5180 u14 14) u78 78),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2089,(R (R Z7282 u64 64) u128 128),Z2089,Z2089⟩,Z2790⟩,⟨⟨(R Z746 u16 16),Z3886,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1461,Z5776,Z1461,Z1461⟩,⟨(R u45 Z2298 45),(R Z7413 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2964⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3189,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z4496,Z1025,Z1025⟩,⟨(R u100 Z1771 100),(R (R (R Z6847 u28 28) u64 64) u128 128),(R u100 Z1771 100),(R u100 Z1771 100)⟩,⟨(R u113 Z2520 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z263,Z3491,Z263,Z263⟩,⟨(R u23 Z1164 23),(R (R Z5096 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1992,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1992,Z1992⟩,⟨(R u113 Z2708 113),(R (R (R Z7765 u28 28) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3760,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1349,Z5206,Z1349,Z1349⟩,⟨Z2177,(R (R Z7320 u16 16) u88 88),Z2177,Z2177⟩,(R Z2836 u87 87)⟩,⟨⟨Z776,(R (R Z4139 u14 14) u78 78),Z776,Z776⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z6234 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2319 109),(R Z7449 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3235 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4751 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u100 Z1867 100),(R (R Z6920 u16 16) u88 88),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2552 113),(R (R Z7652 u30 30) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3572,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1211 23),(R (R Z5128 u14 14) u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2032,(R (R Z7179 u16 16) u30 30),Z2032,Z2032⟩,⟨Z2748,(R (R Z7807 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3813,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1384 u28 28),Z5347,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2222 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2863⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4168 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1584 29),(R (R Z6460 u30 30) u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2337 45),(R Z7491 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1119 u30 30),Z4809,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u100 Z1888 100),(R Z6978 u88 88),(R u100 Z1888 100),(R u100 Z1888 100)⟩,⟨(R u113 Z2613 113),(R Z7682 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z341,Z3619,Z341,Z341⟩,⟨Z1278,(R (R Z5156 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2065,(R Z7236 u88 88),Z2065,Z2065⟩,⟨Z2772,(R (R Z7847 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z559 u76 76),Z3864,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,Z5451,Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z931,(R (R Z4184 u14 14) u78 78),Z931,Z931⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z6626 u64 64) u128 128),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2435,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3137 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z996,Z4422,Z996,Z996⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6810,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7597 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3434,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1151 23),(R (R Z5081 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1967,(R (R Z7056 u16 16) u88 88),Z1967,Z1967⟩,⟨(R u100 Z2668 100),(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨Z381,Z3708,Z381,Z381⟩,⟨Z1337,(R (R Z5184 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u100 Z2093 100),(R Z7294 u16 16),(R u100 Z2093 100),(R u100 Z2093 100)⟩,(R u23 Z2802 23)⟩,⟨⟨Z750,Z4012,Z750,Z750⟩,⟨(R Z1465 u76 76),Z5828,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2303 45),(R Z7423 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2975⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1035,Z4584,Z1035,Z1035⟩,⟨Z1782,(R (R Z6862 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R Z7634 u30 30) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3501,Z270,Z270⟩,⟨(R u23 Z1170 23),(R (R Z5100 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1996,(R Z7134 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z7771 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z5239,Z1353,Z1353⟩,⟨Z2199,(R Z7324 u16 16),Z2199,Z2199⟩,Z2840⟩,⟨⟨Z823,(R (R Z4143 u14 14) u78 78),Z823,Z823⟩,⟨Z1572,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1572,Z1572⟩,⟨(R u109 Z2323 109),(R Z7455 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2994⟩⟩,⟨⟨⟨Z87,Z3252,Z87,Z87⟩,⟨Z1095,(R (R Z4756 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u100 Z1875 100),(R Z6934 u88 88),(R u100 Z1875 100),(R u100 Z1875 100)⟩,⟨(R u113 Z2556 113),(R (R Z7657 u30 30) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3579,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1215,(R (R Z5133 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2046,Z7189,Z2046,Z2046⟩,⟨Z2756,(R (R Z7817 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R Z510 u78 78),Z3827,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1389,Z5398,Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z7345 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2867⟩,⟨⟨Z904,(R (R Z4172 u14 14) u78 78),Z904,Z904⟩,⟨(R u29 Z1588 29),(R Z6484 u88 88),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2360 109),(R (R Z7502 u28 28) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3352,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1128,(R (R Z5060 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u45 Z1898 45),(R Z6997 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2626,(R (R Z7688 u28 28) u30 30),Z2626,Z2626⟩⟩,⟨⟨(R Z351 u87 87),Z3635,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1296,(R (R Z5168 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2077,Z7240,Z2077,Z2077⟩,Z2776⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3874,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R u43 Z2243 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2942⟩,⟨⟨Z936,Z4204,Z936,Z936⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6732 u16 16),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7566 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3153 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z4448,Z1005,Z1005⟩,⟨Z1731,(R Z6821 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z7602 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3460,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1155 23),(R (R Z5085 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1979,(R Z7070 u88 88),Z1979,Z1979⟩,⟨Z2672,(R Z7754 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z388,Z3716,Z388,Z388⟩,⟨Z1341,(R (R Z5188 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2816⟩,⟨⟨Z758,(R (R Z4124 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u29 Z1487 29) u30 30),Z5972,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2310 45),(R Z7429 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2982⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3206 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u88 88),Z4684,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1807 u36 36),(R (R Z6883 u64 64) u128 128),(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨(R u49 Z2528 49),(R (R (R Z7643 u28 28) u30 30) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z276,Z3536,Z276,Z276⟩,⟨(R u23 Z1203 23),(R (R Z5119 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2017,Z7149,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z455,Z3793,Z455,Z455⟩,⟨Z1357,Z5253,Z1357,Z1357⟩,⟨Z2204,(R Z7329 u16 16),Z2204,Z2204⟩,Z2846⟩,⟨⟨(R Z827 u78 78),(R (R Z4151 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u29 Z1576 29),(R Z6316 u30 30),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2327 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z2998⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3261 u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R (R Z4762 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u100 Z1879 100),(R (R Z6958 u64 64) u128 128),(R u100 Z1879 100),(R u100 Z1879 100)⟩,⟨(R u49 Z2576 49),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3595,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1219,(R (R Z5137 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2051,(R (R Z7214 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2760,Z7833,Z2760,Z2760⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3848,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R (R Z7358 u16 16) u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2887 u128 128)⟩,⟨⟨Z921,(R (R Z4176 u14 14) u78 78),Z921,Z921⟩,⟨(R u23 Z1592 23),(R (R (R Z6565 u28 28) u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨Z173,Z3373,Z173,Z173⟩,⟨Z1138,(R (R Z5066 u14 14) u78 78),Z1138,Z1138⟩,⟨(R u109 Z1925 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2646,(R Z7695 u28 28),Z2646,Z2646⟩⟩,⟨⟨Z356,Z3671,Z356,Z356⟩,⟨(R Z1305 u93 93),(R (R Z5172 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u100 Z2081 100),(R Z7253 u28 28),(R u100 Z2081 100),(R u100 Z2081 100)⟩,Z2780⟩,⟨⟨(R u45 Z633 45),Z3878,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1444,Z5611,Z1444,Z1444⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2952⟩,⟨⟨Z970,Z4264,Z970,Z970⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2479,(R Z7570 u88 88),Z2479,Z2479⟩,(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3181 u30 30) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z4464,Z1018,Z1018⟩,⟨Z1756,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,Z3465,Z244,Z244⟩,⟨(R u23 Z1159 23),(R (R Z5090 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1988,(R Z7098 u30 30),Z1988,Z1988⟩,⟨Z2681,(R Z7761 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z397,Z3741,Z397,Z397⟩,⟨Z1345,(R (R Z5192 u14 14) u78 78),Z1345,Z1345⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7308 u16 16) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2827⟩,⟨⟨Z772,(R (R Z4130 u14 14) u78 78),Z772,Z772⟩,⟨Z1556,Z6140,Z1556,Z1556⟩,⟨(R u109 Z2314 109),Z7440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3210 u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),Z4700,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u107 Z1827 107),Z6906,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R Z7648 u28 28) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z286,Z3550,Z286,Z286⟩,⟨(R u23 Z1207 23),(R (R Z5123 u14 14) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2022,(R Z7175 u16 16),Z2022,Z2022⟩,⟨Z2737,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u12 Z475 12),Z3800,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1371,Z5303,Z1371,Z1371⟩,⟨(R u43 Z2213 43),(R (R Z7337 u16 16) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2853⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4164 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u23 Z1580 23),Z6372,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2331 45),(R (R Z7487 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3319,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z4766 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u100 Z1884 100),Z6967,(R u100 Z1884 100),(R u100 Z1884 100)⟩,⟨(R u113 Z2603 113),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z330,Z3615,Z330,Z330⟩,⟨Z1254,(R (R Z5152 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2058,Z7223,Z2058,Z2058⟩,⟨Z2768,(R (R Z7841 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u107 Z554 107),Z3860,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,Z5440,Z1401,Z1401⟩,⟨(R u107 Z2235 107),(R (R Z7362 u16 16) u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z926,(R (R Z4180 u14 14) u78 78),Z926,Z926⟩,⟨Z1617,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7526 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3392,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1142 u88 88),(R (R Z5070 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,(R (R Z7026 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u100 Z2660 100),(R Z7703 u30 30),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z365,Z3679,Z365,Z365⟩,⟨Z1316,(R (R Z5176 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2085,(R Z7263 u30 30),Z2085,Z2085⟩,Z2784⟩,⟨⟨(R u109 Z657 109),Z3882,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1452,Z5637,Z1452,Z1452⟩,⟨(R u107 Z2271 107),Z7406,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2959⟩,⟨⟨(R Z985 u87 87),Z4292,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1663,(R Z6781 u88 88),Z1663,Z1663⟩,⟨(R Z2485 u128 128),(R Z7579 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3121 29) 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,Z4354,Z992,Z992⟩,⟨(R (R Z1676 u88 88) u128 128),Z6801,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z7593 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3418,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),(R (R Z5076 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,(R (R Z7052 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2665,(R (R Z7734 u28 28) u30 30),Z2665,Z2665⟩⟩,⟨⟨(R Z378 u16 16),Z3688,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1334,(R (R Z5181 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2090,(R (R Z7286 u64 64) u128 128),Z2090,Z2090⟩,Z2795⟩,⟨⟨(R Z747 u16 16),(R (R Z3977 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u76 76),Z5777,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2299 45),(R Z7414 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3191,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z4568,Z1029,Z1029⟩,⟨(R u100 Z1772 100),(R Z6848 u30 30),(R u100 Z1772 100),(R u100 Z1772 100)⟩,⟨(R u113 Z2521 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z266,Z3495,Z266,Z266⟩,⟨(R u23 Z1166 23),(R (R Z5097 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1993,(R Z7118 u28 28),Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R (R (R Z7767 u28 28) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3761,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1350,Z5217,Z1350,Z1350⟩,⟨Z2178,(R Z7321 u16 16),Z2178,Z2178⟩,(R Z2837 u87 87)⟩,⟨⟨Z811,(R (R Z4140 u14 14) u78 78),Z811,Z811⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z6246 u16 16) u88 88),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2320 109),(R Z7451 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3236 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),(R (R Z4752 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u100 Z1869 100),(R Z6928 u16 16),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2553 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z296,Z3574,Z296,Z296⟩,⟨Z1212,(R (R Z5130 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2038,(R Z7180 u16 16),Z2038,Z2038⟩,⟨Z2749,(R (R Z7811 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3816,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1385 u28 28),Z5349,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2223 43),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4169 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1585 29),(R Z6462 u88 88),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2356 109),(R Z7492 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨Z139,Z3337,Z139,Z139⟩,⟨(R Z1121 u30 30),Z4879,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u100 Z1889 100),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u100 Z1889 100),(R u100 Z1889 100)⟩,⟨(R u113 Z2614 113),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3620,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1283,(R (R Z5165 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2069,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2069,Z2069⟩,⟨Z2773,(R (R Z7848 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3866,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1409,Z5452,Z1409,Z1409⟩,⟨(R u107 Z2240 107),(R Z7379 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z932,(R (R Z4186 u14 14) u78 78),Z932,Z932⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6628 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),(R (R Z7545 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3139 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z4424,Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6815,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7599 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3436,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1152 23),(R (R Z5082 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1972,(R Z7065 u16 16),Z1972,Z1972⟩,⟨Z2669,(R Z7745 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z383,Z3710,Z383,Z383⟩,⟨Z1338,(R (R Z5185 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u100 Z2094 100),(R (R Z7295 u16 16) u88 88),(R u100 Z2094 100),(R u100 Z2094 100)⟩,(R u23 Z2805 23)⟩,⟨⟨Z752,Z4036,Z752,Z752⟩,⟨(R u29 Z1477 29),Z5854,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),(R (R Z7424 u28 28) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2976⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3203,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z4636,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1784,(R (R Z6868 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z7635 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3510,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1171 23),(R (R Z5101 u14 14) u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1997,(R (R (R Z7136 u28 28) u64 64) u128 128),Z1997,Z1997⟩,⟨(R u113 Z2719 113),(R Z7772 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3765,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z5240,Z1354,Z1354⟩,⟨Z2201,(R Z7325 u16 16),Z2201,Z2201⟩,Z2841⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4144 u14 14) u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u29 Z1573 29),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2324 109),(R Z7456 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z2995⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3255,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4758 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u100 Z1876 100),(R Z6937 u30 30),(R u100 Z1876 100),(R u100 Z1876 100)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨Z1216,(R (R Z5134 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2047,(R Z7192 u28 28),Z2047,Z2047⟩,⟨Z2757,(R (R Z7822 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3829,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1390,Z5400,Z1390,Z1390⟩,⟨(R u107 Z2227 107),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2869⟩,⟨⟨Z906,(R (R Z4173 u14 14) u78 78),Z906,Z906⟩,⟨(R u23 Z1589 23),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2361 109),(R (R Z7503 u30 30) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3353,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1129,(R (R Z5061 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u45 Z1904 45),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,(R Z7689 u28 28),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u87 87),Z3639,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1301 u93 93),(R (R Z5169 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2078,(R (R Z7247 u64 64) u128 128),Z2078,Z2078⟩,Z2777⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3875,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1440,Z5500,Z1440,Z1440⟩,⟨(R u43 Z2245 43),(R Z7393 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2946⟩,⟨⟨(R u23 Z941 23),Z4224,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7567 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,Z4450,Z1008,Z1008⟩,⟨Z1749,(R Z6824 u88 88),Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z7603 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3462,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1156 23),(R (R Z5086 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1981,(R (R Z7081 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u100 Z2673 100),(R Z7755 u28 28),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z390,Z3719,Z390,Z390⟩,⟨Z1342,(R (R Z5189 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2818⟩,⟨⟨Z762,(R (R Z4125 u14 14) u78 78),Z762,Z762⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z5984 u88 88),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2983⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3207 u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),Z4688,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z6885 u16 16),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,⟨(R u49 Z2529 49),(R (R Z7644 u28 28) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z277,Z3540,Z277,Z277⟩,⟨(R u23 Z1204 23),(R (R Z5120 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2018,(R (R Z7151 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2731,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z459,Z3794,Z459,Z459⟩,⟨Z1358,Z5255,Z1358,Z1358⟩,⟨Z2205,(R Z7330 u16 16),Z2205,Z2205⟩,Z2847⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4152 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u23 Z1577 23),Z6332,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2328 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3262 u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,(R (R Z4763 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u100 Z1880 100),(R Z6959 u88 88),(R u100 Z1880 100),(R u100 Z1880 100)⟩,⟨(R u49 Z2578 49),(R Z7673 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u23 Z316 23),Z3596,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1220,(R (R Z5149 u14 14) u78 78),Z1220,Z1220⟩,⟨Z2052,(R Z7215 u88 88),Z2052,Z2052⟩,⟨Z2762,Z7834,Z2762,Z2762⟩⟩,⟨⟨(R u43 Z531 43),Z3854,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,Z5417,Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R (R Z7359 u16 16) u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z922,(R (R Z4177 u14 14) u78 78),Z922,Z922⟩,⟨Z1604,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7512 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3375,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1139,(R (R Z5067 u14 14) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1930 109),Z7012,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2650,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z357,Z3672,Z357,Z357⟩,⟨(R Z1306 u93 93),(R (R Z5173 u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u100 Z2082 100),(R Z7255 u28 28),(R u100 Z2082 100),(R u100 Z2082 100)⟩,Z2781⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3879,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,Z5614,Z1446,Z1446⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z7399 u88 88),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2953⟩,⟨⟨Z971,Z4266,Z971,Z971⟩,⟨Z1652,(R Z6775 u16 16),Z1652,Z1652⟩,⟨(R Z2482 u128 128),(R Z7575 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3182 u30 30) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1019,Z4466,Z1019,Z1019⟩,⟨(R u100 Z1768 100),(R (R Z6839 u28 28) u30 30),(R u100 Z1768 100),(R u100 Z1768 100)⟩,⟨(R u113 Z2517 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z3467,Z247,Z247⟩,⟨(R u23 Z1160 23),(R (R Z5092 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1989,(R (R Z7106 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3756,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1346,Z5195,Z1346,Z1346⟩,⟨Z2155,(R Z7312 u16 16),Z2155,Z2155⟩,Z2830⟩,⟨⟨Z773,(R (R Z4132 u14 14) u78 78),Z773,Z773⟩,⟨Z1558,Z6160,Z1558,Z1558⟩,⟨(R u109 Z2315 109),(R (R Z7443 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1051 29),Z4716,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u107 Z1828 107),(R (R Z6916 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R (R Z7649 u28 28) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,Z3553,Z289,Z289⟩,⟨(R u23 Z1208 23),(R (R Z5124 u14 14) u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2025,(R (R Z7176 u16 16) u88 88),Z2025,Z2025⟩,⟨Z2738,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2738,Z2738⟩⟩,⟨⟨(R Z484 u14 14),Z3803,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1381 u28 28),Z5306,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2214 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2856⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4165 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1581 23),Z6384,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2332 45),(R (R Z7488 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,(R (R Z4767 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u100 Z1885 100),(R (R Z6970 u64 64) u128 128),(R u100 Z1885 100),(R u100 Z1885 100)⟩,⟨(R u113 Z2604 113),(R Z7678 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z3616,Z331,Z331⟩,⟨(R u29 Z1255 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2059,(R (R Z7226 u64 64) u128 128),Z2059,Z2059⟩,⟨Z2769,(R (R Z7842 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z556 107),Z3861,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R u107 Z2236 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z927,(R (R Z4181 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7529 u28 28),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3394,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1143 u88 88),(R (R Z5071 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R Z7030 u64 64) u128 128),Z1949,Z1949⟩,⟨Z2661,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z366,Z3680,Z366,Z366⟩,⟨Z1317,(R (R Z5177 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u100 Z2086 100),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u100 Z2086 100),(R u100 Z2086 100)⟩,Z2785⟩,⟨⟨(R u109 Z659 109),Z3883,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1454,Z5642,Z1454,Z1454⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z7410 u64 64) u128 128),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z2960⟩,⟨⟨Z986,Z4294,Z986,Z986⟩,⟨(R Z1672 u88 88),Z6788,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R Z2486 u128 128),Z7580,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,Z4356,Z993,Z993⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z6806 u88 88),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R Z7595 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3432,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1149 23),(R (R Z5078 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1964,(R Z7054 u16 16),Z1964,Z1964⟩,⟨(R u100 Z2666 100),(R (R Z7737 u28 28) u30 30),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z379 u16 16),Z3694,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1335,(R (R Z5182 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2091,(R (R Z7289 u64 64) u128 128),Z2091,Z2091⟩,(R u23 Z2796 23)⟩,⟨⟨(R Z748 u16 16),(R (R Z3978 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u76 76),Z5782,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2300 45),Z7419,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2971⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3193,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨Z1774,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1774,Z1774⟩,⟨Z2522,(R (R Z7632 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),Z3496,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u23 Z1167 23),(R (R Z5098 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1994,(R Z7119 u30 30),Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R (R (R Z7768 u28 28) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z5221,Z1351,Z1351⟩,⟨Z2196,(R (R Z7322 u16 16) u28 28),Z2196,Z2196⟩,(R Z2838 u87 87)⟩,⟨⟨Z812,(R (R Z4141 u14 14) u78 78),Z812,Z812⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6250 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3237,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1093 u93 93),(R (R Z4753 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u100 Z1873 100),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u100 Z1873 100),(R u100 Z1873 100)⟩,⟨(R u113 Z2554 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3575,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1213,(R (R Z5131 u14 14) u78 78),Z1213,Z1213⟩,⟨Z2043,(R Z7186 u16 16),Z2043,Z2043⟩,⟨Z2750,(R (R Z7814 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3817,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1387,Z5351,Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R (R Z7343 u16 16) u28 28),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2865 u64 64)⟩,⟨⟨Z883,(R (R Z4170 u14 14) u78 78),Z883,Z883⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z6464 u88 88),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2357 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨Z141,Z3339,Z141,Z141⟩,⟨Z1126,(R (R Z5057 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1890,(R (R Z6991 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3632,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1284,(R (R Z5166 u14 14) u78 78),Z1284,Z1284⟩,⟨(R Z2072 u36 36),(R Z7238 u28 28),(R Z2072 u36 36),(R Z2072 u36 36)⟩,⟨Z2774,(R (R Z7850 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3868,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1410,Z5484,Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u113 Z2934 113)⟩,⟨⟨Z933,(R (R Z4188 u14 14) u78 78),Z933,Z933⟩,⟨Z1625,(R Z6715 u16 16),Z1625,Z1625⟩,⟨(R Z2457 u16 16),(R (R Z7560 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3143 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,Z4430,Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6819 u28 28) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7600 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3437,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1153 23),(R (R Z5083 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1973,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1973,Z1973⟩,⟨(R u100 Z2670 100),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z384,Z3713,Z384,Z384⟩,⟨Z1339,(R (R Z5186 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2095,(R (R Z7297 u16 16) u28 28),Z2095,Z2095⟩,(R u23 Z2807 23)⟩,⟨⟨Z753,Z4048,Z753,Z753⟩,⟨(R u29 Z1478 29),Z5864,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2307 45),(R (R Z7425 u30 30) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2978⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3204,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z4644,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u43 Z1801 43),(R (R Z6877 u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),(R Z7639 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3528,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1172 23),(R (R Z5115 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2006,(R Z7142 u30 30),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7774 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨Z2202,(R Z7327 u16 16),Z2202,Z2202⟩,Z2843⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4149 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6296,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2325 109),(R Z7457 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3258 u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,(R (R Z4760 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u100 Z1877 100),Z6942,(R u100 Z1877 100),(R u100 Z1877 100)⟩,⟨(R u113 Z2558 113),(R Z7664 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3591,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1217,(R (R Z5135 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2048,(R Z7193 u30 30),Z2048,Z2048⟩,⟨Z2758,(R (R Z7826 u64 64) u128 128),Z2758,Z2758⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1391,Z5409,Z1391,Z1391⟩,⟨(R u107 Z2228 107),(R (R Z7356 u16 16) u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2872⟩,⟨⟨Z907,(R (R Z4174 u14 14) u78 78),Z907,Z907⟩,⟨(R u23 Z1590 23),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2363 109),(R Z7504 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3357,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1130,(R (R Z5063 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u109 Z1918 109),(R Z7003 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2633,(R Z7693 u28 28),Z2633,Z2633⟩⟩,⟨⟨Z353,Z3641,Z353,Z353⟩,⟨(R Z1302 u93 93),(R (R Z5170 u14 14) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2079,(R (R Z7248 u28 28) u30 30),Z2079,Z2079⟩,Z2778⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1441,Z5501,Z1441,Z1441⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2947⟩,⟨⟨(R u23 Z953 23),Z4240,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6763 u64 64) u128 128),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2474,(R (R Z7568 u28 28) u88 88),Z2474,Z2474⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1014 u28 28),Z4458,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1754 u36 36),(R Z6825 u88 88),(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2514 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3463,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1157 23),(R (R Z5087 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1982,(R (R Z7094 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u100 Z2674 100),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨Z392,Z3735,Z392,Z392⟩,⟨Z1343,(R (R Z5190 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2819⟩,⟨⟨Z764,(R (R Z4126 u14 14) u78 78),Z764,Z764⟩,⟨(R (R u29 Z1489 29) u30 30),Z6012,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2312 45),(R Z7434 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2984⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3208 u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z4692,Z1042,Z1042⟩,⟨(R u107 (R u100 Z1818 100) 107),Z6893,(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,⟨(R u49 Z2530 49),(R (R Z7646 u28 28) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3546,Z283,Z283⟩,⟨(R u23 Z1205 23),(R (R Z5121 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2020,Z7161,Z2020,Z2020⟩,⟨Z2734,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z463 12),Z3795,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1359,Z5269,Z1359,Z1359⟩,⟨Z2206,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2850⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4158 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,(R (R Z6346 u64 64) u128 128),Z1578,Z1578⟩,⟨Z2329,(R (R Z7482 u64 64) u128 128),Z2329,Z2329⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3263,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1105,(R (R Z4764 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u100 Z1882 100),(R Z6961 u28 28),(R u100 Z1882 100),(R u100 Z1882 100)⟩,⟨(R u49 Z2579 49),(R Z7674 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z320 23),Z3613,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1221,(R (R Z5150 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2053,(R Z7217 u28 28),Z2053,Z2053⟩,⟨Z2763,Z7837,Z2763,Z2763⟩⟩,⟨⟨(R u43 Z532 43),Z3858,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,Z5431,Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R (R Z7360 u16 16) u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2889 u88 88)⟩,⟨⟨Z923,(R (R Z4178 u14 14) u78 78),Z923,Z923⟩,⟨Z1605,(R (R (R Z6568 u28 28) u64 64) u128 128),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7513 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3378,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1140,(R (R Z5068 u14 14) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1931 109),(R (R Z7015 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2651 u36 36),(R Z7697 u30 30),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z359,Z3674,Z359,Z359⟩,⟨Z1307,(R (R Z5174 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2083,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2083,Z2083⟩,Z2782⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3880,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1448,Z5615,Z1448,Z1448⟩,⟨(R u107 Z2269 107),(R Z7401 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2957⟩,⟨⟨(R Z983 u87 87),Z4268,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1654,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1654,Z1654⟩,⟨Z2483,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2483,Z2483⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3183 u30 30),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z4476,Z1023,Z1023⟩,⟨(R u100 Z1769 100),(R Z6843 u28 28),(R u100 Z1769 100),(R u100 Z1769 100)⟩,⟨(R u113 Z2518 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z251,Z3488,Z251,Z251⟩,⟨(R u23 Z1161 23),(R (R Z5094 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1990,(R (R Z7109 u30 30) u88 88),Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z7763 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z402 u88 88),Z3758,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1347,Z5203,Z1347,Z1347⟩,⟨Z2175,(R Z7317 u16 16),Z2175,Z2175⟩,Z2834⟩,⟨⟨Z774,(R (R Z4137 u14 14) u78 78),Z774,Z774⟩,⟨Z1560,(R Z6170 u16 16),Z1560,Z1560⟩,⟨(R u109 Z2316 109),(R (R Z7444 u28 28) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2988⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3232 u64 64),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 (R u23 Z1056 23) 29),Z4724,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u100 Z1864 100),(R Z6917 u16 16),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2550 113),(R (R Z7650 u28 28) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3564,Z292,Z292⟩,⟨(R u23 Z1209 23),(R (R Z5125 u14 14) u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2028,(R Z7177 u16 16),Z2028,Z2028⟩,⟨Z2742,(R (R Z7802 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z495,Z3810,Z495,Z495⟩,⟨(R Z1382 u28 28),Z5344,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2216 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4166 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1582,(R Z6416 u30 30),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z7489 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,Z4801,Z1114,Z1114⟩,⟨(R u100 Z1886 100),(R (R Z6972 u28 28) u88 88),(R u100 Z1886 100),(R u100 Z1886 100)⟩,⟨(R u113 Z2605 113),(R Z7679 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z333,Z3617,Z333,Z333⟩,⟨(R u29 Z1261 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2063,(R (R Z7228 u28 28) u88 88),Z2063,Z2063⟩,⟨Z2770,Z7843,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z557 107),Z3862,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z5442,Z1404,Z1404⟩,⟨(R u107 Z2237 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u49 Z2902 49)⟩,⟨⟨Z929,(R (R Z4182 u14 14) u78 78),Z929,Z929⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7530 u28 28) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3395,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1144 u88 88),(R (R Z5072 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,(R (R Z7033 u64 64) u128 128),Z1955,Z1955⟩,⟨(R u100 Z2662 100),(R (R Z7711 u64 64) u128 128),(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨Z369,Z3683,Z369,Z369⟩,⟨Z1327,(R (R Z5178 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u100 Z2087 100),(R (R Z7271 u64 64) u128 128),(R u100 Z2087 100),(R u100 Z2087 100)⟩,Z2786⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3884,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1457,Z5647,Z1457,Z1457⟩,⟨(R u107 Z2274 107),(R Z7411 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2962⟩,⟨⟨(R Z988 u87 87),Z4296,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u49 Z2490 49),Z7584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 Z3108 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41991 ok41991)
