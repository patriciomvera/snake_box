import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29239 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 41453086) (lf 5637) (lf 5637)) (node (lf 16103756350602) (lf 11978426833950) (lf 16103756350602) (lf 16103756350602)) (node (lf 31864494789) (lf 27954552846) (lf 31864494789) (lf 31864494789)) (lf 34288293583)) (node (node (lf 3938827) (lf 21244165136) (lf 3938827) (lf 3938827)) (node (lf 47539861) (lf 23399022638) (lf 47539861) (lf 47539861)) (node (lf 124627) (lf 25545964586) (lf 124627) (lf 124627)) (lf 128635)) (node (node (lf 4463113) (lf 27690310686) (lf 4463113) (lf 4463113)) (node (lf 33873296052) (lf 8880231464079424) (lf 33873296052) (lf 33873296052)) (node (lf 6237280849675981850) (lf 8177093504442430) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 199555)) (node (node (lf 5155429569463331854) (lf 33870641206) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8036632260609156) (lf 58558532) (lf 8036632260609156) (lf 8036632260609156)) (lf 62245541) (lf 210255))) (node (node (node (lf 6836920372497540) (lf 53560908) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 89647) (lf 13215362741278) (lf 89647) (lf 89647)) (node (lf 14918913551) (lf 8175713477752852) (lf 14918913551) (lf 14918913551)) (lf 49421015120)) (node (node (lf 18427024513540) (lf 8947707548285968) (lf 18427024513540) (lf 18427024513540)) (node (lf 10911423350197270) (lf 17478134035502) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8600133718083732) (lf 31724722236) (lf 8600133718083732) (lf 8600133718083732)) (lf 13378667733366844)) (node (node (lf 47001235) (lf 49192) (lf 47001235) (lf 47001235)) (node (lf 8471207455) (lf 17345794863188) (lf 8471207455) (lf 8471207455)) (node (lf 25475669) (lf 17624997619822) (lf 25475669) (lf 25475669)) (lf 217375)) (node (node (lf 25461273) (lf 50393152) (lf 25461273) (lf 25461273)) (node (lf 14112033289) (lf 14527773581362) (lf 14112033289) (lf 14112033289)) (lf 119401) (lf 213345))) (node (node (node (lf 51718789) (lf 27431573544) (lf 51718789) (lf 51718789)) (node (lf 32128196239) (lf 14589766969374) (lf 32128196239) (lf 32128196239)) (node (lf 8389164252630158) (lf 67192868) (lf 8389164252630158) (lf 8389164252630158)) (lf 16271067733)) (node (node (lf 10615537167) (lf 23393754136) (lf 10615537167) (lf 10615537167)) (node (lf 50687669) (lf 14592713467956) (lf 50687669) (lf 50687669)) (node (lf 126675) (lf 67215440) (lf 126675) (lf 126675)) (lf 9024618900871388)) (node (node (lf 14592728181394) (lf 66672766) (lf 14592728181394) (lf 14592728181394)) (node (lf 34275679903) (lf 58533908) (lf 34275679903) (lf 34275679903)) (lf 114335) (lf 212277)) (node (node (lf 15691169481860) (lf 28508203086) (lf 15691169481860) (lf 15691169481860)) (node (lf 31325522569) (lf 34420663912) (lf 31325522569) (lf 31325522569)) (lf 62773995) (lf 218023))) (node (node (node (lf 5509489161) (lf 26894712904) (lf 5509489161) (lf 5509489161)) (node (lf 16654588003474) (lf 25786610728) (lf 16654588003474) (lf 16654588003474)) (node (lf 21273105) (lf 25276479526) (lf 21273105) (lf 21273105)) (lf 126583)) (node (node (lf 27824823943) (lf 7472301445513240) (lf 27824823943) (lf 27824823943)) (node (lf 5660817894048293914) (lf 8951423500331062) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31765065) (lf 8317829383233586) (lf 31765065) (lf 31765065)) (lf 34560925375)) (node (node (lf 78361) (lf 26890768436) (lf 78361) (lf 78361)) (node (lf 102083) (lf 15971281588260) (lf 102083) (lf 102083)) (lf 120515) (lf 209815)) (node (node (lf 14103629349) (lf 12390725865502) (lf 14103629349) (lf 14103629349)) (node (lf 53843595) (lf 67178504) (lf 53843595) (lf 53843595)) (lf 34019333837) (lf 210303)))) (node (node (node (node (lf 75397) (lf 88227) (lf 75397) (lf 75397)) (node (lf 25412589197) (lf 7471477617092638) (lf 25412589197) (lf 25412589197)) (node (lf 31864494733) (lf 6274108103346196) (lf 31864494733) (lf 31864494733)) (lf 32138698415)) (node (node (lf 44898955) (lf 24196966416) (lf 44898955) (lf 44898955)) (node (lf 32930883221) (lf 17478951435316) (lf 32930883221) (lf 32930883221)) (node (lf 6128983214411523140) (lf 8175853869497386) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66976507)) (node (node (lf 28089589385) (lf 33864349726) (lf 28089589385) (lf 28089589385)) (node (lf 8740697647) (lf 14594330372160) (lf 8740697647) (lf 8740697647)) (node (lf 128733) (lf 17624985036862) (lf 128733) (lf 128733)) (lf 198925)) (node (node (lf 15281266963606) (lf 53516346) (lf 15281266963606) (lf 15281266963606)) (node (lf 27038279) (lf 61974124) (lf 27038279) (lf 27038279)) (lf 8601235784829092) (lf 212309))) (node (node (node (lf 9705989) (lf 55674452) (lf 9705989) (lf 9705989)) (node (lf 14910510607) (lf 21237888030) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485730830) (lf 17620142170132) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 30729779)) (node (node (lf 23257750149) (lf 13213492084752) (lf 23257750149) (lf 23257750149)) (node (lf 50163379) (lf 17340694589486) (lf 50163379) (lf 50163379)) (node (lf 45591) (lf 27967135806) (lf 45591) (lf 45591)) (lf 34560407229)) (node (node (lf 11415071237) (lf 45701166) (lf 11415071237) (lf 11415071237)) (node (lf 17062194735) (lf 58527752) (lf 17062194735) (lf 17062194735)) (lf 32815701) (lf 204069)) (node (node (lf 22051) (lf 27701320776) (lf 22051) (lf 22051)) (node (lf 5912387943877871624) (lf 34418287666) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 31773257) (lf 220075))) (node (node (node (lf 10231303) (lf 51206202) (lf 10231303) (lf 10231303)) (node (lf 16380782793870) (lf 17475986571294) (lf 16380782793870) (lf 16380782793870)) (node (lf 13040393805) (lf 8175715625236516) (lf 13040393805) (lf 13040393805)) (lf 34021435093)) (node (node (lf 23526186635) (lf 25809682456) (lf 23526186635) (lf 23526186635)) (node (lf 25817606296) (lf 17478939361332) (lf 25817606296) (lf 25817606296)) (node (lf 114327) (lf 67227752) (lf 114327) (lf 114327)) (lf 8918858818762940)) (node (node (lf 8139287) (lf 25815449646) (lf 8139287) (lf 8139287)) (node (lf 17480567053470) (lf 15971277393940) (lf 17480567053470) (lf 17480567053470)) (lf 58987) (lf 210231)) (node (node (lf 7394316839) (lf 34145369166) (lf 7394316839) (lf 7394316839)) (node (lf 31329718921) (lf 34423815796) (lf 31329718921) (lf 31329718921)) (lf 65920747) (lf 213369))) (node (node (node (lf 20573393543) (lf 14595952257100) (lf 20573393543) (lf 20573393543)) (node (lf 15719492147) (lf 14594320924712) (lf 15719492147) (lf 15719492147)) (node (lf 25469457) (lf 32792700966) (lf 25469457) (lf 25469457)) (lf 66973427)) (node (node (lf 7258857692533894) (lf 14588955371544) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8740173365) (lf 8954172279420982) (lf 8740173365) (lf 8740173365)) (node (lf 56994457) (lf 17624981891122) (lf 56994457) (lf 56994457)) (lf 34290392767)) (node (node (lf 40185481) (lf 47235124) (lf 40185481) (lf 40185481)) (node (lf 5840188786643076100) (lf 55397414) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 8530729332999330) (lf 219457)) (node (node (lf 20354934524936) (lf 13765120643102) (lf 20354934524936) (lf 20354934524936)) (node (lf 105037) (lf 17617723096072) (lf 105037) (lf 105037)) (lf 34019330733) (lf 217471)))) (node (node (node (node (lf 75399) (lf 47793718) (lf 75399) (lf 75399)) (node (lf 31859235493) (lf 12528166399006) (lf 31859235493) (lf 31859235493)) (node (lf 7754883078391948) (lf 17614236567572) (lf 7754883078391948) (lf 7754883078391948)) (lf 16455422287022)) (node (node (lf 53288587) (lf 26881331216) (lf 53288587) (lf 53288587)) (node (lf 47532693) (lf 34136456312) (lf 47532693) (lf 47532693)) (node (lf 29181184661) (lf 31185227826) (lf 29181184661) (lf 29181184661)) (lf 66975467)) (node (node (lf 14313150027912) (lf 47212584) (lf 14313150027912) (lf 14313150027912)) (node (lf 8740695583) (lf 7473269960645704) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 17623375990852) (lf 108235) (lf 108235)) (lf 197903)) (node (node (lf 8139281) (lf 61498) (lf 8139281) (lf 8139281)) (node (lf 60658375) (lf 64071284) (lf 60658375) (lf 60658375)) (lf 61198023) (lf 210263))) (node (node (node (lf 37032581) (lf 99936) (lf 37032581) (lf 37032581)) (node (lf 25681548967) (lf 13765133242398) (lf 25681548967) (lf 25681548967)) (node (lf 32132931215) (lf 17624974026772) (lf 32132931215) (lf 32132931215)) (lf 64874163)) (node (node (lf 11839114384516) (lf 7191375148781584) (lf 11839114384516) (lf 11839114384516)) (node (lf 50163367) (lf 8949361647578164) (lf 50163367) (lf 50163367)) (node (lf 60951) (lf 32798992446) (lf 60951) (lf 60951)) (lf 34560404205)) (node (node (lf 24333593235) (lf 50419776) (lf 24333593235) (lf 24333593235)) (node (lf 25954184863) (lf 58529804) (lf 25954184863) (lf 25954184863)) (lf 66435789) (lf 214313)) (node (node (lf 87715) (lf 33875359816) (lf 87715) (lf 87715)) (node (lf 31327621831) (lf 16797532219452) (lf 31327621831) (lf 31327621831)) (lf 31333140680) (lf 203117))) (node (node (node (lf 52236935) (lf 14044991363118) (lf 52236935) (lf 52236935)) (node (lf 15450533427) (lf 12392873352232) (lf 15450533427) (lf 15450533427)) (node (lf 10892382737) (lf 7331840444631076) (lf 10892382737) (lf 10892382737)) (lf 34021427893)) (node (node (lf 27821153927) (lf 28494047256) (lf 27821153927) (lf 27821153927)) (node (lf 50424984) (lf 17341768299574) (lf 50424984) (lf 50424984)) (node (lf 8670640303869078) (lf 67233908) (lf 8670640303869078) (lf 8670640303869078)) (lf 13449173917023294)) (node (node (lf 41759383) (lf 28499814446) (lf 41759383) (lf 41759383)) (node (lf 17071677) (lf 55396388) (lf 17071677) (lf 17071677)) (lf 124645) (lf 220471)) (node (node (lf 31052357287) (lf 34146942036) (lf 31052357287) (lf 31052357287)) (node (lf 8177644761352328) (lf 6274106492733448) (lf 8177644761352328) (lf 8177644761352328)) (lf 61707947) (lf 219513))) (node (node (node (lf 27015844485) (lf 17482178690124) (lf 27015844485) (lf 27015844485)) (node (lf 8201194005) (lf 14595931543592) (lf 8201194005) (lf 8201194005)) (node (lf 28105347729) (lf 17616120341542) (lf 28105347729) (lf 28105347729)) (lf 64868023)) (node (node (lf 7259959083209862) (lf 45169694) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 21723960603700) (lf 28479367226) (lf 21723960603700) (lf 21723960603700)) (node (lf 47691) (lf 17617736727612) (lf 47691) (lf 47691)) (lf 9024755801373886)) (node (node (lf 14863981684872) (lf 47739958) (lf 14863981684872) (lf 14863981684872)) (node (lf 27567426181) (lf 58545194) (lf 27567426181) (lf 27567426181)) (lf 30722597) (lf 206149)) (node (node (lf 10492234943714850) (lf 21231587358) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5984022775292528652) (lf 27954028556) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 17349179197612) (lf 51191824)))) (node (node (node (node (lf 83595) (lf 50415168) (lf 83595) (lf 83595)) (node (lf 16243074880676) (lf 12528176360478) (lf 16243074880676) (lf 16243074880676)) (node (lf 8318658068973708) (lf 67184660) (lf 8318658068973708) (lf 8318658068973708)) (lf 29153873)) (node (node (lf 72205) (lf 37797904) (lf 72205) (lf 72205)) (node (lf 32930876053) (lf 12530330135598) (lf 32930876053) (lf 32930876053)) (node (lf 8600134121530564) (lf 25550683196) (lf 8600134121530564) (lf 8600134121530564)) (lf 16807934525)) (node (node (lf 13380115) (lf 52465704) (lf 13380115) (lf 13380115)) (node (lf 17062723103) (lf 14596209420366) (lf 17062723103) (lf 17062723103)) (node (lf 104091) (lf 17624989755472) (lf 104091) (lf 104091)) (lf 205077)) (node (node (lf 25443857) (lf 27430787136) (lf 25443857) (lf 25443857)) (node (lf 60657287) (lf 14525089216562) (lf 60657287) (lf 60657287)) (lf 62770855) (lf 210267))) (node (node (node (lf 39131781) (lf 66160252) (lf 39131781) (lf 39131781)) (node (lf 32128196267) (lf 8880501778585630) (lf 32128196267) (lf 32128196267)) (node (lf 32132402831) (lf 25544391716) (lf 32132402831) (lf 32132402831)) (lf 16271074901)) (node (node (lf 14041896524420) (lf 14175564766224) (lf 14041896524420) (lf 14041896524420)) (node (lf 64843431) (lf 13218330214452) (lf 64843431) (lf 64843431)) (node (lf 111303) (lf 67209284) (lf 111303) (lf 111303)) (lf 34021432029)) (node (node (lf 28628560517) (lf 55662676) (lf 28628560517) (lf 28628560517)) (node (lf 34276212383) (lf 34415122444) (lf 34276212383) (lf 34276212383)) (lf 65119) (lf 199979)) (node (node (lf 10280715586651140) (lf 53526604) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 31327621829) (lf 16797532743742) (lf 31327621829) (lf 31327621829)) (lf 61197512) (lf 205711))) (node (node (node (lf 43855495) (lf 13770118172736) (lf 43855495) (lf 43855495)) (node (lf 12531150963858) (lf 13218315528232) (lf 12531150963858) (lf 12531150963858)) (node (lf 13040392777) (lf 17623367602212) (lf 13040392777) (lf 13040392777)) (lf 17350255036596)) (node (node (lf 23529856651) (lf 34131213336) (lf 23529856651) (lf 23529856651)) (node (lf 8202774059) (lf 14043226085430) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 8597929972496434) (lf 23374361) (lf 23374361)) (lf 34560931567)) (node (node (lf 48049811) (lf 34136980526) (lf 48049811) (lf 48049811)) (node (lf 67470013) (lf 14525085546532) (lf 67470013) (lf 67470013)) (lf 124647) (lf 198973)) (node (node (lf 15828877395078) (lf 66123896) (lf 15828877395078) (lf 15828877395078)) (node (lf 20748875) (lf 25268615176) (lf 20748875) (lf 20748875)) (lf 32823909) (lf 212349))) (node (node (node (lf 13763258682500) (lf 51179616) (lf 13763258682500) (lf 13763258682500)) (node (lf 10840916898629652) (lf 31506472) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 28105085072) (lf 17617730960422) (lf 28105085072) (lf 28105085072)) (lf 25854794590296)) (node (node (lf 10876100109) (lf 41448478) (lf 10876100109) (lf 10876100109)) (node (lf 34007775925) (lf 7191381591232576) (lf 34007775925) (lf 34007775925)) (node (lf 63059) (lf 17623373893692) (lf 63059) (lf 63059)) (lf 34560669888)) (node (node (lf 41760395) (lf 27696602166) (lf 41760395) (lf 41760395)) (node (lf 28642216581) (lf 58554428) (lf 28642216581) (lf 28642216581)) (lf 61196997) (lf 218441)) (node (node (lf 31587130027) (lf 6415534129699870) (lf 31587130027) (lf 31587130027)) (node (lf 28105348749) (lf 17624166620172) (lf 28105348749) (lf 28105348749)) (lf 33349167) (lf 14040690628632))))) (node (node (node (node (node (lf 9733) (lf 51199006) (lf 9733) (lf 9733)) (node (lf 25412589221) (lf 8948808938970142) (lf 25412589221) (lf 25412589221)) (node (lf 28105345677) (lf 67181582) (lf 28105345677) (lf 28105345677)) (lf 34288293551)) (node (node (lf 11278859) (lf 37769232) (lf 11278859) (lf 11278859)) (node (lf 64318131) (lf 23399034926) (lf 64318131) (lf 64318131)) (node (lf 108179) (lf 67195946) (lf 108179) (lf 108179)) (lf 33356411)) (node (node (lf 10876099081) (lf 28495620126) (lf 10876099081) (lf 10876099081)) (node (lf 33872505004) (lf 8950600208781376) (lf 33872505004) (lf 33872505004)) (node (lf 114397) (lf 17620153180222) (lf 114397) (lf 114397)) (lf 209815)) (node (node (lf 21381328527) (lf 34139077686) (lf 21381328527) (lf 21381328527)) (node (lf 8036632797480068) (lf 55418960) (lf 8036632797480068) (lf 8036632797480068)) (lf 64342725) (lf 215375))) (node (node (node (lf 3412485) (lf 53577292) (lf 3412485) (lf 3412485)) (node (lf 8468059687) (lf 14039999607838) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853485732934) (lf 8597925945964564) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 49421013072)) (node (node (lf 23257750155) (lf 17474107494416) (lf 23257750155) (lf 23257750155)) (node (lf 10915272581735462) (lf 13217518616622) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 45651) (lf 31993158716) (lf 45651) (lf 45651)) (lf 13378667731269692)) (node (node (lf 47003283) (lf 61480) (lf 47003283) (lf 47003283)) (node (lf 17062196783) (lf 33855434848) (lf 17062196783) (lf 17062196783)) (lf 25475661) (lf 218399)) (node (node (lf 25461265) (lf 33873262656) (lf 25461265) (lf 25461265)) (node (lf 5912387943877872708) (lf 16246163167282) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 31773287) (lf 215393))) (node (node (node (lf 51726981) (lf 23399056942) (lf 51726981) (lf 51726981)) (node (lf 13080233331854) (lf 8881051534403614) (lf 13080233331854) (lf 13080233331854)) (node (lf 8389164117101710) (lf 6626916047021092) (lf 8389164117101710) (lf 8389164117101710)) (lf 16271059509)) (node (node (lf 4865508142411944966) (lf 24199063576) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 48065177) (lf 8881054487193652) (lf 48065177) (lf 48065177)) (node (lf 108183) (lf 31736256616) (lf 108183) (lf 108183)) (lf 9024618900871356)) (node (node (lf 14592727393412) (lf 24204830766) (lf 14592727393412) (lf 14592727393412)) (node (lf 13219822918814) (lf 14523739169812) (lf 13219822918814) (lf 13219822918814)) (lf 25475665) (lf 214325)) (node (node (lf 15692243223684) (lf 54050894) (lf 15692243223684) (lf 15692243223684)) (node (lf 31329723081) (lf 16799283079276) (lf 31329723081) (lf 31329723081)) (lf 65919723) (lf 219505))) (node (node (node (lf 9808650761) (lf 26894725192) (lf 9808650761) (lf 9808650761)) (node (lf 92725) (lf 25195560) (lf 92725) (lf 92725)) (node (lf 25469513) (lf 25544916006) (lf 25469513) (lf 25469513)) (lf 33354359)) (node (node (lf 27829018247) (lf 13214572118040) (lf 27829018247) (lf 27829018247)) (node (lf 5660817894048289818) (lf 24459132982) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23368217) (lf 17620150034482) (lf 23368217) (lf 23368217)) (lf 34291445487)) (node (node (lf 6564361) (lf 27427641396) (lf 6564361) (lf 6564361)) (node (lf 104131) (lf 16797525927972) (lf 104131) (lf 104131)) (lf 120483) (lf 211265)) (node (node (lf 14103629321) (lf 12528165343262) (lf 14103629321) (lf 14103629321)) (node (lf 54367883) (lf 6626912288924680) (lf 54367883) (lf 54367883)) (lf 34019333805) (lf 211867)))) (node (node (node (node (lf 83589) (lf 100012) (lf 83589) (lf 83589)) (node (lf 31859235499) (lf 12390737405982) (lf 31859235499) (lf 31859235499)) (node (lf 31863442061) (lf 6625951826855956) (lf 31863442061) (lf 31863442061)) (lf 34288279215)) (node (node (lf 53287563) (lf 24465402896) (lf 53287563) (lf 53287563)) (node (lf 49638053) (lf 27693980730) (lf 49638053) (lf 49638053)) (node (lf 6128138514200037396) (lf 25279625266) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66451187)) (node (node (lf 28089588361) (lf 34132786206) (lf 28089588361) (lf 28089588361)) (node (lf 8740697631) (lf 8881056097806400) (lf 8740697631) (lf 8740697631)) (node (lf 113307) (lf 8177094309748804) (lf 113307) (lf 113307)) (lf 203021)) (node (node (lf 15281266963598) (lf 54041658) (lf 15281266963598) (lf 15281266963598)) (node (lf 27041351) (lf 61980268) (lf 27041351) (lf 27041351)) (lf 29150759) (lf 214357))) (node (node (node (lf 18094597) (lf 49187) (lf 18094597) (lf 18094597)) (node (lf 14914706983) (lf 17338547074078) (lf 14914706983) (lf 14914706983)) (node (lf 28105873039) (lf 8600949602963476) (lf 28105873039) (lf 28105873039)) (lf 64875251)) (node (node (lf 27552717445) (lf 13213498376208) (lf 27552717445) (lf 27552717445)) (node (lf 48064167) (lf 7471618008837172) (lf 48064167) (lf 48064167)) (node (lf 42567) (lf 31188373566) (lf 42567) (lf 42567)) (lf 34023009005)) (node (node (lf 11422413333) (lf 47274036) (lf 11422413333) (lf 11422413333)) (node (lf 17062194719) (lf 34415120392) (lf 17062194719) (lf 17062194719)) (lf 32815693) (lf 207141)) (node (node (lf 26147) (lf 28506630216) (lf 26147) (lf 26147)) (node (lf 28104298181) (lf 13081955302460) (lf 28104298181) (lf 28104298181)) (lf 31773225) (lf 221537))) (node (node (node (lf 37556871) (lf 45172344) (lf 37556871) (lf 37556871)) (node (lf 16380782791822) (lf 17338547105822) (lf 16380782791822) (lf 16380782791822)) (node (lf 21274189) (lf 8597928093448228) (lf 21274189) (lf 21274189)) (lf 34021435061)) (node (node (lf 27821153931) (lf 26883428376) (lf 27821153931) (lf 27821153931)) (node (lf 50425012) (lf 13218583966774) (lf 50425012) (lf 50425012)) (node (lf 126663) (lf 32005741676) (lf 126663) (lf 126663)) (lf 9024618093459644)) (node (node (lf 14430743) (lf 26889195566) (lf 14430743) (lf 14430743)) (node (lf 8950050333482142) (lf 16246155302932) (lf 8950050333482142) (lf 8950050333482142)) (lf 6381115388755739682) (lf 213303)) (node (node (lf 13838864935) (lf 55623764) (lf 13838864935) (lf 13838864935)) (node (lf 8177645701663940) (lf 18826139656) (lf 8177645701663940) (lf 8177645701663940)) (lf 62772939) (lf 214393))) (node (node (node (lf 27015844487) (lf 14595960645708) (lf 27015844487) (lf 27015844487)) (node (lf 7126927893) (lf 25795002408) (lf 7126927893) (lf 7126927893)) (node (lf 28105874121) (lf 67193894) (lf 28105874121) (lf 28105874121)) (lf 64874167)) (node (node (lf 7259957204161670) (lf 14588961663000) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16794286651) (lf 17480549957690) (lf 16794286651) (lf 16794286651)) (node (lf 56988313) (lf 7331431348993084) (lf 56988313) (lf 56988313)) (lf 9024756340350174)) (node (node (lf 40184457) (lf 47247412) (lf 40184457) (lf 40184457)) (node (lf 5840189336398889988) (lf 58543142) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 27576869) (lf 220481)) (node (node (lf 20354934523912) (lf 14039999598622) (lf 20354934523912) (lf 20354934523912)) (node (lf 14649955909) (lf 19095624716) (lf 14649955909) (lf 14649955909)) (lf 31869737645) (lf 219519)))) (node (node (node (node (lf 83591) (lf 51211318) (lf 83591) (lf 83591)) (node (lf 31855037069) (lf 6767927609027614) (lf 31855037069) (lf 31855037069)) (node (lf 8317833031813260) (lf 23929578516) (lf 8317833031813260) (lf 8317833031813260)) (lf 17486886575278)) (node (node (lf 44906123) (lf 27418204176) (lf 44906123) (lf 44906123)) (node (lf 64318117) (lf 12392884889646) (lf 64318117) (lf 64318117)) (node (lf 32940337813) (lf 31990537266) (lf 32940337813) (lf 32940337813)) (lf 17488635880682)) (node (node (lf 27955371148) (lf 47737896) (lf 27955371148) (lf 27955371148)) (node (lf 17062723127) (lf 14595397822536) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 17623379136592) (lf 128723) (lf 128723)) (lf 200975)) (node (node (lf 17055257) (lf 66123834) (lf 17055257) (lf 17055257)) (node (lf 52792967) (lf 64077428) (lf 52792967) (lf 52792967)) (lf 61197991) (lf 213335))) (node (node (node (lf 39129733) (lf 83576) (lf 39129733) (lf 39129733)) (node (lf 23533014671) (lf 7262020650440734) (lf 23533014671) (lf 23533014671)) (node (lf 32132404935) (lf 22323153956) (lf 32132404935) (lf 32132404935)) (lf 65922739)) (node (node (lf 14038137640068) (lf 13763247902736) (lf 14038137640068) (lf 14038137640068)) (node (lf 50163351) (lf 24184386612) (lf 50163351) (lf 50163351)) (node (lf 6165082517612825622) (lf 67206206) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34560404157)) (node (node (lf 28628560531) (lf 52516936) (lf 28628560531) (lf 28628560531)) (node (lf 34276212407) (lf 14523737072652) (lf 34276212407) (lf 34276212407)) (lf 33880910028) (lf 216361)) (node (node (lf 91811) (lf 34143796296) (lf 91811) (lf 91811)) (node (lf 28104298121) (lf 34418292796) (lf 28104298121) (lf 28104298121)) (lf 61197540) (lf 207213))) (node (node (node (lf 39657095) (lf 14594747181102) (lf 39657095) (lf 39657095)) (node (lf 5516420955041973266) (lf 12530312829992) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 25469519) (lf 8317827504185380) (lf 25469519) (lf 25469519)) (lf 34021419701)) (node (node (lf 23529857679) (lf 39895064) (lf 23529857679) (lf 23529857679)) (node (lf 50423960) (lf 17479207777334) (lf 50423960) (lf 50423960)) (node (lf 25473621) (lf 6697973865543730) (lf 25473621) (lf 25473621)) (lf 13449173914926142)) (node (node (lf 40185479) (lf 45662254) (lf 40185479) (lf 40185479)) (node (lf 42966744124) (lf 58542116) (lf 42966744124) (lf 42966744124)) (lf 117443) (lf 210235)) (node (node (lf 31050256007) (lf 61536) (lf 31050256007) (lf 31050256007)) (node (lf 8177645701663880) (lf 6625950216243208) (lf 8177645701663880) (lf 8177645701663880)) (lf 8812479994762410) (lf 221561))) (node (node (node (lf 27017941637) (lf 27700019278) (lf 27017941637) (lf 27017941637)) (node (lf 15719492133) (lf 27405621288) (lf 15719492133) (lf 15719492133)) (node (lf 28105611464) (lf 6697972254930982) (lf 28105611464) (lf 28105611464)) (lf 17487962426550)) (node (node (lf 74257) (lf 23395327006) (lf 74257) (lf 74257)) (node (lf 11126791401141300) (lf 31506490) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 63069) (lf 8177093236006972) (lf 63069) (lf 63069)) (lf 8989227831901374)) (node (node (lf 79387) (lf 25817546806) (lf 79387) (lf 79387)) (node (lf 30791799493) (lf 55403570) (lf 30791799493) (lf 30791799493)) (lf 26511909) (lf 209221)) (node (node (lf 10492233332311050) (lf 21237878814) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5984586550283113484) (lf 67180556) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 16317982808236) (lf 42807320)))) (node (node (node (node (lf 99979) (lf 51216448) (lf 99979) (lf 99979)) (node (lf 16241060825228) (lf 12528182651934) (lf 16241060825228) (lf 16241060825228)) (node (lf 106063) (lf 6626913899537428) (lf 106063) (lf 106063)) (lf 29151825)) (node (node (lf 18418970661892) (lf 37810192) (lf 18418970661892) (lf 18418970661892)) (node (lf 8597930391455892) (lf 8949360842271790) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 7755433910044820) (lf 26355992636) (lf 7755433910044820) (lf 7755433910044820)) (lf 16805837373)) (node (node (lf 39660179) (lf 53516328) (lf 39660179) (lf 39660179)) (node (lf 8471211567) (lf 27680358478) (lf 8471211567) (lf 8471211567)) (node (lf 128667) (lf 17623922301032) (lf 128667) (lf 128667)) (lf 218393)) (node (node (lf 25461279) (lf 27699223616) (lf 25461279) (lf 25461279)) (node (lf 8106588688450694) (lf 15349722937394) (lf 8106588688450694) (lf 8106588688450694)) (lf 64868007) (lf 212315))) (node (node (node (lf 43326085) (lf 66668158) (lf 43326085) (lf 43326085)) (node (lf 32123999887) (lf 14177450105886) (lf 32123999887) (lf 32123999887)) (node (lf 8389164252632262) (lf 27960320036) (lf 8389164252632262) (lf 8389164252632262)) (lf 16271074869)) (node (node (lf 73231) (lf 21246262296) (lf 73231) (lf 73231)) (node (lf 25683650215) (lf 8879680097648692) (lf 25683650215) (lf 25683650215)) (node (lf 126681) (lf 31193092176) (lf 126681) (lf 126681)) (lf 34021431997)) (node (node (lf 28635902613) (lf 88160) (lf 28635902613) (lf 28635902613)) (node (lf 25683648159) (lf 58530830) (lf 25683648159) (lf 25683648159)) (lf 48671) (lf 197939)) (node (node (lf 24338844293) (lf 53538892) (lf 24338844293) (lf 24338844293)) (node (lf 28104297097) (lf 16795923703876) (lf 28104297097) (lf 28104297097)) (lf 61196488) (lf 211313))) (node (node (node (lf 52252295) (lf 14045667956808) (lf 52252295) (lf 52252295)) (node (lf 16654588274338) (lf 24184383528) (lf 16654588274338) (lf 16654588274338)) (node (lf 21273161) (lf 17624978221092) (lf 21273161) (lf 21273161)) (lf 17350255028404)) (node (node (lf 27824823947) (lf 12527361092632) (lf 27824823947) (lf 27824823947)) (node (lf 8202774043) (lf 14180665039926) (lf 8202774043) (lf 8202774043)) (node (lf 25473609) (lf 17617465669682) (lf 25473609) (lf 25473609)) (lf 34560931519)) (node (node (lf 41758343) (lf 24474840116) (lf 41758343) (lf 41758343)) (node (lf 34410429628) (lf 15349719267364) (lf 34410429628) (lf 34410429628)) (lf 118467) (lf 203069)) (node (node (lf 15829951136902) (lf 66649208) (lf 15829951136902) (lf 15829951136902)) (node (lf 28089931) (lf 25537051656) (lf 28089931) (lf 28089931)) (lf 28625485) (lf 213919))) (node (node (node (lf 13764332424324) (lf 33874049120) (lf 13764332424324) (lf 13764332424324)) (node (lf 10844766129644564) (lf 33855422504) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 43603) (lf 17620146888742) (lf 43603) (lf 43603)) (lf 13237654830239832)) (node (node (lf 4464137) (lf 25811255326) (lf 4464137) (lf 4464137)) (node (lf 34007775917) (lf 7472856570040384) (lf 34007775917) (lf 34007775917)) (node (lf 63051) (lf 17624179203132) (lf 63051) (lf 63051)) (lf 34560669888)) (node (node (lf 21247108234) (lf 28501911606) (lf 21247108234) (lf 21247108234)) (node (lf 8036632798268098) (lf 55409726) (lf 8036632798268098) (lf 8036632798268098)) (lf 61196965) (lf 211277)) (node (node (lf 11980319310986) (lf 11978410581022) (lf 11980319310986) (lf 11980319310986)) (node (lf 27567950477) (lf 17624971929612) (lf 27567950477) (lf 27567950477)) (lf 29138479) (lf 21917384728))))) (node (node (node (node (node (lf 69253) (lf 83496) (lf 69253) (lf 69253)) (node (lf 23264578189) (lf 7190002638284830) (lf 23264578189) (lf 23264578189)) (node (lf 31867642573) (lf 17617456232462) (lf 31867642573) (lf 31867642573)) (lf 34288291535)) (node (node (lf 37558923) (lf 45162512) (lf 37558923) (lf 37558923)) (node (lf 32932981427) (lf 13768099663924) (lf 32932981427) (lf 32932981427)) (node (lf 109141) (lf 8175716430542890) (lf 109141) (lf 109141)) (lf 32831035)) (node (node (lf 19499129481) (lf 41467934) (lf 19499129481) (lf 19499129481)) (node (lf 97855) (lf 14182007217216) (lf 97855) (lf 97855)) (node (lf 113363) (lf 17623374417982) (lf 113363) (lf 113363)) (lf 220075)) (node (node (lf 25677346447) (lf 50364474) (lf 25677346447) (lf 25677346447)) (node (lf 101959) (lf 60925544) (lf 101959) (lf 101959)) (lf 64342693) (lf 216399))) (node (node (node (lf 9703941) (lf 54101582) (lf 9703941) (lf 9703941)) (node (lf 14910510631) (lf 14177439085598) (lf 14910510631) (lf 14910510631)) (node (lf 6020121941324106766) (lf 17617457805332) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 49420488784)) (node (node (lf 27552717451) (lf 7050087903559696) (lf 27552717451) (lf 27552717451)) (node (lf 10915272581735446) (lf 8950048037044270) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 45639) (lf 32798468156) (lf 45639) (lf 45639)) (lf 13378666925963324)) (node (node (lf 7400970914441363) (lf 66123816) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062196767) (lf 34124394592) (lf 17062196767) (lf 17062196767)) (lf 32817757) (lf 220447)) (node (node (lf 18979) (lf 34141699136) (lf 18979) (lf 18979)) (node (lf 5912387942937561096) (lf 16797529598002) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 31773285) (lf 217441))) (node (node (node (lf 6907426824589445) (lf 26219730996) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 16380782793894) (lf 21237907486) (lf 16380782793894) (lf 16380782793894)) (node (lf 107089) (lf 8597240898675748) (lf 107089) (lf 107089)) (lf 16807938645)) (node (node (lf 4866635143709728266) (lf 24467500056) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 50687641) (lf 24190697524) (lf 50687641) (lf 50687641)) (node (lf 114375) (lf 32004693096) (lf 114375) (lf 114375)) (lf 9024618900863164)) (node (node (lf 14592728181380) (lf 24473267246) (lf 14592728181380) (lf 14592728181380)) (node (lf 17480567057582) (lf 14525081352212) (lf 17480567057582) (lf 17480567057582)) (lf 12391577405141072) (lf 219445)) (node (node (lf 8034429470852228) (lf 54063182) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 29180138121) (lf 34422236782) (lf 29180138121) (lf 29180138121)) (lf 62248651) (lf 203659))) (node (node (node (lf 9808654857) (lf 17481641819208) (lf 9808654857) (lf 9808654857)) (node (lf 8201201189) (lf 34124362792) (lf 8201201189) (lf 8201201189)) (node (lf 13040390673) (lf 27960844326) (lf 13040390673) (lf 13040390673)) (lf 31780407)) (node (node (lf 27829026447) (lf 8879676339552280) (lf 27829026447) (lf 27829026447)) (node (lf 5660817893911712794) (lf 17341768319030) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 31765017) (lf 17623371272242) (lf 31765017) (lf 31765017)) (lf 34291445439)) (node (node (lf 9857674860046344) (lf 27696077876) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 100933) (lf 34415134756) (lf 100933) (lf 100933)) (lf 124611) (lf 213313)) (node (node (lf 14103628297) (lf 21221625886) (lf 14103628297) (lf 14103628297)) (node (lf 61707915) (lf 8597237140579336) (lf 61707915) (lf 61707915)) (lf 31871310509) (lf 213375)))) (node (node (node (node (lf 99973) (lf 47269428) (lf 99973) (lf 99973)) (node (lf 31855040141) (lf 12390743697438) (lf 31855040141) (lf 31855040141)) (node (lf 31867640461) (lf 8174064210298900) (lf 31867640461) (lf 31867640461)) (lf 17486886587598)) (node (node (lf 40705675) (lf 37778448) (lf 40705675) (lf 40705675)) (node (lf 49638037) (lf 45150266) (lf 49638037) (lf 49638037)) (node (lf 6128983214411523092) (lf 25548061746) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66451179)) (node (node (lf 19498866824) (lf 88104) (lf 19498866824) (lf 19498866824)) (node (lf 17062723131) (lf 17343110508608) (lf 17062723131) (lf 17062723131)) (node (lf 128735) (lf 8317831799152708) (lf 128735) (lf 128735)) (lf 206093)) (node (node (lf 15281266961550) (lf 55617594) (lf 15281266961550) (lf 15281266961550)) (node (lf 20745735) (lf 62498414) (lf 20745735) (lf 20745735)) (lf 62771943) (lf 217429))) (node (node (node (lf 9710085) (lf 83552) (lf 9710085) (lf 9710085)) (node (lf 14910508559) (lf 17475986551838) (lf 14910508559) (lf 14910508559)) (node (lf 32132931271) (lf 17623363407892) (lf 32132931271) (lf 32132931271)) (lf 65923827)) (node (node (lf 27560059533) (lf 8879675265810448) (lf 27560059533) (lf 27560059533)) (node (lf 48064151) (lf 12531129150516) (lf 48064151) (lf 48064151)) (node (lf 60999) (lf 31725246526) (lf 60999) (lf 60999)) (lf 34023008957)) (node (node (lf 9714463336047620) (lf 47798326) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 17062190623) (lf 14519710525452) (lf 17062190623) (lf 17062190623)) (lf 58043085) (lf 208165)) (node (node (lf 84643) (lf 52478024) (lf 84643) (lf 84643)) (node (lf 31325523653) (lf 14526165583932) (lf 31325523653) (lf 31325523653)) (lf 27562537) (lf 200035))) (node (node (node (lf 39654023) (lf 51206264) (lf 39654023) (lf 39654023)) (node (lf 91699) (lf 8954169058195486) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 17617461999652) (lf 13040393801) (lf 13040393801)) (lf 32947153589)) (node (node (lf 21378702983) (lf 27420301336) (lf 21378702983) (lf 21378702983)) (node (lf 25817606296) (lf 24452822070) (lf 25817606296) (lf 25817606296)) (node (lf 102039) (lf 67229804) (lf 102039) (lf 102039)) (lf 130687)) (node (node (lf 14433815) (lf 27426068526) (lf 14433815) (lf 14433815)) (node (lf 17480430476446) (lf 34415126548) (lf 17480430476446) (lf 17480430476446)) (lf 118501) (lf 214327)) (node (node (lf 5299825134215644166) (lf 55636052) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 7614145052117128) (lf 19094576136) (lf 7614145052117128) (lf 7614145052117128)) (lf 62772907) (lf 215971))) (node (node (node (lf 27017941639) (lf 27431583820) (lf 27017941639) (lf 27017941639)) (node (lf 15717393957) (lf 17480549957672) (lf 15717393957) (lf 15717393957)) (node (lf 28105874065) (lf 6697285060158502) (lf 28105874065) (lf 28105874065)) (lf 66973415)) (node (node (lf 7259959083474570) (lf 20432601112) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16793237045) (lf 27405621306) (lf 16793237045) (lf 16793237045)) (node (lf 29180924056) (lf 8175856285416508) (lf 29180924056) (lf 29180924056)) (lf 9024756340341950)) (node (node (lf 56963733) (lf 33870116916) (lf 56963733) (lf 56963733)) (node (lf 5840189336935760900) (lf 34415135782) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 28625477) (lf 222127)) (node (node (lf 87595) (lf 14177439076382) (lf 87595) (lf 87595)) (node (lf 14649952781) (lf 17612086978572) (lf 14649952781) (lf 14649952781)) (lf 34019318445) (lf 221567)))) (node (node (node (node (lf 99975) (lf 83514) (lf 99975) (lf 99975)) (node (lf 31859235469) (lf 7190140077239326) (lf 31859235469) (lf 31859235469)) (node (lf 8318658068976780) (lf 31177363476) (lf 8318658068976780) (lf 8318658068976780)) (lf 17486885526702)) (node (node (lf 53302923) (lf 27686640656) (lf 53302923) (lf 53302923)) (node (lf 64318101) (lf 12530313882670) (lf 64318101) (lf 64318101)) (node (lf 29718055573) (lf 32795846706) (lf 29718055573) (lf 29718055573)) (lf 129661)) (node (node (lf 27955371144) (lf 29736) (lf 27955371144) (lf 27955371144)) (node (lf 8740691487) (lf 14183617829964) (lf 8740691487) (lf 8740691487)) (node (lf 108187) (lf 17623916009552) (lf 108187) (lf 108187)) (lf 198933)) (node (node (lf 25443865) (lf 66649146) (lf 25443865) (lf 25443865)) (node (lf 60661447) (lf 131283) (lf 60661447) (lf 60661447)) (lf 64872167) (lf 214359))) (node (node (node (lf 43324037) (lf 99960) (lf 43324037) (lf 43324037)) (node (lf 32123999911) (lf 14040004859934) (lf 32123999911) (lf 32123999911)) (node (lf 27836386959) (lf 23933772836) (lf 27836386959) (lf 27836386959)) (lf 8813030826419378)) (node (node (lf 14041896524426) (lf 7262018771392528) (lf 14041896524426) (lf 14041896524426)) (node (lf 64847543) (lf 7050092735397940) (lf 64847543) (lf 64847543)) (node (lf 111315) (lf 27968708676) (lf 111315) (lf 111315)) (lf 34560400061)) (node (node (lf 28635900563) (lf 53565516) (lf 28635900563) (lf 28635900563)) (node (lf 25954180767) (lf 14525079255052) (lf 25954180767) (lf 25954180767)) (lf 49759) (lf 220457)) (node (node (lf 84517) (lf 27702369356) (lf 84517) (lf 84517)) (node (lf 31325523593) (lf 16385215880254) (lf 31325523593) (lf 31325523593)) (lf 31333140680) (lf 209261))) (node (node (node (lf 43851399) (lf 14044993460278) (lf 43851399) (lf 43851399)) (node (lf 24609384083) (lf 14179586563112) (lf 24609384083) (lf 24609384083)) (node (lf 13040393745) (lf 17620146364452) (lf 13040393745) (lf 13040393745)) (lf 32943483573)) (node (node (lf 27824824975) (lf 39907352) (lf 27824824975) (lf 27824824975)) (node (lf 8471737907) (lf 13218592358454) (lf 8471737907) (lf 8471737907)) (node (lf 23374409) (lf 7331292567861298) (lf 23374409) (lf 23374409)) (lf 13449173378055230)) (node (node (lf 48050839) (lf 45674542) (lf 48050839) (lf 48050839)) (node (lf 50691773) (lf 14523743364132) (lf 50691773) (lf 50691773)) (lf 117411) (lf 212283)) (node (node (lf 12530342511750) (lf 66123872) (lf 12530342511750) (lf 12530342511750)) (node (lf 8177645701662856) (lf 8596275067897864) (lf 8177645701662856) (lf 8177645701662856)) (lf 121453) (lf 199555))) (node (node (node (lf 27017945737) (lf 28505325652) (lf 27017945737) (lf 27017945737)) (node (lf 15719492117) (lf 17482429013032) (lf 15719492117) (lf 15719492117)) (node (lf 28105611408) (lf 17617462523942) (lf 28105611408) (lf 28105611408)) (lf 13237654830239832)) (node (node (lf 2285640201) (lf 24200636446) (lf 2285640201) (lf 2285640201)) (node (lf 21732014455348) (lf 34124382266) (lf 21732014455348) (lf 21732014455348)) (node (lf 47643) (lf 17620152655932) (lf 47643) (lf 47643)) (lf 34560932545)) (node (node (lf 15482395) (lf 26891292726) (lf 15482395) (lf 15482395)) (node (lf 28641168005) (lf 58549298) (lf 28641168005) (lf 28641168005)) (lf 62247653) (lf 214345)) (node (node (lf 10492234942923786) (lf 17338547064862) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5984586550283110412) (lf 17616113525772) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 122479) (lf 51195928)))) (node (node (node (node (lf 83603) (lf 52512328) (lf 83603) (lf 83603)) (node (lf 16243074880652) (lf 8878989950086174) (lf 16243074880652) (lf 16243074880652)) (node (lf 10892381711) (lf 8597238751192084) (lf 10892381711) (lf 10892381711)) (lf 28627537)) (node (node (lf 18427024513546) (lf 33860679696) (lf 18427024513546) (lf 18427024513546)) (node (lf 93751) (lf 13217510224942) (lf 93751) (lf 93751)) (node (lf 8600134121530516) (lf 27966611516) (lf 8600134121530516) (lf 8600134121530516)) (lf 13378667733375068)) (node (node (lf 40708755) (lf 54041640) (lf 40708755) (lf 40708755)) (node (lf 8471211551) (lf 28485664852) (lf 8471211551) (lf 8471211551)) (node (lf 8811378329097370) (lf 17624996046952) (lf 8811378329097370) (lf 8811378329097370)) (lf 210207)) (node (node (lf 17052177) (lf 28504533056) (lf 17052177) (lf 17052177)) (node (lf 102985) (lf 13080613125170) (lf 102985) (lf 102985)) (lf 60657319) (lf 207763))) (node (node (node (lf 51714693) (lf 66684542) (lf 51714693) (lf 51714693)) (node (lf 25681546895) (lf 8880639217540126) (lf 25681546895) (lf 25681546895)) (node (lf 7825252091006094) (lf 31181557796) (lf 7825252091006094) (lf 7825252091006094)) (lf 16808995413)) (node (node (lf 6316368399) (lf 39866392) (lf 6316368399) (lf 6316368399)) (node (lf 33201942183) (lf 14042957649972) (lf 33201942183) (lf 33201942183)) (node (lf 111255) (lf 31729965136) (lf 111255) (lf 111255)) (lf 34021423805)) (node (node (lf 28635900549) (lf 88184) (lf 28635900549) (lf 28635900549)) (node (lf 34275684015) (lf 14521860114452) (lf 34275684015) (lf 34275684015)) (lf 114383) (lf 202035)) (node (node (lf 30781295237) (lf 33876408396) (lf 30781295237) (lf 30781295237)) (node (lf 31329718981) (lf 16795926849616) (lf 31329718981) (lf 31329718981)) (lf 28628523) (lf 215409))) (node (node (node (lf 6977933276680327) (lf 14183106911304) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8527149196461202) (lf 24452820008) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 25469517) (lf 6696735304340518) (lf 25469517) (lf 25469517)) (lf 16868812368052)) (node (node (lf 27829018251) (lf 7050088977301528) (lf 27829018251) (lf 27829018251)) (node (lf 16524801587) (lf 14592981903414) (lf 16524801587) (lf 16524801587)) (node (lf 31769177) (lf 8386961177345074) (lf 31769177) (lf 31769177)) (lf 34560929519)) (node (node (lf 48053911) (lf 47215668) (lf 48053911) (lf 48053911)) (node (lf 35395) (lf 14527769911332) (lf 35395) (lf 35395)) (lf 118435) (lf 205117)) (node (node (lf 8104935922943110) (lf 34157427836) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 54368971) (lf 27952979976) (lf 54368971) (lf 54368971)) (lf 32823885) (lf 215421))) (node (node (node (lf 13764334260870) (lf 33874049144) (lf 13764334260870) (lf 13764334260870)) (node (lf 49638067) (lf 12392904812590) (lf 49638067) (lf 49638067)) (node (lf 109267) (lf 17623368126502) (lf 109267) (lf 109267)) (lf 25854794584152)) (node (node (lf 10876100105) (lf 26885001246) (lf 10876100105) (lf 10876100105)) (node (lf 34006723245) (lf 13769690353728) (lf 34006723245) (lf 34006723245)) (node (lf 38427) (lf 17624984512572) (lf 38427) (lf 38427)) (lf 67501248)) (node (node (lf 81439) (lf 47759414) (lf 81439) (lf 81439)) (node (lf 7473132551373956) (lf 58555454) (lf 7473132551373956) (lf 7473132551373956)) (lf 64346853) (lf 212301)) (node (node (lf 16103756617378) (lf 6767377853209630) (lf 16103756617378) (lf 16103756617378)) (node (lf 31863445133) (lf 25270188046) (lf 31863445133) (lf 31863445133)) (lf 17074789935) (lf 41436702))))) (node (node (node (node (node (lf 71301) (lf 99880) (lf 71301) (lf 71301)) (node (lf 31855040165) (lf 7260371382986782) (lf 31855040165) (lf 31855040165)) (node (lf 29717011085) (lf 22050523156) (lf 29717011085) (lf 29717011085)) (lf 34288291503)) (node (node (lf 40704651) (lf 23391656976) (lf 40704651) (lf 40704651)) (node (lf 32930883237) (lf 24204341300) (lf 32930883237) (lf 32930883237)) (node (lf 15725791765) (lf 17617463572522) (lf 15725791765) (lf 15725791765)) (lf 33355323)) (node (node (lf 28089589389) (lf 41480222) (lf 28089589389) (lf 28089589389)) (node (lf 8740697655) (lf 14594324080704) (lf 8740697655) (lf 8740697655)) (node (lf 113355) (lf 17624179727422) (lf 113355) (lf 113355)) (lf 206089)) (node (node (lf 15277104901262) (lf 52465722) (lf 15277104901262) (lf 15277104901262)) (node (lf 20746823) (lf 60931688) (lf 20746823) (lf 20746823)) (lf 60132005) (lf 218447))) (node (node (node (lf 5511685) (lf 55658068) (lf 5511685) (lf 5511685)) (node (lf 8468059663) (lf 21231596574) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732878) (lf 17617726241812) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 124531)) (node (node (lf 27560057483) (lf 7190825392963600) (lf 27560057483) (lf 27560057483)) (node (lf 10915272581729302) (lf 23385391150) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 61017) (lf 67205180) (lf 61017) (lf 61017)) (lf 34560407285)) (node (node (lf 76309) (lf 66649128) (lf 76309) (lf 76309)) (node (lf 8470158879) (lf 55382024) (lf 8470158879) (lf 8470158879)) (lf 24422989) (lf 202021)) (node (node (lf 20003) (lf 27432884296) (lf 20003) (lf 20003)) (node (lf 5912387943877872648) (lf 34415141938) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 27576873) (lf 218465))) (node (node (node (lf 10228231) (lf 45172282) (lf 10228231) (lf 10228231)) (node (lf 16378768215182) (lf 17338547093534) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892384841) (lf 17616119817252) (lf 10892384841) (lf 10892384841)) (lf 16807930421)) (node (node (lf 21378702987) (lf 39875608) (lf 21378702987) (lf 21378702987)) (node (lf 50686617) (lf 17341499883572) (lf 50686617) (lf 50686617)) (node (lf 126687) (lf 32810002536) (lf 126687) (lf 126687)) (lf 9024618898766012)) (node (node (lf 77335) (lf 45642798) (lf 77335) (lf 77335)) (node (lf 17480567057566) (lf 14526155098132) (lf 17480567057566) (lf 17480567057566)) (lf 54885) (lf 220469)) (node (node (lf 85543) (lf 33876932686) (lf 85543) (lf 85543)) (node (lf 31327621769) (lf 34423809652) (lf 31327621769) (lf 31327621769)) (lf 62248619) (lf 211321))) (node (node (node (lf 4757210232804084740) (lf 14183643782220) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8201201173) (lf 13769684058152) (lf 8201201173) (lf 8201201173)) (node (lf 21271057) (lf 31182082086) (lf 21271057) (lf 21271057)) (lf 33353271)) (node (node (lf 6132957785691270) (lf 8950045084254232) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 96829) (lf 17479207796790) (lf 96829) (lf 96829)) (node (lf 56994505) (lf 17624176581682) (lf 56994505) (lf 56994505)) (lf 34291441343)) (node (node (lf 40185493) (lf 28501387316) (lf 40185493) (lf 40185493)) (node (lf 11428729413) (lf 34418280484) (lf 11428729413) (lf 11428729413)) (lf 124579) (lf 215361)) (node (node (lf 10421726476781576) (lf 13215362732062) (lf 10421726476781576) (lf 10421726476781576)) (node (lf 8247326714725514) (lf 8597924335351816) (lf 8247326714725514) (lf 8247326714725514)) (lf 34019330765) (lf 215423)))) (node (node (node (node (lf 71303) (lf 51210292) (lf 71303) (lf 71303)) (node (lf 25412586125) (lf 8878852511131678) (lf 25412586125) (lf 25412586125)) (node (lf 8318658068976836) (lf 8596276678510612) (lf 8318658068976836) (lf 8318658068976836)) (lf 17486886587566)) (node (node (lf 44899979) (lf 25807585296) (lf 44899979) (lf 44899979)) (node (lf 64322229) (lf 26888695880) (lf 64322229) (lf 64322229)) (node (lf 32940337861) (lf 27963990066) (lf 32940337861) (lf 32940337861)) (lf 66975475)) (node (node (lf 14313150027912) (lf 45636648) (lf 14313150027912) (lf 14313150027912)) (node (lf 8740695599) (lf 14045642004552) (lf 8740695599) (lf 8740695599)) (node (lf 114331) (lf 17620154753092) (lf 114331) (lf 114331)) (lf 208141)) (node (node (lf 7824008685366414) (lf 49210) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 54366919) (lf 62504558) (lf 54366919) (lf 54366919)) (lf 64869095) (lf 218453))) (node (node (node (lf 18106885) (lf 49219) (lf 18106885) (lf 18106885)) (node (lf 14914706959) (lf 8950045889560606) (lf 14914706959) (lf 14914706959)) (node (lf 28105870991) (lf 17624168717332) (lf 28105870991) (lf 28105870991)) (lf 64349875)) (node (node (lf 27560057477) (lf 8950044010512400) (lf 27560057477) (lf 27560057477)) (node (lf 64843443) (lf 8878992902876212) (lf 64843443) (lf 64843443)) (node (lf 36375) (lf 31993683006) (lf 36375) (lf 36375)) (lf 34023004861)) (node (node (lf 9716666117399556) (lf 88122) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 25954184879) (lf 55384076) (lf 25954184879) (lf 25954184879)) (lf 66435797) (lf 200999)) (node (node (lf 85667) (lf 52490312) (lf 85667) (lf 85667)) (node (lf 27030030985) (lf 15971287879740) (lf 27030030985) (lf 27030030985)) (lf 16267907625) (lf 207203))) (node (node (node (lf 43848327) (lf 34136475262) (lf 43848327) (lf 43848327)) (node (lf 7933291059) (lf 45150248) (lf 7933291059) (lf 7933291059)) (node (lf 21274185) (lf 17617730436132) (lf 21274185) (lf 21274185)) (lf 34021427925)) (node (node (lf 23526186631) (lf 27688737816) (lf 23526186631) (lf 23526186631)) (node (lf 47802520) (lf 24459113526) (lf 47802520) (lf 47802520)) (node (lf 126615) (lf 67230830) (lf 126615) (lf 126615)) (lf 13449173917031518)) (node (node (lf 40185491) (lf 27694505006) (lf 40185491) (lf 40185491)) (node (lf 98881) (lf 34418272276) (lf 98881) (lf 98881)) (lf 120549) (lf 219447)) (node (node (lf 24607805063) (lf 33878505556) (lf 24607805063) (lf 24607805063)) (node (lf 8177095005538440) (lf 22047377416) (lf 8177095005538440) (lf 8177095005538440)) (lf 65918635) (lf 217465))) (node (node (node (lf 20573393541) (lf 27431596108) (lf 20573393541) (lf 20573393541)) (node (lf 15717393941) (lf 26868748328) (lf 15717393941) (lf 15717393941)) (node (lf 28105872017) (lf 8175028698899494) (lf 28105872017) (lf 28105872017)) (lf 66973367)) (node (node (lf 7259959083474566) (lf 41439262) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16794286645) (lf 27674057786) (lf 16794286645) (lf 16794286645)) (node (lf 47699) (lf 8598068753628220) (lf 47699) (lf 47699)) (lf 9024756338244798)) (node (node (lf 56963721) (lf 34138553396) (lf 56963721) (lf 56963721)) (node (lf 28642218693) (lf 55399466) (lf 28642218693) (lf 28642218693)) (lf 28625445) (lf 202053)) (node (node (lf 10488934797427722) (lf 14589757509662) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 5984586550283113540) (lf 25269663756) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 17349179197644) (lf 42803216)))) (node (node (node (node (lf 75403) (lf 99898) (lf 75403) (lf 75403)) (node (lf 12942525941900) (lf 7260508821941278) (lf 12942525941900) (lf 12942525941900)) (node (lf 8318657665534092) (lf 32787982356) (lf 8318657665534092) (lf 8318657665534092)) (lf 29153897)) (node (node (lf 7118946179815563) (lf 28491950096) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32932981397) (lf 12530323844142) (lf 32932981397) (lf 32932981397)) (node (lf 32939281045) (lf 67200050) (lf 32939281045) (lf 32939281045)) (lf 16807942717)) (node (node (lf 27955370120) (lf 50364456) (lf 27955370120) (lf 27955370120)) (node (lf 17062723119) (lf 14595940984908) (lf 17062723119) (lf 17062723119)) (node (lf 128715) (lf 17624184446032) (lf 128715) (lf 128715)) (lf 202005)) (node (node (lf 17055249) (lf 26893914176) (lf 17055249) (lf 17055249)) (node (lf 54365831) (lf 131295) (lf 54365831) (lf 54365831)) (lf 62770887) (lf 218455))) (node (node (node (lf 51712645) (lf 66143868) (lf 51712645) (lf 51712645)) (node (lf 25681548943) (lf 14040011151390) (lf 25681548943) (lf 25681548943)) (node (lf 32132404879) (lf 25275955236) (lf 32132404879) (lf 32132404879)) (lf 125557)) (node (node (lf 14041895736452) (lf 14038125811728) (lf 14041895736452) (lf 14041895736452)) (node (lf 48058007) (lf 7472305203609652) (lf 48058007) (lf 48058007)) (node (lf 114393) (lf 31189946436) (lf 114393) (lf 114393)) (lf 34560391869)) (node (node (lf 24333593221) (lf 54089806) (lf 24333593221) (lf 24333593221)) (node (lf 34276212399) (lf 16795909023756) (lf 34276212399) (lf 34276212399)) (lf 48719) (lf 197931)) (node (node (lf 10280713976038404) (lf 28507678796) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 29180138181) (lf 16795922131006) (lf 29180138181) (lf 29180138181)) (lf 31333140680) (lf 201071))) (node (node (node (lf 52240007) (lf 14594749278262) (lf 52240007) (lf 52240007)) (node (lf 32662972051) (lf 17478134029352) (lf 32662972051) (lf 32662972051)) (node (lf 21274129) (lf 8600951750447140) (lf 21274129) (lf 21274129)) (lf 17350255036628)) (node (node (lf 27829019279) (lf 33862776856) (lf 27829019279) (lf 27829019279)) (node (lf 8471737899) (lf 8950049110786102) (lf 8471737899) (lf 8471737899)) (node (lf 31765077) (lf 8386823738390578) (lf 31765077) (lf 31765077)) (lf 34560931575)) (node (node (lf 41758355) (lf 33868544046) (lf 41758355) (lf 41758355)) (node (lf 67470015) (lf 15348377084964) (lf 67470015) (lf 67470015)) (lf 120551) (lf 219451)) (node (node (lf 15829952974498) (lf 66649184) (lf 15829952974498) (lf 15829952974498)) (node (lf 104011) (lf 22315813896) (lf 104011) (lf 104011)) (lf 28628557) (lf 201607))) (node (node (node (lf 10464723799172) (lf 17483252431956) (lf 10464723799172) (lf 10464723799172)) (node (lf 15717386773) (lf 28479367208) (lf 15717386773) (lf 15717386773)) (node (lf 28105609360) (lf 8175853332626470) (lf 28105609360) (lf 28105609360)) (lf 25854794590312)) (node (node (lf 4464141) (lf 24469072926) (lf 4464141) (lf 4464141)) (node (lf 25953659565) (lf 17488603052090) (lf 25953659565) (lf 25953659565)) (node (lf 42571) (lf 8600954971672636) (lf 42571) (lf 42571)) (lf 67501308)) (node (node (lf 41760403) (lf 27428165686) (lf 41760403) (lf 41760403)) (node (lf 30791801541) (lf 55408700) (lf 30791801541) (lf 30791801541)) (lf 64344805) (lf 216393)) (node (node (lf 23533541003) (lf 17475986542622) (lf 23533541003) (lf 23533541003)) (node (lf 28105348805) (lf 17618529454092) (lf 28105348805) (lf 28105348805)) (lf 33349199) (lf 23128256536)))) (node (node (node (node (lf 99987) (lf 52528712) (lf 99987) (lf 99987)) (node (lf 16243074877580) (lf 8949358694788126) (lf 16243074877580) (lf 16243074877580)) (node (lf 10622897679) (lf 17616115622932) (lf 10622897679) (lf 10622897679)) (lf 25303559753808)) (node (node (lf 18427023725572) (lf 34129116176) (lf 18427023725572) (lf 18427023725572)) (node (lf 8470160935) (lf 23385371694) (lf 8470160935) (lf 8470160935)) (node (lf 8599858840176788) (lf 31187849276) (lf 8599858840176788) (lf 8599858840176788)) (lf 13378667733375036)) (node (node (lf 47000211) (lf 55617576) (lf 47000211) (lf 47000211)) (node (lf 17062196791) (lf 17345794850900) (lf 17062196791) (lf 17062196791)) (node (lf 113245) (lf 17624997095532) (lf 113245) (lf 113245)) (lf 213279)) (node (node (lf 25440785) (lf 50380864) (lf 25440785) (lf 25440785)) (node (lf 14114132549) (lf 14526162962482) (lf 14114132549) (lf 14114132549)) (lf 8671741968485542) (lf 211297))) (node (node (node (lf 43330181) (lf 26894700584) (lf 43330181) (lf 43330181)) (node (lf 32123997839) (lf 14589760677918) (lf 32123997839) (lf 32123997839)) (node (lf 8389164252632206) (lf 32792176676) (lf 8389164252632206) (lf 8389164252632206)) (lf 16808995381)) (node (node (lf 10615529999) (lf 45166616) (lf 10615529999) (lf 10615529999)) (node (lf 8668436843023510) (lf 14180396604468) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 31998401616) (lf 108231) (lf 108231)) (lf 34019326653)) (node (node (lf 12389946041476) (lf 66148476) (lf 12389946041476) (lf 12389946041476)) (node (lf 34275683999) (lf 55388180) (lf 34275683999) (lf 34275683999)) (lf 130783) (lf 207155)) (node (node (lf 12392634598532) (lf 34144844876) (lf 12392634598532) (lf 12392634598532)) (node (lf 29178038921) (lf 34415157328) (lf 29178038921) (lf 29178038921)) (lf 29152811) (lf 216433))) (node (node (node (lf 70153) (lf 14595423774792) (lf 70153) (lf 70153)) (node (lf 16654319568018) (lf 17479207775272) (lf 16654319568018) (lf 16654319568018)) (node (lf 13040392721) (lf 17615046595622) (lf 13040392721) (lf 13040392721)) (lf 17350251358388)) (node (node (lf 23529856647) (lf 7190826466705432) (lf 23529856647) (lf 23529856647)) (node (lf 8471209515) (lf 8881054755629110) (lf 8471209515) (lf 8471209515)) (node (lf 25473561) (lf 17617734106162) (lf 25473561) (lf 25473561)) (lf 34560929471)) (node (node (lf 48049799) (lf 25817022516) (lf 48049799) (lf 48049799)) (node (lf 101059) (lf 15352403632164) (lf 101059) (lf 101059)) (lf 124651) (lf 207165)) (node (node (lf 5513169417) (lf 11978407432222) (lf 5513169417) (lf 5513169417)) (node (lf 61709003) (lf 31174217736) (lf 61709003) (lf 61709003)) (lf 12815647313021004) (lf 219517))) (node (node (node (lf 13764334260868) (lf 20438855696) (lf 13764334260868) (lf 13764334260868)) (node (lf 47539877) (lf 23399003182) (lf 47539877) (lf 47539877)) (node (lf 108227) (lf 25277528106) (lf 108227) (lf 108227)) (lf 25854794059864)) (node (node (lf 21242383) (lf 27421874206) (lf 21242383) (lf 21242383)) (node (lf 25819441324) (lf 13769696645184) (lf 25819441324) (lf 25819441324)) (node (lf 63003) (lf 17618542561342) (lf 63003) (lf 63003)) (lf 67500224)) (node (node (lf 16530959) (lf 47771702) (lf 16530959) (lf 16530959)) (node (lf 8036082504795268) (lf 55412804) (lf 8036082504795268) (lf 8036082504795268)) (lf 62245573) (lf 216397)) (node (node (lf 16103487915146) (lf 11978420542494) (lf 16103487915146) (lf 16103487915146)) (node (lf 29717011141) (lf 25538624526) (lf 29717011141) (lf 29717011141)) (lf 6597710727469374510) (lf 42810398))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7cf1e3ef4b6b2bd8b69739c18e0668041738c79e1e68aee2c88b65736c9ba7365cdf3328cf1736dc323505cd73e48ce94f4d3d21a95cd32318c45733ced61a95ccb6d386a5731c9c22d78cf9730cd1a3458ad172fca1628d8d9172ecf9a3ba5cb70a880ea0b84fc333e8f8e3e2cfc629c8fc23684e7b3e28e7972cdb5233e5caf3438a7218f8cce3685ba72a0871e2379ba572accca33e5beb2749be96cdca8219f9b35729c156010491723d8915728cb566645c9f1c3874d726cc4a725cf96724cf9a3de5c8f1b387456facca66fa493b23e8a5e24e5c8b0b882aa1655c871e69c8326682e171fccfa2fb9c6b71a8f9d3c7cf523c74f033f18f0171dca723319c7571ec6527165c772fc8c4636a9b723dd5c731538e923b15c6f254894e1535b9723e9b956d0c8fa6d048a32d789c2031870e228874d71acc463dfcf823df5c672988d8124cc6e624c5ad323e8a5e3299ad1718c3926315beb23e8a5e6fa5c5f2988d8d716c3921535c5723e9be970cccf23ecdc323ec5c536d88ec9713dc1a33c5c4b09e826a0105c472978d91710c7ba28e5c3f28c882d70ec2660105c37155853570ccfb63e45c2f3428c7e70ac5da3505c273379bf729f8dea6fd5c2323d8c7a2465c1f14685a5706cf123e45c1703780d20105c133218cf16d6ccc66d65c0f1708e963aacfb63aa5c0b3419b693a4cfc63a44c073019bfd701ccf26b8dae23a45c036dc8f8d3c8cfc63c889656ffccd23368ad124ec9d224e4ed73b68ed56fecfd23c2cf823c25bf73448dd96fccca62978d896fbcc7e33c5a5f3329a5d6fac27624e5be72709be32d48cf96f7c9b62318a896f6c1aa69c5bd704580416f4cd163625bcf256874d6f2ca821989bca02583196f2ca821989b7e6d182ee0105bc706b9a71392ceda3925bc328d8d896efc4e66235bbb1528e9b3e68e996d3db4e3f05bb729f86723768a360c45bb33488d1e2b45baf2408d1e31a5bab11499456e9c1aa21e5b9f23e9b9d6e8c70a2685b9f29689396e6c8fa24e5b971b789316e4c8fa24c4f4f3d48f4d03fc23e12c40fb03e800a03f5b8f3018c0e2b45b8714e863a6e15b8b34285d63505b8713184b61769b8312799a56dfca8219882ba0c45b7b0bc818e0c34ea33b68ea16ddcf3e6dccfc63f05b6f29c8cce1898da16daca7233386563685b670e8857d6d8cfb63ec4f173c58d423e68fb913dc49e13d5b5f12785c16d6ca723419b4a3688fb23ed8fc96d5cb1a3755a7f69f8fb1391cf523915b533d38f523e85b4f3f18ec56d2cd063505b470bc83110dbc05e0db5b4329686de24d5b3f2ce8b362685b3b2e68c1d6cdccde3765ae70d78b3a6b95b1b0d7859615c89a22ce9b1912fcabe2b1824612f5b270d89b2538dcf5238d5b332c99ae96cbcaf26a48b6d6cacaee2d95b272e3811210683fd6bfc12628e41730d99afd05ac16a00381716c7c3666c75b232c18cb1029c0a62684ebb3dc8eb96c7c23e14498416c6c0b60ec5b171ae87da1b64ee33ce8ee16c4caae2d947fb1fe881a28e5b0f2de8bbd6c2cb1e2b45b071c980416c0c3662ab8abe0ee80221305aff007802e0ee8ab21305afb08f9af70d984bd6bcc6ae3708df16bbc9ce2685aeb2ba8b656b9c0b60ed5a870209a856b8cfc63e35adf2af8c1d6b6c69e1665ad72e78a393d8cf8a3d847071af88161c14e2f38b8f8a3855ad3273893939dcfaa39d5acf1548595365ca2e20a4d873618a123655acb2c98b656b1c6be1c15aab02d89a1107daaa179437f0d68076107837d6b0c0aa0ec4f6b0ea83ae0078aae1004e5f2a58e5e3eb8f59381ce063da5abf0d680862c383856aecb1a2d95ab71b080ae21c8b2e1cd5ab32e18b8a28e5aaf2e08c1d0f8cb7a0f84e733978fae39c43df04185e20f79aab20c8eb16a9c6be0218b0e1bf4f673708df939bc6be0218b0e1c048333ea8e6d209c832283882538acbbe04f8f66386cf3a3864e0301386be041835216c82320fa8e6e3808e1238a813e09787d224287056a8ce16690cf8a3b758930d680862c38381393cf8a393584331784bd38ecfc638e41df2bf8d81076c1da00781dd143cc5e1438cb9606da4268e551f547981a13a9891547c4e613b9841527d49e2d6951d690da3e30b9a416a7c12a28e54630478b8e10053d33e58f9a3b34b772dd93d22d594616a6cf9e3bbcf823bb4b772d68b524f94b732dd8a9a2dc5a6f29e9a6d6a5c46a6a35a931de875a2685a8f2e68c216a2cb923065a6b69a831e1eac2f2010479f1ea89721e75a871af892e2c187052e5cdbe37e4b932e58b9228e5a833d08f133ed8f1169fcfb63d05a7b2ee95c969dc7b21f84f0f29f89a236b8a39372ca7e2688dca28e4e0b3828f0d69cca7a1c787ba235887969bc71e2204c2b2e68401309cc2a2ab8c2569ac2ae0bb831d2f3c47e0ee4bc32f08bce2b45a672f18bd22b45a631839a5f1278549696c49e17484f5695c9ca33c5a530c482ee09f4117043811628e5a4f08f84b9692c34a0db5a4701c8165) (ReplayFast.packedGroup 6 0x19194214fcd3f219295297a5de9618f86564fd5e9719386361949459474c9ba4745e9338e821a05d83017a3c0826b15e8b06b82297a1dc0233e5e833a68fce72b5e7f36a9b762a251d326b89ca4745e7b1e187622685e772c88b1e2685e7379c887958eca4224651d747589be58e5e731208875794cd162c28cb9788dc1a2465bbf2bb9e21626de526269bbe66d589b13484da6265e5362d9e5267e5e6f333828b0a28a8979acb021098389799c1aa0c35e632a08a7e1a65e5f0a59a5d796c9ae3218a4e7675e5726b8a4e3218cca7675cff31f97633419cfe36855c33318cca570574b3d38a895cdccf25b1db522a256b73318cca57356af5ab97625ad84da5cd56af5b1974a13996ad5b1c4d213296c55d9d6ce5d984ca5d45e5313299d13a8cea23f65e4f26b8c7a2949d9d3a3ce8e3e944f717684f5792da56791dc0272b5e4370c9c2d78fdcae18f82961279e3b3339bb978dccca72b863e1279bbb6ee8fcd3e2dcfe72b428b3e28f3d0a0c28a004828178cddba2145e2f31e8cf178acbf236a5e270478041788caea3615e1f1b18a39786cc8e70a5e17267831d784c6467605e0f2d580c20f45e0b3318cf1781cb822b45c2b3429c292a5ca963b886d1780cd063318d3a33a8c2e3674ec30dc8e5b3b08e59300cc0a3008ad177fdb9a6e48d8209c9dfb2bf86fd77dc2f206d830d3bfc73626847eb2448efe1fa5df33cb8fa177bcab232c5deb3168cb1779c10a0585de32379ddf1c78875776cb5633f5dd725d899e0b85dd31c38fa9753ca4226988b21b39d4d773c1b206f80410e6c0aa0e65dcb2d79ca9771dd8e3645d3f3339d3d770c7ba2215dbf2c39ac576ecf0a3d25db72248fa976cc71e23a5daf1e686ca2455dab1b28c6e6e45da72658885768c67e0c45d9f7138919766c07a1bf4f1f3c78d3975bdd6e3f45d972119bfa3675d932678311763ca2e20b5d8b337867e3795d7b3319d79390cf0a3905d877308a39760cbf23695d7f2588cf175ecbee3675d771ef881d75cc9f63675d6f3c2884d75accc63674f2723d87a61e7870a1b28f263c4891112ac02e09f42b30ac84a92eccbb234e5d673439d633318da121bcb9221b87cd757c7c22085d5b01b86f93d6c95a33a4be32be8be10afc2be3d65a836a08911755cd5e28e4f1b3ca8cf93bfcefe3c65d2b2908c8674a5d532149bfa3695d4f2458f123d08a89752c84630f8e0b3828f85751c2ae0105d433319d3f3418da174eca3222144ab12a824974dcb061bf5d33706891132fcbf62144cb732f8aa232d5d2f2908c7a74aca8a6a08919749c2ae0925d232e48c2116ec5ba2805d1f3378dd9736caf21bf5c7b2c68de56f2c9ce6e65b172ee8c3d69acb9a0ff5a530218b0e0e24fc73448dd93edcb5233f4faf3448dd53eac7b22114f9b6e48f9702086fd3e0c7ba21e4f73019806e24d4f6b0af8f5f02889a13d6c2b20104e031338e013d4ca4a73643df0ae9bc90d4c3520f74f3b2a09a693cdca826944edb3339c790dbcae60db4bcf0d88f69129cada6c543e30d483e10e6c35e2f343570d584a50d3c34e0e643e70d483e50fac3520fa46d31ae86d11b5c6ba1b546db1ae86d90dcc34a0dc484b29b8849246c8f6246491323d89112a2ca6a2a24da329c8da10c0ca760c04da729c8da5367ca72367485329b8851211ca6e211484f29b884d39aceda39a4e8f3b68e8d3cbcf523cb4ef33d48ef13cccfae3cc4eff3e08efd399cf8239949673e68965398cf9a3984f2b3e68f953a1cf9a3a14efb3ed8f293b9cfb63be4e833ed8e81280cfc62804ea73f18ea53b0cec23b94e0f3ce8e0d38ccf7238c4e233ea8e212a5cf5e2a54f333d68a95280cf322804f2b3cd8a01259cf2a2594f2f3cb89653c9cf262595bdf29a9bdd746c506317824215684b96e5c9ce2969b95745c2a20c44dab29c8da9695ccca695493329789316d5ca7e6d55cb72759cb56d1ca826d140ff0d980fd6b0c35e6b054630d89461143cb0a14358430d998416a5cb326a54c2b0d88c290e2c35a0e243870d683851bdc6be1bd47031af870131ac90231a424b24182490e0c35a0e043b70d783b50eec35e0ee43f70d883f50ecc35e0ec43af0d783ad0eac35e0ea494323e894124dc8fa24d493f23e893d1f3c6c61f346fb1af86f91bfc6be1bf487b29e88791cdc6c21cd44030d884010fec3620fe43ff0d883fd21fca7a21f487729e8875220ca7a220488729e8885379ca7e3794dd729f8dd5377ca7e37744c30d984c112ec36612e44b30d984b112dc36612d5a4f0d99a4d0c6ca820c6430f2a0830d0c4ca820c44ddb29f8dd9378ca7e3785c271999c256ebccd26eb5d130a782e1743c2ba19d831f2a0831d742c7222685a2b22e8bba68a5d071c788de1e947df1ec87dd740c7ba20a43172a0831573fdc0233c5cfb2bb8cae73dcab22d95cf32928d063319cd973bc296153493323e8c9e24c5b573369b5573aca7a1c789a16deca826de4f6324397213b7cf623b75c933118eeb7248ee9)) (q (ReplayFast.packedGroup 6 0x82aa0c74d2864a4c2608b822945d565c64a565609b13e857d823c5ee17ea081821cb26575c09e0ed54eb2a094c346b92120ca93a9014c0520dc44571158a7e37e972d4fcca7e2a094c2575a08682344571158a7a29f8c265c7445f2cc83ad115c582117a09a5b5972e1ab96fa11593f1117d72e1ab96fa11794e9830d6fa82fc6ae5cb4ebf17a81363868ebd82ec2620ac54cb34a94ca5cb60b702a83a9826d67602a85820ea608329fa05f37d972d575d5d6530e08253055d729f8a828239442196c65a57559135b5965254dc3be5a954c329f8a82530954218c93f5530ca7e2a0861618694054fcca7e2a093f250194c254d54eb2a0991152bd1820ca91e552acb2682654a702783a94fbd6a65c383c25b553c729e8a7e4f194ae29e8a7e4f18bf653a53c72fc8bee52a53bf2a093ee4f193be19594a54fbca7e2a093ee52b864e52f53c719686524f153cb81793c982cc73a23960af154868d16ec6a25bc45b716d85b982aca8247d609f482834644060530cb833644c53cb4f2a05282760a72a094da47753cb4f296f9828c632189861a508609f29f8a821a3609b0eca09700a8ad1536c33649053cb29f8a824f28a7e2a0a0964f3864a536609729f8a82185861a4fb6093195863e510608f29f8a8254e93fa1929549812c4668124b170238b15822c63a57560871908646517608329f8a8218b862a184945981fca7e37e606329e8a82042a06181ecb32306607705688ed818c20a81860730798165532ca7e37b46971588695530c63a55053cb53093ca18c94c981bcb1a29e8a7e2e08c192c5cb160d3606b29e8a7e30953f329f8a824fc60672f28ad1814c586814606302581d1814e0628149241818ca82477605f2a09242477832a816c58e45e605749091de814c32a45e604f2cc9ac1812ca7a2a0811e02a81e1811d1e2810d17e151c32a49d454315189621505a4b0129a497b4c66a7b4603f2fe8da580ec70e2268849435cbf6229884d434d0d6434804180dcc5e12e5f83018820a7e060332e08bdd761ca62761602f1e08af201b870180ac99a1da82e11fac9aa1fa602726d889a2a2602308e811a010601f26da01b2928a89784cd0e78460170ae86620c660132298bee8038d9e253895a2a29dba211600f3f48fd63c28f4e211a00b2528a89801c9d203782720b8600326d88c60a243fb0fe8402044843d7ffc06e2bc87821bf4be72e38b021038be5537cb562d494dd7fecb5240f5fc74e99fc64835ff72d792197fccf7e3d25fef2978a626b15feb1ce8b617f9cafe2c18d85619cb5648c57af2d492315e7d79e0f283c25eb579f619979d7f8cb0a1498cb97f7c012059549f4868b5652759130bf91e5642cb566334e7b26e88ba5cd4a930f0986d2a3c392486483343c8b5243045e72c083810fac3c261c400716c85e60018eb63ac8e4e20c837200083e9001ca922a385b21798eb63938e7a0dc80060d550e743988c622e90b5439d0c222790e55b1c33247845bf5b185be16a99095b1d9da16c991133dc9ba5b18cf57f6dbbe2d95faf7eb8dea1ad5fd7543849e5465fd30058161077ca5e32781de6e4586313698617f3d6c633e5fcb446833247c5faf17d925e7eb85f617c9c267f29259619c3c66195fcb12792557f1c32a46a5fc34bf932212792d5514d41a51494357efd58a579849e5715fbb00b82857edc07e0b85fb36e482857ebcdea70985f27d7992d7eac5f64055fa701c82850e6cb320e65fa32c78ce57e7cdde3788cda6ec5f9b2aa86fd7e5ca462a25f9319c87a97e3ca4622e8a897e2ca4622c8a8906dc1c206d80417e1c07a7e0c10a0595f7f04481657dec07e2505f772d09f217dcc07e02189357dbca9e3085f6b22992c927bc9ee2115f6727d88457d8cafa32c5f5b6e49f5a6e65eaf0729ead7d7c4b63198c623765f5b020827d7d5cd0633c9c023675f537309de97d3c7c60105f4b28c831d6d0c9ce6d05f4727387a57d0caae2d85ce701c807a24d47ab7bf9ce60addefe0c683160ad87a97cfdbfe3785f3b064819e0105e6b01d9e697cdcd0a3505f3304281d5301cdda3018ddd7cbcd0e0a25f2b28b881d7c9c11e30a5f2325e899a1e85f1f238879d7c6c72e06888797c5c32a47a5f1350288925035f0f7bf84b17c2c33243f5f072af8cb97c0c29a78d5eff0bb82ae0c454531279451396ce5a1b45d270bb9d257bec2ea1768d0a7b35ef718e829a7aa82ea3a78e460c05ef306994617bbca627bacbda3635ee72f6882d7b8c2ee28e5edf2249edb1ec884d7b5ca2e3775d470ad9d457b4c1a60c55ecf127863a7039ea93e2ccca3e25bf73449bf57b2ccca33193057b1c66a7b0c1a60c65df377c8cf97afc43e518842d7aec66a0c65eb71ec8ef96fdcd8a1aa9bf57accd0a2ee8d457aac29a7aa5eaf1f38a391faca4e1b387e97aac63a6975ea72929e417a8ccca7935a3368c99c613698a9790cc7e7905e9f31f85da73c5e9b31f8c7a5605e972ac8cb90e2cb0a0e253f37a593f254ac65a) (ReplayFast.packedGroup 6 0x3cc55771ec870e314556f55d8c7e31e956d55dd5763219615817c6c223f89a1619cfe20d190615ebd8662d797ad812ca7e23e8a5e344811580cd0060cd906180ac1460548041744c9d20999d11804d05a0cd8ffd6fdc9ae6fd5fab814a09d7ddc96a26182e17d5c29e0925f4f0a980b97c2c9d603a9c895f4d7d268283ca6275c8325c9c817b3c72602e4ebb03a90ee3ae543f185943d7acc7a61e68af26b15e47025806203c5ddb26b9c1145cc8c222e889645c5da359d8d0e174849e765cfca3aa85c174cc8f62938ef974bd04e414804174ad026408804171fccc671f4cef33b894e33f5c6b3e39b7259d5c4f3319bfb2fb8daa6fe9ed9701ca4e26b9c0570ccc8626b8b5671a9dd9701cb521b39bf774c8cfd53accca7019ea93c8c9ae31e891233f86ca7dd470726b8705397c2a603682e133cc9c229386ce32194e90b1c8b60b14c533318d0e2fb9d950b1ca4e1b389ca6f98b523e48f9e3c48eee24582c61d44c433378cd212e4b4b186860e4c14a730ae86760c6471706b8c16220434f1ec8bee36a8fce3f48f2a3a68f0a3df88463118c42257894a1c5871a2d58b4a2eb854a1538cf23148e5e0d349f329c9b723c889f27585be32ae835e0d88ac6306848950fc60e186943d6ddc33a0d0913152ac35e52a5b6b3319f556bbca567ac574b0ba9ecd5c9cdea6fd571f26d9be15c5c9ba74a4fb726d8fb55c3c35e8365703189a0915bccaee6ae56eb0ab830d5b8c97280a51d747491d52b8ca422b845eb2c185e95b5cd066db56a72c69ae90dbc2ba768434b0d2836d129c05612956833188abe2ac8c223198de524cc9ce24c5677343861a75856632fb9f663695653220887e1cb9f4d57bdbde2318f4a3df8c49574c8fa6bb553731e94eb7138911532c89a1c3884521bca3a048886d526ccc670c9b49508c0a21d787354f2cd0e80451b71759eb143bcab62a98b653c5cc8e3c550e35d28fbd433c9a62948c7a3c5cf1624650cb3f29b6234e50bb31e9a39393c8e239350b71af8aca2a989d224d9b9209d8cb11c1cc7a1c14f1f100842d3afccc67cb4eb730788853acca363634b6f4188eb63ac8ebe03a8b6e37a906a40f907a33188c626e9be63e38fa26dc8f4e2a289e66da858a4094b6f2b28ab63ac9faa1628ebe0b488fe0b786c23ad900e2a980ea2db801a163838600a83b64fb89a233986c61ad803600f82fa0bd8dca2978f1e2b28aa632e906a40790523219a3939eca4639e4f1f7fe90693afd00e3ac801a2ad8aa600a8b6616283b6163838638c4ebb1af86c227587a13add0620cc8fe13acd0620ca8fe939dc3fa10c4e0f3378e0d394ce5222488b242e4e53433889a42d4e4f1af86c203a89d61e64e335e797be61e83be6334e0f0aa89a1352dae27aa4d3f43890ca1b390ed320c1961f18879313e0322f78b863754ae32698a891c1ca523c7891917ac92e1c045e734f89e635245e326e9d2d16bca8a6dd8da5140c9ca7919ca9115d6e25c7845259d441f01e8afe1c143e30ca9f090dcc07617943572a091e20d4c33649d425b3148355033ce5638380cd016c32647840470cc933d001c04614a899228785060928526001825a160869e82384564f284c659496a683596ea5a083be2bb96d682f8b260ed80aa002835e08c96f25be85aa0168052313835639d8eb2178405b10ca06e1244047001825a160a08e115869e11093ca13180465bc972601683720f896fa10383525b8437382f8259016d6525a9a0d60ef96d682f96f26cc83e1014c3f20fba0da82583b5011c006096a08e11593ca2868a063628d921ab8046106842616ba0d5011c0064f284c6823825a1a78d2a2868a0636496f2594966201182023af810204196765b8a04a10395365b54007096858e1608a1a82384564f284c6281805a532800653a8d8a3648bc61ab837201496610dcca7a29fa062106837281e8485014d7265bc8a1a1a78a7e2a08a0653a9fc63628d9217a86ae3ad8b565be8e4e5c38e528218e3232080525a94007532805a5c9a08e5bc825a1a784564f284c6281896e6e49b9a1af852214096a65ba8ae200196e20d883ee712809e10793ed394d2f64c6863e4e84ad72cc83b50dce0621068491016e08e5bc852a1418526096858e160869e13196ea5a0a0c22a085aa016a0865b5853e46d94220ca9599016d6a6016970e2b583723948eba17854570ca90fd0f8d6fa5c983e25c54e33103a06e12243e334b83e116ec78e03c45af81b9b32122441f1e08b710f8ca7e2a083e256895ee19594550f8ca7e2a083e2574863a52643e3192863e50e435316b835259884265c58d2e10783e1096c5ba82393ca29f8a825bc96fa1a3856215496d65baa082149852a4fb96a65a083be08c9652817805a1318a8234a8ca680b97022b983723948e323ae825a17a83420c99209820e0ce82060df4cf832a46460db2ad83a601060d75a996520f2970d834cb260ed60ab027809612345bb82385ba82a60cf2868a7e281a0cb37e8d8982aca7e))) (q (q (ReplayFast.packedGroup 6 0x2a28f426d89c2a4c2629b8848c9a82191924cc89ba29285868a5c8ba48b92e62a29cb32d58cca72c62930a6864e716628b2bf8afa6e4628776d933589fc18288bcbf688b621f0569261884c32a82161ef2728cca77c616b6d0852a6e56087326933d3e0c8da3e0554b1909549721c1ae21e59fb2d7922d588c8c6229962156ec9d629289ba79395365cd824e1b2888a721559770b8b5e8214cbf1c38cbd095ca520954cab23886de20840a702b80a5245e2122454c732d592492ebcb5683b8caa1c3a1ca31c8bad3c8c0960104c9b887834f8148c9a87b8fca3c483260cd99fa0bea03280491a60d3827656e434f87b8fce3a68f2a3f28f1218c924216192fa0a68eda772935a27580ea39782e20a7834e4dc9b424e58a523c8434f41790563319276565888a237834e4e14cab270a169326e24a89f83364be93ae326939626b8a5231e9cde3e49b626e2931d326c3368a293720a6862233282fa804a03267e89d209d9b424909b9e4d68caa3269dca3e38e9215383924a99b8e4c785d6342a2858a2c6220cda28a1a9a28f175931d8a2c3362958eca6d891b64c75dcb2709dc98a1c2ea0a68e3a3a48ea60c0854e17181760e383da12362832d4919589fe24a16199f989ec0d280a822556ec24e56e939589dcc7a6e262732a9804189bccde19ea1d589ac7ba23688296fdc6ca6fd62673319e2f26b9e2d898dce6059625f1ba8f727399f720225dd32239dd1896db8e87955bb29495b9888cb5e33b5f1f1b780ea7c759fb888833667e93a9895c89e31162531b789ce6c180d61e6624f7be92f9891c9c22d4870e23d9df1889d3d233b59fb1778c7e1a78dfe8898cb667e6227889869e89185de0cda24a81489d28939ce36e586de03a88e2738624f37f8b72537860267c624b0c9833646962470cd937187ee1fa3ee59fb18099f9890c15a08b623f042822d88eca2e2849b961b79dea2be881d88dca4a5cdc9ba5cd62333218ced88bcc46382885175fc95275f622b21689a1889e2220cd931e4ea8d0a2958c7e8208fba3caa1f65365b2324d9b226e662230cd92d1887c3364ea621b6ad89a1885cb522708f2a33f895a6f962131b2879d565c0ea80a822d3dbc6565654bff17486a52ebcbae2ed8f6e2ff5e9b0a9a15958fd63e7a6958d742cce2742620f2408cd6268620b4f49ca9714dc521a95eb31c788de7ac563f1319e9a321963d881cca23258ad16d5db562d8620338c921987fc8b672361eb6a9a1ea1bf61fb3caa1f72d58ced87ccba21f361ef18c9d416c1c6c26c161eb2bf843176acbea3ea4f1b7308f1933fcf2a72e8cfe76a8745879ccde19e8de5878ccde37542570958f15877ccda37961db3288c966e361d737f8dd9874cc9e6e661cf3278bd236461cb2d488b63115d4b225818281e4e4322581820c08e4281e4f1b3638d8a3249a6530fcc3e7528f7a2568f19871ccee7258c3d280c7b23c08a022558fa9870caaa86fcace32c61bb01da10177bca9a77b61b72a98aca32c61b36cf83b5850ca9a850605f2ad8aca339a05d86bcaaa2ae8b6186acaa62ad8b61869de762d84eb72ad86c22b086c63ad417b05e9ef5868caaa2ae8b65867ca9a7a3619b06b88e5865c9ae76747d729d82ea34287d55a7d6ce5a784d65d45dbf0219dbd864cb56861618f2e38401862cb5e86146f77f986f5861ccc6343864a3f05fdb6d59fd96c4ca9e6c46183148a17f01f838585ecb5681b61771e38b717a2c8de7a2546311b946185cc4d264c616f3388cd6699616b22da06d7a1ccc67a19d61859de766ba5e872d59e85858c3aa0eb80b26cf42ff0bf88490b2cdee1ad429327282920b2615f04a8401856c72657461570d6836210b6153854864a18e95cd854d5ea1959599853cdea83e5cdb1dc9cd956ec9ae70847071c195b93b8cb020e14d3b28e8b9234e46d70178ae61b58e573b88e560d2614b2e38bdd851caee77b8b65850caae2f75a3734b9a357d8e1267d8613f02580ed432cd06432613b1999d1d52fccca33194bd6dacbfa6da613701e9ac584cccde37850cb4329d4184bc96e28e612b2be8afe25061272a88abe2f7562726b89c258961237be94c5847c7b22248bfa846e00e36a61173d3a1132249f95843c1a208a610b06b8225841dabe1e761032c2838573fccc673f60ff1cb888583ecd1236360f710c8d1a0fe60f329e871e57460ef2d78a4e1b39bf51facbaa1fa41c7071804183aca3221e5a772249a756a0c9ba2918c866a0555731e8c7e55560e71918289838c37610f60db1929d65833c67206a831576cc7a276c879d830c41e1e760bf2bf9e8d320c71e32047d76d88f1229589ae31e89121f59d316a0c8b21b39a822a260a32c28cb1827c556122609721f88861c788f134ecc161f347d71f58d397c1ca9e7c1491b3218919824c66e7eb608f3dc82e1821cfb233b5c073219c05569c62218595a550fe0a250f9459820c5de31f8d4181ecbf67b6606f7268cf9585daf615f4f3331f8bba1794bb72ed8bae) (ReplayFast.packedGroup 6 0x3c1c1824cf94d61658cfe55188da22294d63938c9a298a0320608f063edcfb64af933a3218ae26d4a2213edd4d23ed94b13c1cb522749336885870e3c18f4689f9bde4a489e25328bea2fb8f264d25547060954633f4fb73218fb62b85547887822d535ce4e270a03233f81823268a766faa2e667e95aa58394d60a68cca23d8b5e72a9df23e3870a1c38e92582a29223687ba721954567ee2e6326a0326fa8e4e060933a2909bde3d18f2a67e556b2d495ed3c9cd128794e4f6fd8e4e33f956a238a03203a9ce20608f256fdc1824cfa03255a80ea27582aa0b8824e3939ce206092be574d33a57c922d393e03255a80ea27585863268cfe2389ce20608a768b092e64cf8a420a68e4e0938cca26b88f648ba2a68b49df23e4870a3c49dad393c9ae40c933e03a89d616192e68b388e23938e5e720922e1e6a2d21b88fa20108f4e5748ae222993353c9c9d629d92be4b9933a4cf8c860a68cca26b8a427678f260938b426fd5ce380c8cfe2749ce255a4cff33f81824cf5bd726182a66f554cf1ca89a133fc1824cca11e33f94ce0609a824ce4cff060933226e8a4653388b22a2818233f8f463ca92e65c7ccca5c7611f060a2c64af59fb8b692e533fc1824cc8a46060a0325338c9a33f934a33188b226e8a8a3d18f2a67e8cf933fca5e27482aa23e8a7e33789a21c28b524cc89ba22c8a462a28f462748cfd533c1824cf94ce847625f0208799847c1824cc818229189ba4d2a2a633188ba7f35c23291a11d55ac1824cb54cf060933e060a03253380ea4cb54cf533956957cc9ba2908c86708556b0609331533d4ce0608a4626ea295533e2c6291818289794ce8b188ba80c89d6722824e060956a5c592bd55ac1824ce54cf26e956a53395f657c8c868baca8a6d4a1f5897e0320aa89d229f8cde23e89a21c28c9a34481824cb9cea29189ba4cd88ba2a28f3e3c0a25e75292918b9c58680c62e32d7a2df34389618b6ddca48b62d716192e58b4cb5672a62cf0a782620b862cb2fb93358b1c182326a0328b089ae4cc933e22e9f963d18f2a8a9818280c85864b98cca26b8cf98b0dbea4ce62bf6e689422739aa58aec6f225062b31ee9f1957cc8c622e95f18a1cafe6b1625f8798bea305a28580cc18283750db1b390d97c7e02a0865cd36b89be517ac08217a54db4bd86ce4bb505f7c093ad3f0cb527344baf24d9d366e6418306094d91c4c61618c9329060c7120608b5e27083364eba1864c749633318fc11c5ccca72a9ae28a447130cda24a3268a7e0608b5e27082fa80ca0124c782ea18587124b485d27c7a2261a98c6e3218ec63b3939638e8e923ca9cba23e89d27aa9be66e49b9a88592fa330896225686ca0208266222889e0aa89a20c0874a4e1872e05d80be010a04a0874713326905e4158d9a2d789c229d9bea4e588f616192fa0a68cca72a9df23e38f9e1c2870e1c48e923df93868a48bae4a99372236871583bca620568bda89a5f1f2978a624e59372321a0ed7a4c5fa49d5d33086822e23781e1574deb20659a71259c9d609ca25d20fc3660d7857d060e24a3268a768ac80ea27583364c782ea18581824eb8cc634396763f28fce3f58fda3ca8e463b595d24be829a76883024b49bea4e588f626b896633e870a2d09d061e99386238883e74c9371574c5862ff92d1060e24a8ac83364c780ea0bea01206092fa574939653a92d27a4937278892757a4c2fa80ca012574939626b81824be829a4c786160ba80ea29d9f1e49da2ba0a9829e80a94da0a68b5672a9e923e362bb4e58a4e1f489ae23d8cca27580ea0b8826e4909eb24e187b22d59caa3e38e9216d85497c7c2fa80495d24e589ae06092fa332931e18586a63b38f2a33e8b5653655d30608c9a6fa8595060cc9a4c786160aa858649092d217481824dc95d229f89d623e89327c79dab79d8b65060c5864b4924206095d34e58c86889418333782aa3448a7e27580ea23e9d1280195d273a870a6c1938681287b21a98ec63c081822258849060c176060821e4a9888a76aa1e58adc21a08b8176222884953ac9ae32194e9569c63256962b30cd93598abdff231162272d5a2258aac17669c629f2d58c4588ec71e1c562137f99ac5821cc928965e23238a2416f2ca5e6f25c473299c4570ad3162249311708cb567888ced706ceee3d255bb6a69be5326cc9a4d1a21270a8c7a2948c9a82195ba4cb9bde3edcf463ca8fb556ecc7a03a9c1a56e92e5706c9d626b8c7a29482aa0b8922e093a1f67069c2186fe29e3795c2b326a2124ce9c2a86f8c9a82189ba292a23a3d18f2a8aa92e6332971e4cb61bf238a1bd8aac5864af922e31fa1f588eca8a6f7888a4cba1bf6d0827209d9b967c7a23a2bba1bd88ec9d229688fa6d086de03aa23a099879a2629b0604587c232a5bf77209bf61e662a38a8a1f58a9cb5648b62a33e49b623cc629f2faa1c556eccca56e62138848c9a4645c2b70aa0858a6c0aa0ed5c2b8a68c9a26e8a4a4cc92be31f88ba)) (q (ReplayFast.packedGroup 6 0x162858e4779226488924648f94ea48a47e70e180ea78889d60bf9eb23ae803a10f9df22d98b8e1e887ce2b48bde265898a3458c6a35c8a3900ec2fe03a9e222758aaa2ae801600e9ac616384ba0a182e112ec0ea2d99f21115ccca79142ff0bf835a0d78aba2aa80ea2d98e3240242ff3ae80ea74488fa78889d65148152051a02a6c18e5e0a98276162a3160bf85f624c8a5e8bd9a861f98cf610684ba39180aa1154e470a9858a03a88fa2759ece859820e1e99aea5a99e764f193be798976912ec4ba859921d12ee1620eb8ab22c984ba83596ae5284cf710c8d923468401115e16211784551f9c5f603aa02a39181520519b067ce9f4e5c39cc23648d8a2f1841a37a86ae30684910bfc0ea744945280a858a397827678882fe1f98cf650092fa4ea92d27be931d500c9ba4fa8a4654b930248992b631fa2e94ffc9ba7f353eb4de92c64bb93e731f8cca88d4cf71f982fe03a9d12514a02a39189d6397827605481466c1858a788888a08a87a605d9f3a2d08cf626e93da3328cfa3e38e924f988924a6a15a48d53e74a7a15a48e53db4bc88924bb4ef74de88924e34cf78c092f91f9c2fe03a9d12514a02a39189d6397827605481466c182a6162813223e9e2233d94021f9888a08a87a61e680aa2d09a863bd943250593fe52393e20e48c7e6344ef77c48ef62928c7e33b8f926d89c2e51288925114ef751e889251c47e703a87e6391c8de8434cf716280ea7b19e8a7ce822a22287e748287e62918a4a4de47e71f9940a4f5942a33d94711f9ce461f987b250b940e4f68cf73328c7e2d58cf5391c9ba50e9cb24fa47e726e9f963d08ee62ee87e50bfc9d603a9d12514a02a397827605481466c182a68c5858a7888e467b19e8a7ce822a7d3888a0e3920e4e981324bf938a4dd93b22ee8a561ec87e63bd8ee63a48f023d08a8a25282fe71b4e4716288fa03a89d650093e6391a1620eb8b268359245391c2a604c80ea2759ece05d820e068879a1b292464bf991256a92aa0a6864e8a48e963a78ee6391830227a938a4e99a764dd54032a0819a8589f4d4f9c2a616288fa03a89d64f9943651b94020e4953285883ae2c9a0d554cdece08381a251d948a22498c9514c0ea7449e22275821a08b888a237a2fe163858a8c29f3a8c685ce1aa86b212c87aa8c8a0b654c93e650d945250083926385533162858e54f95325678642659553f03a822e237821a05d9e220a6953d8c8c58e1628c3d8c7e16610d631b77c811e6c1a31610f8b8e2f786e68509aea1e863176af83862bd87a130fcc3e54ba3158a8cc7e8a863174a993aa4b493864dca316490552f26e952e4de924a72cdcb27e5552f26e8cca292a2362a28c7e3d192223caa2d130fd52e26e92f2489928a4bb93022fd8b561ec8bba30f552f572952e56d955a56c94ba8c5cc7e2fd8bba2d5a1c58c4c11e100630b03a89d61baa00609c893e8519f21554cc7e88d553f54f953256786428c2553f8c4953e554a30f18ea30d8c4c64e4ec93228c3cd0a0baa17e38f8eaa7f085c18c2d2f24a292ee4b8a3070ba8e418c0d2d27bd931d8bfc0ea0869d1224c8a5e2599f3a6fa85f60e19ebd8bed24e195923a6fe9235859d9128598e318bdc0ea275879a1e8820e2d98b267d362f326b89ba56055633318cca5585b534b5858a19c9fae4b692d24ad8a4a48889ba8b48fa23d38a8a23488a644481aa4b24ceb26e8b526f79b5233a62ef3ef8f4e2b862e73ee8f2a78b62730d6a2720e162db2bd83858b1c90623e8285755cd7e75562c36648c36660608f274827282362a731784b58a5c2a26de830e08a82ee705617f0ba829a18e830114cc53285f627f89f843e518842d89fc07e3b8838610e8a9e047846e1005d7300381d5715c9d2715487f3c09b7275c41cf21d887e1cb81cd88ec526840621f08e827d78ac62e78a615f1a78181856ccca8a4611f3378de575cc852213895a75c607b0a883197a9c4b212d80222ac83b957ec1e645288ce57e5e4726e9ea56c0dbb289655a7225a07950fd5a650f563b2699639244c9a6244562726e96255bac20a7914e5f2758e5d2e8c2ee5ba45772e8a15d05cc57611881726c08401014c35e0145dff2979dfd46dca5646d5da77698de180cc7be2e95e1f2d695ed77cc43a3b8842d3c5ca4a2698f1576bc6c61af882d767cd063515ce33059545598cdaa2569661721c72a21e5c431eea0fd590ca4a2909641246c9ba2465bf7237a239320c8de32059fb2929c2d582c8fe78755bf3379b9e1bb897a20f9bb156accc2856514b23188d2452555f2cb8c21555c82e20987ba23b554706b94d723694d31ee887d52ccbda3644fb73219cdd246ca422464f0755595be321955d244ca422444e4f29e9c411bcc6f224d41c703e8b7238c41bb06e81c533fc0c65ef4c9b031874d1d4c7ba2359ddd060c1824cf87525358e4e06088c63ed475380c8f060b58c9a80c8cfe3938f0627480be2708a626e7893631b86ca2d48cee3e78eee2318751) (ReplayFast.packedGroup 6 0x7c89fb535cc5f635c8d861ab8f0e50c944e524863e3914c3f03a821a72d82a27b18c3d3c3e152391d91a85c99610ded6367ef964a2fb99b908fc0ea08b88de08681763ae858a16381e200e82fe78889d632d823e72d8e5e72082e27dd9dd629989920a784b23728e466afa3160de9f2200384ba2d082f674c8aae2ac8b1a1f38a3a349866e37886b23c3948a59195c65629b865794f0f58f8cee3e38e3a60b920a3c38f17556a17e5594f0f65284ce64a4e473918e320ed83aa119a14210d4e471dc879e0229e2610d4dcb4f88e4653c423f03a821a3ae858a16381e200e82fe78889d609382ce08f819a7b1818e1c18c3e1aa86b21ea9d1601f8a2a372a31e53b94ba53994f279594b5372ccb6105840230a8a9e2ab8b6638c94f258f981930fc18e89f87aa01f8a0710ba18e10f423f07893a608f81e248282fe03a822e16381e258f821a32d88de22281761629e222758c3e391819e1c18dca28187623bdcb566634dcb38c879e10f4a0701fa3151c1c3b686785e108fc0ea08b88de222821a05d858a16381e278885ce08f8c3e078858e16280ea086817608b824e173823e7888a0639182fe58f86b21aa82ce32d88de275819e0648e4a372870601fa3161d89ca1372dae60ed8b362cc8dc91c1c176391870638c4e4b08e82f5391d4ba52d9ef6531470758f8a6632d81761d8879e10d83f211d87ce37289822638a3a340a3021c14dcb378a1525db97722684a0751a94164f8a2a2523479f8509ae91c1d5ca56c9a7a1c1423f5229646571a30e57941e300e82fe03a9e223ae81e20a382a20a782a60aaa02a086822e22288de1e7823e48393764e28e4a4ed9fae19b9322182a3064aa479f26e80ea78882fe00e8eba07882a60a7a02a210822e237888a08682aa0a8879e2a28f3e3d18e3a3c08f2a26e8a06477a2d247b4a0705d8a064bc92ee7529eda4a28bee8249305281c9ba85fa2d248a494748fa2d24bd48432908a464db479f26e822e2228a8a26e8f463ca879e3cf8f0221092264bc92ee4bd8b561ec8c7a3d6a2b5210cf463ca8cca8b49e2e48f479f492a2d24c0423f4ec964205d82aa0a893224bf920e3428a6a0baa17e38f8e3a3cf8a8a2b8894658b9eb658c41e30bf80ea78889d60b8858a078800a003815201f808208b888a178823e10f843617d86aa1ac80ea162858e1e784022a78aae2d98e32391479f162858e7b1879e4ef93ea54b8f4247b93024bd87d64b8479f16292fe483932218e996508fc9d603a858a078800a0b88082178815208b88de222821a05d807e09382fe788823d178dae60ed8b261e8423f163858a08f8e32859979e2ba9aea28289822408a2628aa14232e85f65c98d8a1ab9d164f6423f4919226488923e7959235078c58a16382fe03a9e22275823e07885e22f4a2863b8879e1e8888a25f9ae68598e45178c1e208f8a9e2a680ea78889d60bf9eb20b8824e162858e3ae803a0a1802200b890608e8a060ed87ce78885e23668e4a27c8dca21092b648995f24bd4dcb48191fe2938dc927cc8ba5024843210936e5c592c5210c6560a68cc626e8d9a2919f965008f3e2d59b7227c923a8be884236a4e4b4bf93764e2920e1958cce29187b222e8bee84645e33928d2a2998f0e29f8a3a3408ef617892ce48192f67be9319178cd2a17893c64334ef74b5939a4c885da3c54e4b3bd93b639293b13bdcf0e3928ef654b9301392cd7288e85f67eb843219b83f9281c23a1ea830e28186aa89f820e8304dcb3728e326af879e2228b565004dcb52f93de4f59e5a4f04a0708e802e1ea9ec60c386aa89f8402083a10610c41e3163858a03a89d60b8823e2a89a4e2a79e220bf9eb20938eba00e8b422ba8aee2bc8286008802e241823a1f38a06372876208a817607885f63618d721ab9efe39293d9500d3fe55893fe5c595c14f6d3da481920e47a95f247753db3c3940226e93da86192b9500d2fe4dd938a1958cce6fe53db26e971686193193c3d24e4e893b657c92dd392cf0e4f69c2a85f8e4a3f69cae22993913c3c8a622e9465078c22a1f38a6628e8d023499f923c381e219b94021ac8ef668a940b2299369500d3c63bd93da70a9f6a6e18f1648153c73bd9c2a1769f693c3cf0e54b92b65c592f53c3d3764ec9fc22ee99c1372c9d60b8823a2418b42093858a163879a22289a23309fa235c8a6628e8dca3c38d021ad85ce4f192d64ec8f164e653c74fa8a464ff4d7317d8dea3614a0729f8a0637b972d281ca1a28185f6364423f162858e03a89d60b882fe7889e8e0e1823e1c887a21e68b422c9888a4f19e7629f99124918d722908a4653853c7241828535cd4be4ff423f163838603a89d60b882fe0a1802208f85f603a9e220bf858a0ed89d60b89e8e1638b6638c879e2228e451f9c98a28e423f16380ea78889d60b882fe7a3828600b890608e823e1f9858a00883b60e18d714efc9ba7e593e935cc0ea78889d60b882fe7a38b6638c879e083830e35c4e47489952e4914d73)))) (q (q (q (ReplayFast.packedGroup 6 0x3dccf6a3dc80ed686c70e2278bee7d99d69670cc2666759bb19f82ba0c48a3689b59b309d893d656c682382c1a681e488f1c3888e2fda1ca3828fa9598db723c08bee22b9661643c626768438b7dc8389639c9067b842ff31782fd636c2963b658bb0cf9109629c10a69158a30cc9109625ccd212d588b2388829621c39218d98ba16c98e5604c39260458170e49815611c34245f583b158845d60dc80277e551b0b59a861e8550f5468d0a5439fd61769c0e150581f0eb845e3368fad606c3ae82d83aa2ad800a0ad5817127981318d98d9582c03600f82f6582579f1839b815dcc4fa12d576f2019cd95d8c9d26e4425b08c82595c9c06e77e57174448c7e44e570f7738f3958dc70e58d56b70219f795abd6826bd564b0db8a3676256470698a71590dd4626856372fe9d5150ad42a2b856333439e6d58bdcce3d5561b26e889a584a03a3c08f0a3cf8fd22a289e6758561326e8cc627d89e20a255eb31e8cc65d855e75c495e35bb8d2e5c855df06987aa7398f7208655db7b59da5573ca5e28e55cb0a89eb9377cc1637755c318b9c2156dd5b228c8a162389b4232a896608ea21e052a25271255b328c8a1623886e2055882156aca622f69dc5567c8067e1559b2bd9da914ccb0a14c5593487924a1919fae493558f0eb845e877558b29686de207558367d990e11298e955fc6820728de628b8a36221899a0c7556f331956d55eca5231e9b590d3cd2a0d35573773846e7bf556f321a195520c8ea6e588ed059c8ae71f410f0438165504d48250454972409af5521da9a228541f0a8830d05fc17e88b541b5209419504d412507548352194963239481521cc7e3219485559d9566578c2e656556307d81ee5e5541331e9411383ca7e383555f0fa98c5556cdbe268553f55b961a5848c8e55c55330d78362123552f5e682025f555272688b925574db30a79bd534eca7e36c8d3953bccc677654e72338b5265d54e32c79a922dc54c706aa015528c2f20c3549368d9a393b0c05e3b086d1523cd127f6547f03480ea0b48efd51ee16215b9b1951cd4726298ada62854732b98ade686546f2fe817e75b8d9d51acf026dc8faa2568d9d519ccc633a545369f9f95513cd0e18f849e7659cad512c6aa1ac9965511cd06760543b6cd943728d836d50cc0b60ec542f0e48ec63a4854150ac87e3cf54176d39cad503de16379540b3dc8bad500c14e05780414fac2ba0c453df191a2dd2a5e11e337a04e15f46bb1ae8a954f6e12a2509b9a20589ce76653d71198b266b0412f1f28ba628d812d4f1c97a15b8f594f0caf284d50cf2c98f5b6b983b602c89a1011cf5a81480464474f5b7ea91f53c5d0ce3c58f5a13984ca60e53bf44492d20cc91e9433d0ce4ef989613798854efc4ce13a9889433d81260584d26074f5b3c5983613698453c5c4ee13884d666c4f0f007800e03b4e473158c6214d4e431e18b7138fca360c74dcb19c9fad35cc0967cc4c3f19f85952f9c1ca29c4a4f0a9819a0c3496703a89d629686de6d088e2259879a0999b060529d5d1c1c8966fe45e315484b1144c3be63544bb76c88f10bfc51269341e3008802e075408b00280220a18e5d00eceba162858e078803a0bf80ea78889d6022815249085e209382ce0a18022241870612e8be6556958a55e95823328a4e35c94161ea860a30f4d7316384ba07880ea78882fe00e808a05492423ae85e20938be6559957a5608a4e162955a5628cca2758286008870624182ce18e8c3f5629e4e86599665638c6e1aa8d8679aa1652f9ceba162858e1ab87aa55694165629582559a2f23329e4e5638dea864959112ec1e203a9e224dc808a0bf803a3ae85e209381e216284b9178c0ea2758e5e0b8829e80a44bb12e93a65ad9e5a4e544bb0549f924e984ba5669e5657844bb4be920a53a93950dec49e4be423f1769321022ceba162858e078803a03a821a05d823e17d8c3e37280ea78882fe078858e162821a05d822e237823e00e8eba17d8c3e17889d60e6837a02286b6358843e88e9fe26af8b0a01f8ab212e82e1022c0ea163858a086823e2f99e220bf81e205d822e237803a3ae85f630f85e289f869a022846e10e4be717d89d63449fae37a9fda19ba27e82d9c8239145e3556941655f957a56095660a68a763c587b223d8a4e0ba863a38f8e423be9526343a092564439b12c80fe09082e10dec03a1638eba08f85f630f80ea08b88de222821a05d858a07882fe7888d720e6808a093a27e7eb85e2854837a2f995b656c9c4e5734be77bd8f5a57a45e350c948a51a947e5248cce796408b08f85f603a821a162858e2758e5e02283aa17884666af842d022c0ea27582e20a7828e7208e5e163858a086839a00e8eba08f85f630f822e0789e2239187722f9842e0229e252f9c22e237888a08681763b88be60039d32122860a19b8f0e4eb92fa3d6ccce3d695da6fe95dd3d6def64e94f0f50c948a5139e365244e471e89abe38c439b27596a60e68e326af8ee2) (ReplayFast.packedGroup 6 0x2729bed3edc9ae3ed4cab2968ca93dbc6323db46db01786d943ccc467fc8ae10eede620ee80b26aa4e5b0a8a0061ea434b2b98e5a0d250eb1a2908e1a650e701e841e2059f4677e447f11fa04d142c50a437c24661044bf12f8b91436d2d2461833e44450d313584de62d46f329686f10f0d8ca61d83c265d50c76189821430defe6bd43ff00383fd2b7cade69250bf27580e60b850bb441917a0cf92411b8c82a23b86e220b50b711d9f2542bc4ee66850ab48883924ad50a7429a24a83750a747d91760d09209426caa273d508318b9445412cc1655f501f1a08c1607295da55f8dae5034d9f2659d39314cc6e31e950e44b4b6f1af8c6e31f8c7a407950e414494f0608045006c01a40b41632908c865cd403f2248a46253895a2a29dba3ea403729187b2803946a3678f3e2538a8900acb5a727401b41a906241281622db907222989ba2928a8a3d18f2a006803e00d802a3149d2a8b4900d314d06241281622db907222989ba2928a8a3d09b6267e85824074b6f22989ba4298f3e2a28ae228f89e62788b6e414909a401907a2a08bee75e8c523f4870e3c2903e213908227381760a8831a198a05d429db72428907a3728b6e401509b29f9099428cd0e75e509b3729609420c9ce29786be006803e24d99b26e44ebb3318eb941fc2a27b14ebb26e8d0e8394e5319c9d1534fe2e689d4ac31758a5226b8d0a31e98dd058c1622a98ac23ae8fe92b0d51640d4aa7619903520cc9d6383416341a903620c816229786be2a989d26fa89366e4824e31b8ac27fe8ced2b0c01a00f803600a8f8e3e49b723a0967641e901e63c9a5a74a4aa740d90620d08fe9058c16243988e620c906a589a1aa4128aa63448ac22fa8bf640f86be2d49a1634f8e527e386ce3d190a63caa1e65c790ad394c01a00f803600a90d24288ae28798f4642a8f2a5c74ac343988e6589a1aa41286be006803e00d802a2b08b526858d3e39490d22b88f4a3dfa29e4204e537e39dba7744d3f43690e92b0d0e643090be2b88f4a3dfa29e41f4aa743988e641286be2b08ab63068dfa68b9a1e2fb8d3d058d05240f883241a9062290816229886be1b18b522a9882e05690152a9cbaa57b416329886be00686c600d88ee058483341a8aca2a9903637f8e5232ba1aa426883243d90ba43a509b41c904a40d8dfe39488a6589801a00f803600a8a4a2a28f426d89b8a31e9d2d394d04a1af86c639490f243190fa229a01e34285d62928f426d891b635190de2ea909a2969dae81d881d394e1aa42d8a5a4189ffa39488e668950b754590b63fa5a370a5a1ed66ccca609f59471869579649c1a650758f323f86c22748e0d638c9d22978935582cd1258258df3509b627354163208881e2f6816162fc67e0ae831938fc67e6cd82ba38f589b65185b2649588728d8d81548c61a548583b0d1912d548cd0e2fb8da5545c34241855132748935543c9d266c550b2898a1a268550705580e208b4eb32858eb1540ca5e6e454ff3378df9424ca4a8bb9e19423d08e19a867218290924a954fb0cf912d435c2860029d71427d1820cf910d425cc8e58e509326e928e4ac921e3439e85423c66a4aa4fef26b8fdb72b9c023ed416f05b8fda19a92513f6c16e14e92522a081a67b49ec63f68a2a0bc897a2678f5a2ab8b320ff84913f6c1a67b4848612582f269a416f05b921a14e84420e48fda6068fee63150872d594fd3fbc6364974fdb19c885105bc16e4868fee0a59096332908a42183923f6860a19c854e4279e824234fdb422908648683620d7836642398123f686b2621508b0d8835e069866a1214fdb0e4863663898be63c85b21aa98e905bc58e3f682a27b1921a14e90d60e4816e00a803e4248eba422a1aa42683aa12c8b5612798dd05bd21a0a89ec63f690d60e48d2a6de83f614e816e53e9cb603f950263898be18198ea16c925d540c2a27b190d66de83f61ab86b2497988660454ff22993fd53ecb7252798cd05bd21a0a89ec63f690d60e48d2a6de853a0d7981a60e9ae60eba0b60ea94a67a9860a19c86ae1aaa2962a69dee0c3800a08695220e082e628c816e626950e22188e2544951654250d754094fe541845653e4fdb49f8dca2144edb06a8c252ffca623934a8f809870e78c48534a08bfe49892762148a8e3f686464974a8f18f925d214d012405885211081a619a9ed27b18fda57282b64978a1625e8cce72b917e34395de3f589be49c8f4e7e38a4249aa00268d4853494925e2fc9e123f48fd63c28f4e2a3925a80594c605d926e22990d621489e28024a8f3b6917e7848fce3a6858e495849e2a3854169ec8c62b84edb7848fce3a682963b692192ffcbfe189862e3f6d25a59192512ffd27669e9646494925e7848fda3b5834245f85862ff925569ed25a4979a7772b8fce3ca927a26e9a4f8b4921968ecbee51a542b2298bee50a5a3756c9265686c30e28c9ba5545c9c26f98b523e389623c09b723439a1a5455a2b2d48961548ccce3329521)) (q (ReplayFast.packedGroup 6 0x28c8a1605588da06a882201b821d618c8ba6c549131b289113b7c62679b4bbf2d488ce31146d32b686d23b78bbd608d2d61749321602c346442574b297a1d11b4cada01586d15cec8ba469558b4608bf646754534cc93720d0919950dc00a6b143e704183be0f951db2f6961d475ca6220a51d315989a126cd1d647489a626c91d938dc4660864daf7d68281348cd1e3489b8e7cf425726c8255340c76e2764be305b925912ac35e0d88489116c8ba5149aed0d3c00e12a429311682920d38be24ae918e4c78dae34092e136bcbe20d38292162918d340d32231f8a4a3328cea5cd930e234925e00e91192f8ca360d38e363948dae2f8845a34085da5628a4a50d849e115920e0ba863a0cc85c244d8eae3d39bde4d7803a49e543750d958b4e9a24e48254374bf92263cccc7e3a7e1fa67e4e870cc911538dcdae1168be20a491a6462845646a4daf0a48dae4698be211691aa31f99fa3ee8f2a87d917936bc58a0d34be34b4845a4b589ba2928292461834e4888dae4a18e364b09bde3d18f2a8b48be138dcb564b4845a2928a360d382924618e5216292b633293fe4ef88a66fd92c936bd2d64888b564b489ba28d834e0a4918639491ea16287164ad4d436b8a1592f8c58a4ad434f0d38a36116930a4af93424cf84564b9836e1afc94e47d466787d922d172c32a47b44f70cf91190a4c29213d92d10a4c5ca13d845a3478d124e9931e176829232c8b062be92422d58c7e4828a2e2848cee3e49b623cc92764dc882e05686430c891310a4cd422f884f611693a64828642093931e176924231fa1f68a88fa24dc8e366e582920329359190c45a4c793a67be92fa1998cde1768c7e3478d122849b222508972273935a2d48cee3e49b623cc93721af8dae19092a60e88c0e2dc8b3d36bda121ac99dd350c4f6116931e4e985da2728d0209593952f8c4f60d3933d13dc2c2116834e28d84f64d0930a4af84564b9836e42944f713d9f16172d4360b0859d13dc5ca26f82c213d833e0ca859e1168c7e2928d223448a3628b836e47c910267e8fbe3ee8f4e3ca8a8a33b888a2d49f8e47e8be247f44f713d8a360db82c27f144f7116932217685ca2928d1e3448a363408a124bf832a483867236b8c6e0c4897a6c8824e13d8e863ee8d4136bc2c228d8a120c49efe25e9f59172c2c21678a36172832a0db91e9172c45a28d85ca0ca9821172c9be28d8d0217682560ca836e481445b344845a46b8dae1724e970ca921136bd3aa3448a360ca836e48447430cf9139172c59e116cd124c9834e4d1845a3478a363408e5248487421828666373866e12d93024ab93b212782ea7bd9eaa5d28e961738eaa172845262647430d38d124d1874228d8e52484845a340858a4ec93264c0974a17386b51d0cd1228d834e4d18e52484845a3478a262848a7e36b93b24ea89ba16293b229d932612d93020a6863a12794ea3329eaa5ce939e3a789d21d082ce6e88f2d32acaf22bb9b912f8ccaa5629b960568be1116cd124b6434f344845a0d392d9185c6164b4434f344869e180845a2c0834e36d994d0d3c34e11692d260286170cd91e90d3dada28d836e11692d60d391e90eedb3e0ee445b1a7845a28d836e165445b116861661891f1185c61611698de4e999b30d39209637c5de0cd920e71499f962dd1f20cd931d188dc160b8461728d86220db86161a790a5619cb2e1cd46d74978612494461711686161b598630d39321608c36e47c47432749b21185c6161b5ca36188836e11685de1a786d631f920d1b5cd12180994a34486023478a1232d8cb28288b062bb890a2749b220b5993e5ec986e64d87420f286d5188c60a11685de344869e1808d1e28d84b618898225e79ada74591ed608d82218891f1608c60a1a78a360c482a2166580b28d9d15188c62218592e1116cd12525869e1808d1e4c9845a12d9302183849e6698db666d445b34498225258d124c992ae184869e180845a36d92ae1849931560c34644e445b34899e21588dce63a99f6560845a100811e602582319e8d1228d982244e832e4fa9211608d326525869e180831e484861664c431f0ae81a60c7549717493252c0c5d64ae43ff24194950e0cb8e1038b020ff83815dcc73a2dc4e7f496928219591e1386ca2223e8a0a76f8e6e1dc88290eccb3211a8c2a00783b1145ce1a39f437f145837d589e01240c561f01ba28503ec73a03e48ff2c688fd582c51a56755ef24088fa32e48ff24088fe2ba9e0556fcb82308559f01ca2c53c8c06223f89060428f2155fc96a84b4c1f2a68a9e3074e7339c88c222e916539cd162234961d2c5ca7a25f886a28e444b2bb8cb90f9cb7e1128b1639c83e555dccd66c255074cf940f6dd91a60d190fd4f1c99e4f1434b294940d017c05e0d24ae723895051b6cae61b6425b137825954dc5525dc5517083959d3adceb6006546b01aa2390dcc4260dc412b04aa1f11afc6be56f4a0329b8a01511c89655d540f26b953543ec9d277f50f7) (ReplayFast.packedGroup 6 0x3183d132accaa2d945430e4854121fcbee21f5f2309e8a5a8ae47eb31b87e97c4e27a08a5ef74f4a2d17bad3d277256534f49cdd05fc8ae2d4817d506c7ba5339d8500dc89200d4d3f2948d3d504d412506487721d96517a5ca9a7a54b031778b017b6ca5289d55eb26b95e94f1c9864f1431f19d831d7b5c9464ce46f327486f15dbc07a5db559318295917b3c636732551b0b6951936cc99236c581b0d7981955cc36255c5ebb1479c557addb061e95eb3045a26114bdb4214b9b957a2df7210b474b2d489c21d24a032258a0179bc68230155df0699db25775e5b32a8b61795dab60c65cb30aa867672c5e4f749862178cc9d209d9c5618885067495e2b2c99911533ca7a33894cd786cad232786ee5d846230a89b7a1885e1751e857d348cd12297974a8219b99301cd223015dd37748a713e6cba680c8a0e3e69b991bcc2721bc5dff2fda2553dcc8fa3dc5ddb6eb9b8d774c26609c9dcd771c6ea24f55c32fe803e5705dbb21e801976cc35e0d884853c7cbca3c75daf0069f39769ca1628da0c9723c8b27235da32828a2220b5d970b9830d50cc9a26cf9431505d4161a953eb19d93e9760c2a26de830e0bb9c160865d7b17e9eed75ccbd68195d6f1a09d627bf801a6965d631a0904a072899e0c65d5f35a8dfd754ccde19f8de1414cb1a7db9ab9378cde24148de5752cfae2f19bfd6ead7fa6ea98fd74ec6821245a5330a90b66945d331fc880e28e5d2f10c949610e4eff008829e3bf5d2b10ca1ba10e5c9f2ac9c9d6e3cc160069b8d741ca2a0c35c9f2af8c21719cbda71954d706a94d53e0c1aa3e05c972d68c4571dc1aa0c6402b227802970bcbf65325c2b22e8c45708ddf60708041703ccc678a5c0319f83196f5c19a02e50533448dfd27bc1ca69c49b329b8cca2d4889e6f9870e3e39a363c089ed05fc70e05f49474e590524db88ba291939a26e8a8a3d18f2a26c89456e1cb5671d5b777df84316d6e23e08a49b316289b16c8cb526aac9c225856372d59ae1377c66e37754fb82588e94e8c29284e49b34c693966d689b2414936e4e7939a7e38f3e6dc9aaa53e93a24818d0e3319cae7599e1275e9d6a4bd860a4a893822fa96360ae9b216aacdca6aa5b5b26c90524db93964c69b5a4b385da1165b5b4e585824bd939a33290524db8a5622e93fe2d5923d58dd0524db94c659193824a886467085623341896153ed3a28369399414c7d22a1d3964db931a53e96224bd90526d6933a183939a26e8cca0d1912e0cd920665692a2351939e6dd96362a1927283b938248f8bf68b49c968a756376f796362a25b7770a8f45351c9ba2928d0a17586a63b28ece3b49b623ca8f4e3518cfa30e8a896d6d4fa6d6939e71392716d6d0525889bd5414d1a26aa9b7658892f653e904e4148dca19c939e292939a332833e44b9f926d693fe23188a64d5938256ca0cd6d6d04e4148b526e19355588d6224ce9bfa7009b5a58894fa7359c9e49c5c0344b96220d193396d6d62274156372299b5a4d556231629aaa53e9c264e7904e41482ba58d9f920db9ec680594c656c92a205d938258893562fd870e78ca01d58dd12e0cf963553ed3a270393a234394fa4ce861a4e689ba7a1923d53ed4fa58dc58a46854fb53e9c2e6dd9c020ae93a2343904e41486627b1a01653187aa0c492a205d938256c864622996364d55c2f26f93a24bd939a70b9cad700d20674a9aaa1629c0174ad3a2703d2f64e69cae3f38f2a26e9c0d741d33a73dc3424685bd74bd939a1159bd5727cbda3449d8a19f82a2337883e298815a6de995a76b836e30a87aa28c9c9d735c36e28d8dfe6cd5c9f20b95b27275ccf0fca03172cdefe7738319729ca1228b8821727ce6e10d5c4f29885f62f6a14d70bcfce70acf2a703e2d248f5c030cd93396fec3364815bd716392cd6e8c15e8385b9323880ea890487f229887d6e2cbca0fc8439052c14a7295b872b987a96e0c80610f5b770d093396d6dbda4e05b4f2799d796c8c1ca7d2a095626c0ea62655bb22795ba00a4e5710f842e8a2a149271c6621ea402b27180ca00a46db39586d96c6d02a41b85d640c5b172c092bd6c2c42e486549701da2d9177c5de5254b032c092d96b9c22a01882256b8ccca4ff540b27482d6502547f0b7947d6b7c4ee64a497325c89762cf48771b086c621d80196b6c32a4775ac32978d163248d89573c8fa5735a7f2b38cd669f80416aad1a2481832a4e55a9312b857d69fc4ae31a56172ac8ce25855a6b485832a46c5a5b77382b50e2c9d20e25a53049830d692c9ba2a2438b2979a520e29501250ca5e2505a2709182f5687c8d24ff5a170039fb93c3caf62d9447f592847e0c641d702581da07582f27458f0d677c02e7f758df28d8a167ba5633269963153dcab26b754b329894b1438d9fa23490e14f8d1de49092460be8d2a0cd832a4f8a05a48b54bb490833648b53e34f894b7488922a489845649253e352d94ba53da1224f8589b2759d05435c1e24354157))) (q (q (ReplayFast.packedGroup 6 0x56c831617392a64be924280383921a98ec63b38e923ca9c6e8b4432756c831613e8e6a3e991a60c99f464824fa717392a646992fa490a00e0a58cca1a9839271c4e6b56c84fa4cf4b6f39a8fa50f4ddca2d780c63e78e660f444fb0c585ce13e8b6e4c992ae18483360d0834648491ae44e858614693024d89eea4924b6f13e95b24d1451f2318b524ff451b1469cb513ec31656c8a7e14784fa429894e6fb91e647c8612173853a33286863ec920623e89d24f8a16271844fb14789ba0c595b20d0834663da08613e96061738586409902280386227149d9d13ec2a234289ba1738cca1838f5234f8c6e2db9f9a3f78c5244b89d209d9c566e782e228584fa449806e0c3824a70886a644aa1163b45f9b34285ce3328f522db8c6e34f950e81992a1543c2a22748276188950e8019b9e72d9f99821d5b20c589ba14783420d198f6460a0667d19189819ccca1848d4563dc5ce463902e40a911a18885864c692e28038c7a594451f56c86be56c83164c2a0668b585ce332a08a821911e14e82a24a48a7e23e89d209d9eba0b88a16296851e52983120c3933248b950e02588be0e4806e03c87761d7955a63d608b332903640c85ce188a085819d5b20c5a0664b99f4719f82ba11f9f45819d1924c2929226e863648b9f330e499b35f58ac33a48f8e8b4462327482767cc86210c5c31666c95b225392110c5e08a4ea95b2819a08a4c783160698682416940e75b82a2745826e42f8a1628d92424d69eba8758b5e4e58cc22b0608b81995b282283460c581a644e608b819868256c85ce0d18316069940e745911a2858a367aea1d644b8cc23ec606756c934656c8682173a0667458a1628d9eba8758cc24c2a0873ec9ed5819d5b20c581a6695c16a44743171a083160c68a36267a1d566ce086695a06666c89ba17391f216191ee1839ef64f86087819833666c606756c86bd7cdd3424e98efb0cd920d23dc8f62948ef97c8d9b24cf5a5742995b316385453eecae22299389151c5ee49f927a45f85ee49d8a4a26f925e4059012173845a49a8546478a0664429f927c89f363ef8fba3d38f2a6f79a56499925a56c836d7c8cc6e31e9f22251606717ba05f0cf9275151c5ee1515dc709e89ce771589362491fd738d1fe7389201113c44e64155db1a08c1607295d97d0cc168215e2f7c19e963085db33219ed5568d7e65689999767d2e27b692f5568c7da65c543f6dc90824aa4c0719e8c053eccc7a2949e2e3ec9f353dbd43e3db4dcf373934136acda636a8d063438cce5685cef4c1957a4bd4dcf4d28dce7b55c932d492e96fbc58647b55af2d69c9200a55634ed9322192920d54bd56254b53fb19286464fe54272a79f413dbcf6e82295ad3dbcf6e5095a5b18f9e8546fca6e89151bb46f852e46e57037bf9a59509d70250959471a081a657f9db205482b5624c52e47e57d73329ced581c58644556032ee9d9d57fc1a608651d315a91d1473cd06331a0666fb51cb4689946463420708197d5456e05e45651c347391ca55e91c157dd2aa4ed8bfa4e2549b57d960657f9602373ca5231e89ae526440f103989115cc56e15c40336998031347c9023478dce3764d730828d71831cc1600683628314dcf29f8dce3d7416b503816a46460e37308c6a69960df01a838576ec6c21b19db9541c3625189f9d215c85604a416b0cf950500cc0322f08169825e0966305d4b2f49d496eae0b61179ba96cecb3211a9b3961bd86e5ec83ca64f58e388e80866384f5f28e812630a41f75ec81f65fe4adf3449eed033c73a23c404b01280ce2b7409b0268f5d832c06a8406097825986d763cdc63634d972848d95371ca127634b932e48b2a3718c1939cc8ce39c60c711c8c05830d24a4ab83924c060a34d1a09b0d091ad825c3be5ec5a8f2e69a8e3208401590ca8259041434f8924904ec076021882d000c13a0008141821c67a84c58e314c85267f898e21695acb2bd9ac9820c73a1bf607b041813d2dac78e2da4e2f1ce80f1097ce2e09760770d1910515cc57226845bb018821616e516323491612dacb1a2da516322e88c64585d9b2bf9d99819cfb2820605f55e912d813c06284f603b8b2934980ce0322d2932a18992e180cd30a4d2863e4b95d932858a121a09d91803e032803928e183928980cd30a4a486364b95fbb7eea032184862e4ca60334a3861a4ac600f184861e4b85d937648dd9802dfd22fb8bf24a74b9f2e7a3117fec8b645b5fdf06093417f6d24657a92497f5e28246a5fd34ac8bf64e45fcf4bea2d24905aff2e385766bf84011c4c7128315fbb4a4930a19193497edd20a7eac94e4e95d9f2959d9d7e1d5ea44d5f7f4608bf246c5ad715d9ad57ded3aa2ee937163fcb5a6644447630844663f494f0be894d7a2de8a77c5eb323e9eb17dacea26365f676b084b666d5f4b327a0857d1c2ba19f8cde8265f3f64b84d66205f3b2d789613adc01a06a8eb5733dcce881403300c9fd177eddfa10f5f3313e9d257c9cb5e) (ReplayFast.packedGroup 6 0x2158a396a9c0826a95f474ad928619391e97d0c5228af5f27361a23a10f5c3770d913d702d20e70292fd144d7c214498816e0c8026e05ef74419102445864e4435eeb7f6924d70ddc364454f0726e8f068ba5ee732d83920cc94126345c3770d910d78ed1aa0cf913543dccc643d5c0b0a6865678e9c0974fc32a4624ea363686523a89d3d750d8da1948e9a3f39d4154ac9ba73f4e6b39a89ba55e93fa56c952a73f55c77b993a554ac65254a554f22e937553cd2fe483864e4aa548b5639ee653c948a571864e5535ee744d833248347431d091ad7aec9462909e935eb93fd79fd2fa482a15a4a94e6b47a8332444464322988d244a43e339a83e219091a5718ce864be4d43350a2d139ace6a482464f1939c61395e2623955e63231a215780c3927c94c8b31e9e012eccc8a2ec5dfb37e9a2d779cbf279f5ba30c59ba1773c0ea72d89d60a89b7a09b82621619c3e7734dd31cb89a2374888575ec60237f994d733ccda3349a66344831675e94b236e9ccd6dddb7610f5dcf0109b066f55dbb6f788c62d6a2ad3b6c31a3b69a0d686c1aa68653e723493e5708dff23f041d7767831a70881d5767c66a5c05d9b2dc89d65665d0701aa271293c2a20ea83ae70f8a4e2a68ab22748cba6f05c7341f82a27459efe0c6981a2858a3206681aa71c8e3173bc20e8b05c730d69abe80a822e7b988e571bcc2e65f5c47823894539dce3279d9aea2d98a9e39d5c3f2a0a0b6741a16151fc5326af807e7ec4ce7037907e3ad82a22a09d160c687aa28a81aa2ae8ace339947d6a9daa677e5bc32859bc170dc39219498c543cc66a7b190f27b45bab2f39ba968ec89668e49ab26aa1fd39cc1e639c416b079816911fc67e11f5bfb0c59c356fcc20a813438b6fa83894f1c316711499326493c5391c3163915bef0c59bf114dc31614d46070c5860517fc31617f46030c5860169fc8167664f9b2a78f990eede620ee541718694153bfc9063bf44bf0ff84bd2b2caca69f46d31f686d15e7c5d25e75bc7072801a7735b4b76e9ae61ea5aef0c58bda83d9d7969ecd0e2d589ba2584dab2fc8da9146c3160b2447f0ae847d0c5c3161469e91624c7ba2369f1a39382f20bb815601045fb1ee88d669c9d02624881d17cc9a626f91a1146c31617e85f20cd851a47858477329675146c5f261183461465a4f7fd93fd146c31617e910a0c59bea17e851a161927a4969272693926569dca421475a4f29098bb332851d611c31617e984617cc31617c85fa498589301e9de5580c336478558362e917d55ed2160cc913d543dcae75992fd4fed1e60cc910d46ed1b20cf913d14be112809937e2b99365116c61a4fe431711693aa14b831611693ad17bdb728369fc514bc45a4c785ee14b845a173933e18693a6750957a3f293966d89eba5808a5a4dc46232859c3d14bc45a4c785ee116933e4698d06173861a4e989ca55e967668a93963f2935a6d8852e580937117bc5ee49d845b18891ba11692120cd9345188c31611693ba188845a4c9462346e845a54393464ec96763f58f4e560907241b8622146939e69e9361543c45a82891bb11685ee49f515b6de8eb67054dcf46691824659bc64674b4b46e910d151d646531929d116c546116858647285824c2445b2d2854637385861738d06186834229291aa33189ba800845a4564dcf1518586151858237351bb0729129373d1920c58b4a341854629285ce26f845a37390a60cf93424cc911e331852e591932e7eea0012d2c5460c58b4a0d0858646c4b4b0c5934a17b9281151c5462d291ba4b88d061739b6e1899cc9526c34246251cb0d0918d46ec3162d29329351c34246c4b4b15183162d28316351861a292833634285ce47b920e33389ba55ea00211698926fe4d4718685ce0d18d464bf9022409911673b83421889189351c61a292834634283423339cae8008fca6d891b64568d464d7851a44d515b1a785ce46a9196514852e4724b4b1738b4a4ed930626e9ef6493515713d918d151c5464559159151c5460c5915a17b91ba49e85ee49689ba471dcae3f391c33ca9a4d46ed1ba16391b146ec2c269a515b15190b31af9341151c54642c915717b925d42cd30a151c5460c590b217b9a764a0514f26ea2d142cdbee342831629285ce4d2863e3339cae8008fca3f59b623d39b4a6bb915631b914e456851a42c950e526515b0c585ce47191ba47051572928a8a26e9341453c5ce234914a455914e14b91596fbc3161519bee17b816e62e5bef4d2934248b98f72d58501151d2e617b92590c5c5460c593a5577d73a4664547151831657796070d19135577c5460c593b257796063be8a4a173851a4d79bde3d58ed64c892aa18486a5581c31615195de6568ef9577c5460c58e970d091a9151c5461638e9556cd2120cc91394f8c3627898f39151c5463a550f3285897a5774fa72298bf643c4e970c59341301cc067d0801939ad1760cf910113ed18e0ca91f10c9ce9646b43170c9858613e8e6a)) (q (ReplayFast.packedGroup 6 0x303994a6ca993d0c8c28e4be905a4c7906244c93aa03093a60f793ae72b863e3f395ea3ca8946772935a36a858e4699e4a0c88c6e14f920936ad3a64ea931e4be9cae3f38f2a4b48c7e75f9e350f7c28e4be93a6332905a418913203083de16391a62728b560f890ee7679d626e893862ea88ae81b43df4be93a6332905a4c793aa39d823e1678e520a89d6e3ec8f050a3c3de0a3474346c9e9e46143df16285823a7915643683de130c33e46a43df0cf89ba29290e2461428f030828e1638742030828e130858e0f7915644f8fe244d91163f790fe18f85027928daa57a8b5e31b8946448853f7719d9d130c0c20a3858e1d0828e16384c20f7d48a29283de78e44c329291364458cca36a9d622d586424ff428f0a385ce1ac86aa13086aa173859e427853e3d493ba4c092da0cc944e42a92113d4c5ce37792b64b7863e5124ddf37792fe395deca7914ddf115849e4f944c30a49f5e3778dda3308e9e42784c239593024b6849e64b4e573428f523cc8fb231b92ca251948222a9981130dfc264b428f130859e427853e39593ba4c090724ec92da41b9cae0cc9e363f392120a38f2a19a9d163ed97023c1ca167114e57427853e1118e5619a833255e93be3c1920d395ce564b59fc24bf93e74ed9c0a51390ab0b99d15395deca79192b64b7863e64c44471118e5514fd13e445863e14f509f0719119130c59e3a781c619b84c242793024b6849e0cc99167c39211427c66e0cc8e863cc93be6d495c93a1dfc24839f0e64544c30718e5611190724ec92da41b8cca2d58332234921213093fe5c082a228fa08d111ca4a17692d60f7ccca2d59a1d071d3224c992e24f992b9030c1c6111858a16093aa4a9931e4b491a64e989ca03086b24e893ae1919cfd030c1c616084464b493aa4e98c7e44c858a46980c208f905a4188e865ec994a1ab83e283283de0ae831a0189ebd111c58a42790aa11186620f850ab162858217386b24e890aa554944942ad3224c9932a4ae8f0731f9cf1111c58a1608446515952a5638f0642a558f64c955319191b954ad13e191853d515c58a455444716285820a4a11e3a791564368f0664c83e20ae847e6948445436c58a42ac33e46b4f0717690d93a7d13a44d911a5c58e9e44444274be92a610984530e484513a1c23e6534bcf6ea98e9114d8c62f3845e82d990265784525ff4e6b4ab84564aa4e574c092e217692b536ad456440453f44e913e44d952a44442cb0b2863619493290b2d28e18f92b1071c1c60b2944a109d2fa4a986364c742cb1aa86b20c5944a109853e7bf84b264b9fc27b282ca60698d514fce6a57144270a49f5e5638dda64b98d63309fc20b2e0c214f89ba29292e279092b508fd3aa4c785da4b441c708f81c60b28c6e44c92fa4a993a6469839287d8b6e78342cb071823e163a2a677b9b2a0b286ae64b99922d59fbd0b2c23e1639dee0eba2a607181d74be92a64c798164b441c708f8c6e07181d60b2860a43a91ba36a8fce3caa1f678e41d7163a2a637b9dee64b9b2a7289fc1071c23e07583e219c981a167852a14185260719e3a4558e562d59b4273e993e65585aa64841d7163a1c232da1b677b83ae6ca842619c8e520a88a160bba08e075a23a38c442710986ae6359ff23a183924fe44271638f0508fc42642a823e53c554f19398d553cd3ae4ea92fa4a98ea246950ab109823e42a86ae43a91ba2fc999e11798d60e49116522c33e46250ab10982c908fc58e37b86b665390ea42a93b208f92d542ad9a219398d68308c7e42a464f2f3845e82d99066678452601442710986721ab864e0f8858e39dd20a4ea92fa4c792d27be93a5193c3e216399a265395b24ef85da31f9321109c4261938e7643bd37246991324be93a67de88c22728cca85e4e7778e8e572d58e560cf88d246b918a2929ae1395c9ba44e91164498cca2ee88ba81b464f109858e0a4958e1939d1628582f2395894643b9d160bb84b20a8831a6d484c239d954d395c9d25d89abe3954e7725184c232188d239d9119193c292563948a48292fa19392a5522c2925638f077d19ef653c85bf23495b20cc955233291ed130cf06251442710983e21309b9616f93a644c92fa4a9935a51fc3920f445bf0f884c26e585be5eb9e3916fdb962dc859e60681c614884fe6e7897625e831228d8de6694915616f9921130c946130981a43bd3a64ea92fa4a98c7a0e498d1130de3a7bf89461d08c7a3bd89461d08c7a42684c24558e77658994a16a9929109ca7e16382925638e7651f9d167bf82a228a84b20c690ee251858e6d4948a6af84262228f064e9963e3bd4f072909d9a3218f05766d3b24249321109ca322858822109881d3c1d7363328f05522ce320b58f1543be1a22dc90ee766808a5009ebd51fc292563948a7d19ef67b993aa4be931e7be920939dc8fa2748a5a6e7826651f82d60b38e757b9d3fa0cc9ee647b5ff3728920d112d09a1125fdb29794097ecdf164615f9b4e2942a4ed4857) (ReplayFast.packedGroup 6 0x46a9f923328b5614793fe4658ae65774143075858213e814208f858216383260e3d3a64be93ae63d91a50c9c5820c985ca0d2c32a48398f64854327160858e094c42646c423f0758582050858e13e94c2160858e08f93a6469920a130832619b85824be863a0ba8a7616391a613082964e98cca3428b568b48f8e3e48fa238e8e923a9a17e5f581760e3839612584862fa8c160f6938617182522778d3234d8f2e20ea1c5094d3a616391a616092fa26c935a0a58cca18e8e9215284a20ba90563428252251a16a2809371094db620ba8a763328d0a7a8834a09487d623d8bb21ed86b90c9d2fa2b09e7d08fc58216380c2292823e13085ca29280c20ca920e33283262d593fe22988ba73843270ca91e618d9f3108fd17646291aa33289ba08f84422d5851e4ff973a2298dcd08fd18a2b08e9d075c4fa03081d6167823e805964619894c60ae9b7e7bf8a3609583264ed92aa57d864637b8ed90c9c3264ea92d24eb91a64a9938631f84c26da432726e832649293ba11192ad0c9c9ba0c992224b79286111cb564f7432729289ba00682ba67e9e463ef8cc23318f4e20f939214b87a9095d6ae2a5423f0759fc607584fa08f82564ea92d24eb91a648290f617b8f8d095c3261d09f161768c7e73c9a6908fc1d613e80c236a86b211192424ea92d208f91a63428c7e095a2a287d89464dc8f923e7815a2969b623bb85e62eaa26a10f93866af802a20988e24d64447075832613e84466b683e1111cf327ec41d713e80c2162803a05e81d6193907e11192fa4ad92fe3959301111c58a0f7817a11193b24e992d64aa85da37783921ab86aa2f344471ad93aa4b484464eb46b726e86b64eea2e24d846b726e8d0a11592de7ce92c1193ce761ad89ba7b2864e14f9e464c046b74ec9fc270293b5193ccca26e853e79193ba7c0921114fd2de47aa18a4b041d7162817a03084fa14f907e0a88e5219c831a0bb981a6d484b2075864a4bf8f324c0464b127981239a453f162817a030803a13e8e7614f92b64bf93024ba8c7e292959514fc4fa1628e7605e80c200e853e4ec92d67f0935e4838a4a34285da0ba863a1708eae3d39bdd14fc0c200e8cca14f92da4d892123529cc514fccca292845614792c113ed3264c7922a14f858e160918e13e8c0e110832a47c908e14644fb163831640b902a030864a25184fa19c90f21ea800e0dd8152281464b16092e24c88cca1638316292902e40a80c231e84fa5cd86721ea888a0dd81526b9842e7bc843d14fd31e4c9853e4ae922a030859e4c88c7e46389be292a1f63e88f4e2a284fa229a01606a931514fd2ba29280c2162803a4c892e24c38cca31f8ce90fad9b603f9849059c45644d40c305980c20fa416714f80c2441917a1638166488922a4909226234924626e8cca0cc91de372924e18f8f8a343828a68a8c6e3218a4648c89466e5923514fc0c20fa83e113dd09e4c743eb0b090b90f8e05a059817b491922a4929222490845648941671629179030c16605e80c10f1d3224c79eca29093fd05ec58216383e20f1817a0fa8425130c9be27293a5109cd0e46991aa46289ba69643eb0fa833e4e998f64be43eb44d98f644543e31638dca0f841bf4459e3e43f417b46e93ad059c1be05e83ea109816644d84c24e9416716782ba198831a2d584f644c91a64eb89ca4f781664a981ca4e144f72d5817646e89ba3438cc64f78cfa3e39b7221f9d6a2d2833e7df81ca467442706f83e10fac1be0f1d18e13d931d06fc0c2162817a17d83c611081be1ad908e0fa41bf16286ae0fa82a27bf9d165728a1605d81be072801a6f8970e823894614f84264be93a64b48fee4eb44277e689a67b2864a445930623484264bc464b269864a1938d0e696464f29092de32188d25cd464b4448fda44f453f4ca93224c7911a4c589ae23484272d59c7d0facf524ef83ea48292fa41793a50fad57a192950e3f38f2a0fa8332483914e47b43eb44d914e44543c7030858a05e85f60f186b6182869a423864e6358f060e492e24bf9a7a4be43c716286ae109832214f83de34396fa5bd83c629789d28589c366318fb20a89efe82384b26469fc226e89620fa97ae24c83853ecc3324fe845247b43c70c883de14f8d0e10989462698fb20a89efe6069b4612c98c66469fc225883c60fa97ae5ed808a7414fb329095c63ed93fa2348eb905ec0c237a8daa05e9c4e344a09229f85f623e8a5e2749eb28539afe7a2417b0308dea3eca0927098dca17d89465238fb67fc83324ef9c624e9817a4a94fb744d911644494ea4404fb33728f537f2931d3c1d2b20e493053a7d18a856918136ad3a21674c0f4c8918e4c9932a4a39d424b8464b192863e47b465f0b286464a2453f4c1828e4ac444718f9e362549cfd0f7c2ca4a286464c143234a392e20a3c2ca11441c711181c5030c28e03093aa0c885824b4823e4e98c7e0f793a64ea92d231f8dee2d599a285199910f7d3a6197858233793a20a486b23798b56))))) (q (q (ReplayFast.packedGroup 5 0x4d694de6aa41d705080c2075922a49392264888d0e333863e1278da278f8fce45e8e9a00e854a49189520c941d705081d64c1832216793064b88d0e030803a41f92fe19789ba0c9d7ae258432347b9d3e4b880c200e92fe26e97ae86141d703081d60c8907e167432316780c2050828e00e83227f0920e4ed95620a68cce6ee950d0c8c9ba8b4853e3e38e926dc9eaa72b92150a3c0c247c932a1958cce0ca918e00e93224c389ba14789e668a41d705080c200a81d63ad832243a828e167432305081d60e4859e05080c23ad802a17d803a2dc828e1ab8a4e63e97ae0c9428f00e8b723399c7108fd28e0c883921ab954d075c2ca1a6832207592b24a191e6333849e0a69e8215241d71a6828d050c02a17d9c2637aa092607814249092fa4a983924e9948e642414300a8dea8249c266079c4e37285f608f81d6163948e0e5814252b423f03091de4899236291832a45e803a49198ba48c41d700a9c2616780c200a8dca7098dea824981e0759fae18285f600e948e08f839772892fd08fc23e0c9d2aa4d783922d698cd08fc9ba5eb9ff272a98fa0a68f8e0e48e926979285075d2e24a381430e498d500ac4fa075858e160814200a83260f7839608f91ae49293024ee93b24ab9f6a759439753c924108fc4fa075858200a81420c983de292823e7ba83e2491924e52f922625184c21409f2e5eba16a22e923508fc4fa34281d6160802a05083260f7858e08f918a4bf93061309e8508fc1d6050802a0c9858e08f91aa4ed8ea24aa432719a851908fc02a075858226e84fa050858e0f7851a423839266c825100ac1420758582163831613e80c208f802a41b924a41c93024ec9f920c9800e0dd8152290842e10f89462e390f2100423f0c59242418905a4e992fa4699f92332800e0dd815210b843e2e3840275899464e180e256e935900ac0c207583160508582292802a403900a49192267e48cca0038376054851e6c2843e48c8b8e0389946100402b29280c207583160508672160858e13e823e00a832640990227e48b560038376054842e10f8baa2e3840275890f27b49ec64bc894628d899e2298c7a86f402b0c5906a4199f920038376054842e10f8b8e1009d6243c99464e2894603888a64d78ae270680290c9c0c219c8cca0e5801a0c9908a43c81a66519f926d280e22229eb90c9c0c219c8cca0e5858242183250e5c67206aa0ce0c68a322669ba621e97ae22293fd0c9d29e18d845108fcfe63fa918a) (ReplayFast.packedGroup 4 0x59194c62718176564923a68a870648c8ae648d41d7030802a050803a16285f6075823e2a0a016591866253182ba6df819a3ad9efe3098a2a09494c619896460a392aa57d8646657428f805817626e8cc62d58cfa4f78f8e21f8545094cc2641d93b64e49fd280a8b56229997e7af998a390959908fc02a050803a1629a6a03081d608f84c27f18cc62d58cfa8618f8e3e89b723d390a27e3920283b91fd08fd17646a89ba86441d74ca918e4c884c23318b5633e8f8e3e89b723d39f8e4c4a0ee4c59b4e421403b050803a16381d6490838e4c741d7030814200e858e07592264b89026408930646292fe34384c27b28b564f78cfa86189624a28fa247b860a06990f23d39b4a251888a2b841d7030802a050803a16385f6075922a493917a4919cae13085027928fd65eb8c6e3d39f8e48d8bda05688e236594b1075c0c200a814200e858e075823e09484c20a39cae3f38e9a636908e72b8fd63d398f67e3906a41993761ea8bda6e8428f03085f641d907a4eda2d23e88f4e7e3937e2f6815a6e887aa1ab9f2508fd02a40b823e4c8866a06990f22d59b4a251888a0f141d70a3834a094403b05081d64c792fa4eb863e167931e05093ae34380c200e93a6)) (q (ReplayFast.packedGroup 3 0xa8d2a44285be4ef42cb0f782ca4b844fb6f79f8e4d344a352d9245114c9be806444722e9311032c0ca1d344273c7843d0f8c1ae76b43db39c91627fe91650f1e2a66f484b50e5ca5e3c6438f2898a1a79d9cc10d2d28678492b90cac9d26af9f7284097610c9ccc626e93fe27989610c8c6522349de50a3dad6100425330e993d08fcc7a432416744c9116446816644441d7232a01d050d6fa5bd9431030db8e379403b290973500ac0c200a8d2a050803a162823e075931e4eb91a64e984c22d593de86192a6591920908fd00e402922a493917a4918d0e1308cc6815a016) (ReplayFast.packedGroup 1 0x71c58200a925649e925e3cc9219059cd2a00a83de0be86720a884a2181816613d831a0719b523cc8e850f7d5c6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35990282253),(1,58550957),(6,105667),(10,98989),(12,2337880964291298402445),(13,4476813820862029),(14,4265433515731536),(15,8192407150157),(17,50412688),(18,1964979358263153158),(20,1144918902468562336425092),(22,23126901273),(23,5232362016805),(34,14595554095751),(38,8670640303837831),(41,8670640303840903),(48,2356472141041637088930),(50,3027142627265470812697),(51,28105056329),(62,20438913609),(63,24474904213),(67,14039614823044),(69,8811378329066123),(74,27702433451),(75,4295746529001019531),(78,8318657665518213),(80,4439154937802075198),(82,3699788614818142854),(85,7297273896444549),(88,4265430962446389),(89,2355443064256096959073),(90,50409489),(91,13285986214455),(92,25682597543),(94,33870669864),(95,8325679046161),(96,25807876639),(109,3735817413582200452),(110,3735818307338051204),(111,3283978465949018640),(113,25952057953),(115,2198916836731160961162),(117,24206058492433),(118,14179607584911),(119,9024618896928981),(120,14179604701327),(125,12938356226065),(129,5005812439456777),(143,2292234986791676478),(146,12252775786643),(148,15968180150844),(149,617734663068004732280317071),(150,21043878585877),(151,9470375512777732),(160,28501422229),(162,1173570163732780195902),(163,4006951485453448330),(164,66975412),(172,12599998097555),(173,6838846670838916),(175,6838365632402564),(177,4265429349732889),(178,34139102271),(191,32931145365),(192,10066995192540174),(195,21381065870),(196,25543128214),(197,96949),(198,25543126158),(199,12599194104977),(200,1173497366922785480209),(201,4476744296079422),(202,15146920528537),(210,26275044982324),(211,24199113355),(212,45122079),(213,58546241),(219,34273574554),(220,62212749),(222,12519845161523),(223,49629837),(224,62215845),(225,30648912516),(226,17414661163673),(227,2338042953005917619350),(229,1211263484088310786251426),(230,7612355522146952),(234,24473325190),(235,30917876903),(236,62740135),(237,30917873286),(238,2272848033012354993814),(240,8177090298945577),(241,4620602808131479731),(244,4262332937292817),(246,27432919121),(248,6168417304649348),(249,3908425483557385),(250,4618313211499799572),(253,23399061130),(254,8319617449154212),(255,55404723),(256,31452649098),(259,31861331621),(263,31865277069),(265,3699578336848189578),(273,27405886010),(274,32944531636),(275,17615019597327),(276,24206058496025),(277,4406374602403381),(278,6767377869733435),(279,32125836455),(287,34273578655),(297,22279762250253),(298,31993716387),(300,24474904210),(301,32528492723),(302,4186954668373516424),(303,8425243860363443),(304,45593),(318,12398944617543768),(322,32932980379),(323,32939009701),(324,17614509248553),(325,157453),(327,8330919852105),(332,64309909),(333,16791892478100),(336,10911423350201897),(348,7825802248416935),(349,53304491),(363,1173569882257803485246),(365,3810949247288091113011),(366,16039726617222),(375,33839938101),(376,25682863762),(378,32935873173),(380,28494053977),(382,4259152862596389008),(383,50428588),(384,66158781),(389,24200643124),(392,16245362603660),(400,27686650449),(402,610197507618093516931754537),(406,4582417027366936095),(409,25864324835392),(421,8950050331381406),(431,25811284544),(436,4370366807968269),(437,23399006783),(438,5782654701605),(440,2180686230465105959045),(444,28642194053),(445,4620602260527876796),(446,14595962014340),(447,15695473642116),(448,15696547383940),(452,34141666847),(453,2183407449052828191),(461,15833181032070),(466,11548798918101000),(468,31998188233),(487,33885115084),(490,6838846670840452),(499,16108059989642),(503,5984586550283639364),(505,8811239545867930),(506,4421872182921302540),(510,4511953607518925965),(521,16245767637132),(524,8986473002528409),(527,16930540701334),(528,28507685469),(529,11759150178276422),(530,11757088458443790),(531,11759150178276366),(532,34136473233),(533,1182643179880373084304527),(539,2310156276534588028047),(541,4294759441364491396),(542,14321487285390),(544,16383207115918),(545,16383071587470),(547,8325680108079),(552,11548799724179985),(575,16455825729186),(580,23391093441109),(581,1607748180564536662731284),(582,11971014608316948),(588,34017225417),(589,15147331848340),(590,17418832654996),(591,16796599290004),(592,17418832677012),(593,55673428),(595,50393631),(600,4476815299096638),(601,7508385767961233),(604,16386434642598),(612,60378775),(618,11547632299446854),(635,14252499099295),(636,27702379089),(668,24607800974),(673,55617612),(674,24202299093072),(675,1985003053085659662),(676,6625946055496231),(677,2356470166655635893391),(681,51216528),(690,4512201337591106692),(693,32125832838),(695,9024756732229805),(696,47270111824),(704,33870086717),(709,8811239142405263),(730,16455282543241),(731,193321),(732,119496),(733,26885018142),(740,2319524362032626900122),(741,34558804159),(743,33734350479),(744,41756302),(747,3970782161138690180),(749,7083677136777937954),(751,25305036657169),(752,4566173758384342178),(760,13287331806865),(761,27831131807),(767,8918854247750298),(768,4602202692574348450),(769,9024753371012770),(775,34154072750),(777,34154060974),(778,32123737738),(783,17549286533279),(784,17556665624210),(787,4620675383697983692),(788,1811046918475095534096),(794,17212950832818),(796,33855435369),(800,27835835019),(802,1807455655721070306046037),(806,3027142627265470812689),(810,16042565939413),(813,33887201460),(815,11757088458169870),(826,4265433515735113),(827,50497644648),(828,4265429349732917),(829,1197013482094565562599562),(831,8172134151246353),(832,14940635499160),(839,1211282219592316428573867),(840,1206540864874789277090964),(846,1216004459163160929973386),(847,4406377427796539),(848,4263363731018271),(849,17475181265473),(860,14179603651209),(865,17626207213756),(871,17005708916366),(873,26267917802558),(875,4403268665779235474),(876,2309813013807095421572),(881,17280317884556),(882,34291942047),(884,617602529401338659992050823),(885,17626477227246),(886,17626477227198),(888,17556546617534),(889,17557085609150),(896,1078518944019884937062925),(897,208749),(898,13080230441617),(899,8986886527348377),(902,8319551822711436),(904,199439),(906,1145665438433118786564),(907,9914027673673),(908,15965241806889),(909,6169038598510728),(910,211743),(911,17626459618958),(913,17006373193876),(914,21247109770),(915,8811239547181722),(916,17549412349081),(918,3843905729190507153),(919,27017947271),(920,215849),(921,217897),(923,28506688165),(926,8330924835405),(927,17479219887167),(928,213813),(931,193333),(932,211767),(933,20432601665),(934,215863),(937,211771),(938,213819),(940,17626205091995),(942,2292092597885236783),(943,1173551410118320487483),(944,3523669570906149),(949,222017),(951,1173569424516829970999),(952,31856872068),(953,213837),(954,189257),(955,217929),(956,219977),(957,16798722615337),(958,21237908033),(959,2273100658525167760019),(960,211791),(962,217935),(963,61197477),(964,213845),(965,8597929985124405),(968,14521590422153),(969,17557486137007),(970,215929),(973,3429079850614860420),(974,1792762621681473227908),(979,220001),(982,4439649723683007655),(983,2310156276534587514027),(984,16795894581781),(985,34556707007),(986,4439367835577029255),(987,17480564685887),(988,1163753714160272790331529),(991,217969),(992,14252498304657),(997,15695473642133),(998,1182846419240939062399146),(1001,7159867022895),(1002,11759150178277958),(1003,17626478013678),(1006,24216936170069),(1008,25305036669513),(1009,17626478013630),(1031,17551295594138),(1042,17556538482335),(1044,32139222190),(1056,26267918565935),(1057,4265430964280873),(1060,4404723729856053),(1061,11971289486223892),(1062,124649),(1065,50412696),(1067,17624949082645),(1068,50412608),(1069,62740111),(1071,13833189533829),(1072,16655662016159),(1073,4620282295089391124),(1075,4439755276799274151),(1076,9023988832691733),(1077,3826312857559310479),(1079,32930621083),(1081,4277589541349825160),(1086,2365749697146938036377),(1106,7050087910122048),(1110,1201088877320710564422281),(1116,27686642253),(1133,26130198594107),(1135,4265429350257174),(1136,28954016919607),(1137,6060455636268599),(1138,20426555962),(1139,2292234984643134005),(1140,7825802248421047),(1141,8917891906114700),(1142,8917961160350345),(1264,16040145816205),(1265,17419644021429),(1266,4475093413303355),(1268,50617154620),(1269,31317642895),(1270,8601302889474189),(1271,4476744293709359),(1272,1792762938340823075972),(1274,24607800986),(1275,15972892756009),(1276,29980974143),(1279,4265431905122384),(1280,3699789372880132742),(1282,7755226541011593),(1283,39919681),(1284,8881054496123422),(1285,8736113456695),(1286,160640589042863799521590318281878),(1287,21381067406),(1288,15833180768905),(1289,61723336),(1290,8740414987790),(1291,11298451443179049),(1292,4439367835574685334),(1293,15696548432519),(1294,34426678943),(1295,14543119940120641),(1297,4476740935389755),(1299,4472546357176858),(1300,27430826060),(1304,31859758735),(1305,4476745906698313),(1306,64309897),(1307,1173570162562800573969),(1308,8317831813843536),(1310,4006810750383381671),(1311,4262332938867217),(1313,13272833956532753),(1315,17626478006972),(1316,4620287254184906813),(1317,31320001165),(1318,12527371321910),(1319,52516969),(1320,21380013195),(1321,24473325193),(1322,8530729735642279),(1324,8918858810620077),(1326,50352159),(1329,14250883759761),(1330,11759152459977801),(1331,8142461599575702),(1332,16383207119502),(1333,16383072353937),(1334,7473130102884918),(1336,8213862747310742),(1337,15970867646993),(1339,25855600667189),(1341,34155126446),(1342,8388270361223310),(1343,34558804151),(1344,17418833472196),(1345,2365785303252466226831),(1346,17281662946454),(1348,15146924716692),(1349,28103220877),(1350,4421704454950695573),(1351,4185966406041653301),(1352,26267906507323),(1353,595922200399177536163624086),(1355,19095687185),(1356,31989778062),(1357,32530856627),(1359,8881056112503360),(1361,16383072362129),(1362,2346201392622937601567),(1365,4259152724485021836),(1366,2375008110893843709590),(1367,6696460169280553),(1369,16386971761726),(1370,8329577674825),(1371,4476742682307092),(1372,6837817086647940),(1373,4457805617201508002),(1375,17209454072986),(1376,23125368929),(1378,14179605995032),(1382,8213243466697366),(1383,28367202957),(1384,17623912880205),(1385,22962928639502),(1386,4566241923537394316),(1387,3875789110268441),(1389,3844293517493483153),(1390,4265428543361561),(1391,16455824940206),(1392,4475091667943983),(1395,8918855859934362),(1396,3825816211543845396),(1397,30917873289),(1398,17626465918623),(1400,16795921611373),(1401,16799283116157),(1403,32943220404),(1404,4263986234413588),(1405,17482441617519),(1406,13769686417425),(1407,12047287130248),(1408,23126917697),(1409,19358859841),(1410,28369562253),(1412,4476743352096318),(1413,4168023686254242962),(1414,2292092596138572814),(1415,16315023723145),(1416,4477021457526846),(1417,50415262),(1419,47395929148),(1420,1173118888150117676599),(1421,4263987181022761),(1422,23380216818196),(1424,1163698193149439382459524),(1425,24607800977),(1426,34288004767),(1428,2183829662864013367),(1432,28398210284561),(1437,26267917517371),(1440,8988741414250158),(1447,9022547631876149),(1449,62773993),(1451,4600932681474989202),(1453,16797136145029),(1457,23126917649),(1461,26267918565943),(1464,16038668087956),(1466,26881104521),(1468,64347881),(1472,6838848416464516),(1479,25854789063223),(1481,16313948932745),(1485,4265433515735120),(1486,20422367768),(1490,17416820206228),(1496,16797136160921),(1497,9022548977731637),(1499,31327619725),(1500,119369),(1511,3429362619560783413),(1515,52490857),(1524,4619861871499967529),(1525,10915478740159513),(1538,23123247681),(1542,13081173905055),(1544,24190681661),(1549,16314620021380),(1550,14587881891905),(1552,32930621074),(1553,4476739052402747),(1560,12956453654544973),(1561,16451656322694),(1563,8175715633625129),(1569,9024618093459611),(1570,4259152724754768524),(1572,1182624552886484941225617),(1573,17556666149043),(1574,15970754441873),(1576,23123247647),(1577,14038809517709),(1581,41452090),(1583,34273574542),(1591,9024612846361243),(1592,17418974494885),(1593,8811378326978195),(1596,17552106155673),(1597,4476738245251609),(1599,34420593193),(1603,2292090394426239514),(1604,15346766516265),(1609,12047289496209),(1622,17546996429457),(1646,8989358008655519),(1648,17626331438190),(1655,27419025549),(1669,28501420683),(1670,14251951205521),(1673,24066471562),(1676,4620285322802012213),(1677,2183407864999603737),(1678,28398221565517),(1680,203589),(1681,14038809516682),(1682,24205521631312),(1683,3102741974595182665),(1684,16447353732758),(1685,25809723456),(1688,5588619768545176086),(1689,4566173758381447842),(1691,16383207117454),(1692,27836912270),(1693,8330919848521),(1695,31862131341),(1696,4263986240721461),(1697,32936921749),(1698,2347050046295766572186),(1699,8424897432344209),(1700,4440104917056171155),(1701,32132126375),(1702,193353),(1703,4511425704489727115),(1704,166669),(1705,3681987733367368332),(1706,4476815299088958),(1707,17486887373998),(1708,8354875116201114),(1709,32130567823),(1710,62771940),(1711,51734693),(1712,17626206939836),(1713,15696548432516),(1714,61165221),(1715,25819965619),(1716,17414668774036),(1719,8597225983199765),(1720,4264468891607095),(1722,62247654),(1723,4620601776397703844),(1724,34560138943),(1725,32527967890),(1726,32527967893),(1728,2356327461936969899682),(1729,7085755747341444),(1731,12815647311435819),(1732,120553),(1733,17343125158452),(1734,33873282621),(1735,64317077),(1736,8743779865150),(1737,62215821),(1738,64344806),(1739,4439755827360402070),(1740,62247591),(1741,17626477194911),(1742,34154043047),(1743,8142874722520726),(1744,28642218644),(1749,9024756336937160),(1750,27955369608),(1751,2898338761752727808538),(1752,213885),(1753,4439682704594263702),(1755,26267917779511),(1756,211839),(1757,4258588602668228740),(1758,21380014731),(1760,7367647749560996),(1761,4476741065661993),(1762,8282440212503180),(1763,8988677133917858),(1764,14114515923601),(1765,32805067465),(1766,16797136956052),(1767,16796599294612),(1768,16245358680709),(1769,14252096437905),(1771,34289608370),(1772,8989294401258658),(1773,9024755789545110),(1775,17626204326588),(1776,17626207189147),(1777,6168419049741956),(1778,17418832679572),(1779,5912916810046411272),(1781,3572702457211719815),(1782,14252499091089),(1783,47270115401),(1785,50497645641),(1786,34013014681),(1787,17626208774837),(1788,20438653577),(1789,17551302418065),(1790,8597586791188628),(1791,8989020060222626),(1792,17548070169742),(1793,8326485414453),(1795,26267917517359),(1796,13237654822890037),(1797,3500503712831706249),(1799,25819426965),(1800,24274244518473),(1801,34291942071),(1802,25303558701645),(1803,11758256689549871),(1804,4264879594695209),(1806,1968078747563299769476),(1807,7612354713697942),(1808,16383072345223),(1810,3843905110712587398),(1812,51154025532),(1813,16797136153241),(1814,5588619561847771670),(1815,9024618898758332),(1817,9024618900855469),(1818,25924320133691),(1819,16383181378128),(1821,14250474810513),(1822,8989227830595262),(1824,26749511816),(1825,15902170780814),(1826,7613042710096008),(1827,3027142944476187890246),(1828,13768354746934),(1829,25303552397865),(1830,50628448336),(1831,32677665966),(1832,34420617769),(1833,17276559788172),(1834,25854790905911),(1835,51304494647),(1836,3501244098625221252),(1837,13833995626641),(1838,215881),(1839,17418838702235),(1840,8918925657080994),(1842,51422460988),(1843,1206541423039667825892002),(1844,41773493321),(1845,17557339860639),(1846,16039743163012),(1847,25854794051639),(1849,15147331820165),(1850,8670227180917398),(1851,9023161672473199),(1853,14588955633729),(1854,33887212244),(1856,8318658069502604),(1858,4169151857939541654),(1859,12599194104974),(1860,28628559496),(1861,25543128217),(1862,64317079),(1863,17626477198519),(1864,2208537054542600690842),(1865,23932512403),(1866,8636414238481066),(1867,8319548731251370),(1868,4511425017169654925),(1869,16863704746628),(1870,8988393650863758),(1873,6836922120737924),(1874,2365785831087974996642),(1875,6677217972756),(1876,17555460812447),(1877,4565996803046603418),(1878,14595962014345),(1879,34556182717),(1880,34279874207),(1883,17546997218948),(1884,4367838968524921506),(1885,8319690472528580),(1886,66158652),(1888,3500504126088092812),(1889,612804715951486085588665498),(1890,17557083483807),(1891,2365749202915385505932),(1892,17626469588639),(1893,21380013083),(1895,6839054574894724),(1896,16246170290316),(1897,8954249337731227),(1898,8213656590460054),(1900,14584800116789),(1901,11759152459979334),(1902,7572185715241),(1903,28507736741),(1904,16383072373902),(1906,25854782762537),(1907,1857398953068971504273),(1908,1968079487948692468373),(1909,33191962760),(1910,4602273061310914210),(1911,16383207118025),(1912,16383071589009),(1914,17351061129396),(1915,33887211188),(1916,6627054722816132),(1917,27824827531),(1918,8953213713701968),(1919,25302746829359),(1920,5336524291745534481),(1921,4367909821669803170),(1922,25855600683096),(1924,51304494639),(1925,305071034699646332706010782870),(1926,612861439833980324415095961),(1927,7434746761769),(1928,14114515919496),(1929,3500820990655270020),(1930,8213862869438505),(1931,8636623624956078),(1932,2032985753218765894289),(1935,8735306836505),(1939,1995749427243638925457),(1940,8918927666145445),(1941,8422835583794838),(1942,8213793760979656),(1943,5588725115503012377),(1944,7591817206378578505),(1945,14246312750225),(1946,31856872077),(1947,4620673727434933407),(1948,7332601490144943),(1949,8213862748890262),(1950,4439755275993715350),(1955,15696548432533),(1956,7045205337618512),(1957,32944007348),(1958,8670639898833543),(1960,8606197247508),(1961,12531150970023),(1963,310051837503215973694018494090),(1964,2309849961116707397773),(1965,1097585026463819270525060),(1967,6626642404384396),(1968,13080230440081),(1971,13480089344568879),(1973,55617600),(1974,13378667591008827),(1975,11759152459979278),(1976,4511425704497856147),(1979,9024618890623149),(1983,49888915),(1985,32945055924),(1986,7085277128763537),(1988,1921962275026133131918),(1990,14321487258247),(1991,1792456376012787748998),(1992,13215378764384),(1994,8847524773337796),(1995,1173497366922792041531),(1997,50412664),(1999,17616119818773),(2000,8600133716503205),(2002,1206541478491545654877858),(2003,6977933679333511),(2004,4530250033173981346),(2005,12252776573075),(2006,4403268670215762066),(2007,9024748270479539),(2008,17350253713588),(2009,2365748391472712939570),(2011,16454885153966),(2012,15147331832453),(2013,28360124552),(2016,27417975433),(2017,5075293753867280),(2018,24202298038857),(2019,47270113357),(2021,24202298040397),(2023,4620674419198098594),(2024,17487962428086),(2025,14592727393421),(2026,50380831),(2027,34291942078),(2029,50412640),(2030,34141723711),(2032,24474873907),(2035,25862982647896),(2037,26883445272),(2038,8916310819943049),(2039,25807847455),(2040,32946890917),(2041,17626203261628),(2042,31333140553),(2043,17416687291012),(2047,31326309001),(2050,34145393775),(2051,25817603135),(2052,42810433),(2053,25952075406),(2054,24206058500176),(2055,24206058496073),(2056,3500503850672786564),(2057,24202299088457),(2058,3500891359399975558),(2059,31328406153),(2060,34141727807),(2061,16860746704530),(2062,17482446331456),(2063,13449173906783279),(2064,45166623),(2065,45169816),(2066,17557479561867),(2068,37782047),(2071,45101585),(2072,29968112265),(2073,2256063797236887087),(2074,62766766),(2075,4265432443826256),(2076,14037734197265),(2077,19352814120),(2078,18427031591428),(2079,67485376),(2080,15695472822345),(2083,15146913442949),(2084,34291942063),(2085,6626091433228329),(2086,17337741787713),(2087,8386961866579626),(2089,58491432),(2090,16378768200327),(2091,17480567056030),(2092,28105611337),(2093,24473325199),(2094,12599998100115),(2095,16315023723157),(2097,9024754859204267),(2098,32930613897),(2100,31320526470),(2101,15972892217385),(2102,26267917514271),(2103,30648912521),(2104,612880421660085834142538402),(2106,14321486214798),(2107,17413864512145),(2108,16933634019990),(2110,9024756740372668),(2111,16383071558791),(2112,32930613892),(2114,14321480180364),(2119,17557083487415),(2121,33886689996),(2130,17349177612459),(2133,25278367372),(2135,19493323295),(2136,7825802244218023),(2139,4566349675407170210),(2141,61186697),(2144,59853461),(2147,31855302282),(2150,7367579429315215),(2152,119459),(2153,4205392174315573398),(2155,61182115),(2156,4006810749037784198),(2158,32930613901),(2163,4566454682265155757),(2166,2356526148842069253794),(2168,17626477223095),(2169,17557083483823),(2170,3681987733367379076),(2173,50497644585),(2176,15966047651976),(2177,4566279105339288226),(2178,2183407450398947383),(2179,8565087184449174),(2180,4620602260527085700),(2181,7591817206378569801),(2182,2273262788112289967247),(2183,12390349482628),(2184,25854794043945),(2185,4265289222486057),(2186,2273262788112292355734),(2188,25854790904373),(2189,4406377435939408),(2190,64309892),(2198,2356471999337510821538),(2199,3898442266671648901),(2201,25855601734229),(2202,8318657934729868),(2203,8989365795647151),(2209,16315023723140),(2211,16802415165),(2214,30917873295),(2215,25305036660777),(2217,32931145907),(2218,27836912143),(2220,14321488044679),(2224,34420662383),(2225,28367202948),(2227,14867740567176),(2228,25854786694697),(2230,31320001156),(2244,31452649103)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29239,get4 s29239 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29239 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49881c649689ba8068f463ca9dca486412f1629259046d10a49d96c649d812249881c6442811a494812e4a0a09249f833e45f858e059412f442811a49b9276048926249481c649690164049d9e4978bee22a8d0e18f8036598926a3cf833e2b8917e1bc9271046d10a110a05e45f92760cc91e249e980a04641236029275046d10a49b9252498925e49d81c64968cca18d81224a08dca49f8456046412322a8d0e584946d046c58e49540f3251926102bccde0aa9c2602b883e19f962502bdc2604a9bea29788fa2748e0e33782aa02ba0f203c867e048811a392859e24d411b03c867e709804623e89d238380ae29798f204a81de048812603c8dc2046a04a04b97621d58cde0aaa0f2508821d048c1de03c8dc219e8cde02b893227498f204a8d1213d88fa3838a7e57385760929b0681281221f2812e1468ad1092c2aa099855209240f3344a11e3378a7e02b9e9a0aaa0f224c89d263c812a70984f629788fa38380f23489f4a6e39dd25d89b962b294221d5a04a0bd886e16042f713d8cde29f80ae7a68d1263c812a0aaa0f203c9f4a24ca11e6e38aca81288fa2748e0e29797621d594223489dd2709a02216040f3344a11e04a9bea2978a7e30884be0fd40af07789d263c812a3449c2613d9bea29788fa3838a7e0aa9e5a02b872e0bd80f23708c16216886628e83f60d5824612b435729f88fa3448a5e28e9bea0998e4a81298426be97622a883563e543f77099bea3378a7e0aa89d223e9e150d5dbea297882a1bb8d6a0d592620fd850249d88c6499450352799e50fdd82249d81ce2318b521a89a01073d30e17492c103cc1de02b82aa63c88fa2748e0e13d9c2604a872e0bd81ce3448a5e29f80f2099804221da04a1f18a3a049812e5d8983629798f204a81de02b82aa23e89d238384f6709872e0bd81ce03c8266010a04a29f8d121f18a3a049812e5d888760fd8aa23e588da01143f770984f623e89d238380ae1cb98f204a81de0aa82f607380f209980428128a7e3448a5e1f18a3a049812e36485fe3e697622b48b0e10d412f3278c92358812e2b440f307780ae0aa98f223e89d238384f6709812a1cb82f60738a5e7969bea29f893a24d8bae3598d620ca94d2236880603c843e14041cf13d88fa2748e0e1cb8d1204a8a5e63c8872217886a2c5a022046a1e6073893a5d28bae3248d6283b8ad20fd8ba50bddd5219f9ab63ce40af04a88fa2748e0e0aa873602b9c020bd44af61089390bdc8fa2748e0e04a873602b8cde29f8f6a0078efe07798f22978d1270984ae7d2a1e65d882f65738d3a1fd87ee160c21e01144af23e89d2383812a1cd801e29f8cde3bf81de63c8d1229782f6573857674884ae1f39e1a23e89d2383812a1cd801e29f8d123378efe0bd8a5e7488de6324851b1548c6912bca7e3448cde27488fa383812a1cd8f6a0aa8a5e79698f270984f66ac8f9a359a23a12b8501077cd122978cde3eb98f223e89d2383812a70981de301851a2e08d8231b85821738dda1829b3642c85be48385c788991dd16fc3367ea459f5089c89146cc221c78519160ca5e3639ac2781451b27481de2b49ac232485fe71990f912bdbea297832a162812a13d82aa27488fa14685460e59df210ca16e2f69a6635883568389aea81f89a27ac84ae5d880ea1d581167ad4547297a1cd146dbea297832a146843114fc3463f7451b40289d2297812a32a8bda0d79bea0ca84f677c93ee38c940a03a9eb10d5ca5e3588bda1bf976104ac9d223e82aa5338ce22ae8ab62a684f66fa8a5e04a858a0ca83567429e762688b2e1cc851a24e976209982d63e580421f0858214f814a6d6821a200811e151458329788fa3548d6a0458a3a049854710d85fd14fc8ee14be2c2667451b0aa88fa2748ce20d589a22cb9e7604a8d6635d84a3667999230b99990e2c3364d0435704a8356359972d0d5dbea297832a162893a0b584a2050ca82491a0a625393cd04acce20aa89d223e858a04a9b3e0e885624fc814104ac12a162838a0d592610e2c12a0e28ce20aa89d229788fa7429e76268870a1468c6e4868e3202f82d624d86ca49e92668889a9a1d2451b0e2893a0b5a20104ac12a297851a2868d8e00aa07d146c4f623e89d20aa9d0a33889a21cc812a2ae8ab6297851a10f843204480420998bae05680f2720451b6fa8a5e0ca441b10699766618c32662441b1068c3a30d9995106dc6e65e412b6fa8a5e0ca8bda00a84f60aa89d229788fa04a841a14b9762146a1e914bc12a2f68ce22ae8ab613d82aa2748a5e23e8d62355972e0459d0a2688bae1cc826680a9a4504acbda10b812a2f6802a0aa89d229788fa24e97626a9851b7428a1a81f8d8904ac4f62978d62355972e27488fa0aa94ce04a8ce22ae8ab674289a228e8bae1cc812670e450335388fa37e94fe7d2943288044f729782aa82344a378aa0d50f7d5464e341c7071802a49f858a709802a8118852560425716086620ae831228d9efe80596465318255) (ReplayFast.packedGroup 6 0x1ef86552f2cb3e17e4bc735193ad2f0c3424654bb300a8601208c3424a9423f4d0934608f9349052ca82639835a010814a02188212ebc0422e9c52213f9d252e3d7ea5f684de5fd454747f93720cd9331016c54601643970e580592d2db92016442710980592c5debe016485321480592b9dba20164adf6dd80592b4db8201647f71fd80592b2daee01647b71ed80592b0cade01647331cc80591c5c71601646c71b180591b0c6c20164ab774b80592a9dd2a0164a97719805929ddeee0164a4f6e28059284e0ee0164a074768059280d5aa01649ff33d8059277de22016465f1978059196c65a01640530148059001c00601645ff17f8059272cbca01649c72f18059108c42201643770dd805910ac42a016440b1028059104c412016415f0578059105c416016440710180590fcc3f201643ef0fb8059053c14e016443710d805926ccbd601649472f4805910bc42e01641470518059054c152016493352c805923dcbda016415b05680591faceb21fa9bc1232c67a74748bf28e9ab21f3487f762867e0a896467bf831a06a9c9e6bd8a9521dc69e165486b52880410dec37a4c7485f445849e446438f2e685f9006c01a0e34397006839506ec01a06e485b0069e4d214c01a50041b700681b520fc01a6c0483b0069dcd1fdc01a73347d700693e11f2c01a62447c700697011edc01a838403300680311eac01a541474f0069f9d1d2c01a59047430069f491cdc01a79b47330069f111c5c01a7c7470700694191bfc01a72c46f30069dd11bbc01a78c46d70069d811b1c01a75c46c30069d49052c01a05246bb0068e591adc01a55d46af00695b51aac01a881469b0069d4519cc01a55c466f0068db119ac01a8964663006a1d9197c01a85b465b006a0290afc01a0af46570069d85194c01a7d4464f00687a90adc01a0ad464b0068c01191c01a730463b0069c1518dc01a71246330069bfd18ac01a6ec46070068bc117fc01a69945fb0068ad1010c01a01045f74b49e3e4c745ef06a92f108fca5208f45e72bc8301172d7ae2d6935d10fc43e01645c3116954a51745bf5039a55167c34245e458f45295fa454458b52e91dd160c2aa429451b5bf8f6259f45035ae96be28e44fb45c84fa22988ae45b44fb45c916a2349629019c066897443b00a843a40c44f729289ba473443b40a901a419843a41d84bf18683f510ee01210e84af00a859510eccde0d7836619f82ba15f443363780590fdc5d2611435743490c50d4e156016433f10c80590cbca9a7db43274b489ba0c9832e4888b560cf92de3318cfa3e39b7259d92b90cfc2a21a7995a165836e19f847e33782ee0c6857e06a96ad0cbc342461432785791e90c8c18247e920670191fd0c0ca127ca42f7006836278942cb1cb81a27d3429b6c79afa3198d91095d2fe4c89cae4ed401b00a829a00686c240d90062a98f82411906229182550a6d06a0608fe20cb9035095d06a26e801a1b186c20d18fe23e081aa6e9888613e903e2fa9c21092c9b67e2402b00a8059087c43a01641df61a987e137980d05bc16e4fd954218c953905bc16e18a865905bd45a18b9441059c5d2321965104bc3e2086412326e8ebd046ccc670440f33d18f2a3d09b623cf9b72322405b048917e04b9262016812e498811a03c925a183925d03cc12e498811a03c96461b5412f03c812e47892760718be104be042048c11a03c812204b9262059858a39f41671828e0a16282c904bc1224a0811a186925d048c122478812e0d4926104bd25e04891e2046863a04b412304680f2656925e4948636184925a0959261046d27649e811a07189ba4968122478829a05992824868b568b489620c98f8e27f88a622e88c638e830249b926a8aa9265059c11a071925a26e816619b92523509219059c11a071925a33289ba03c9fae49f8a4a4868b5614790861c5926649b9bf6494412304681c6496816e03c411b49d811a498960203c88a622e88c649b926a6f69265046d2620d0816649f92620469282048925645f8336478925e49e89ba077925a59280ae2fa927270c9219077c5d212786a63b18ed23a98f4e2a289ea27985c105ed42e1a94167498811a4a08122495917e03c90164048336478925e4249272396867e496845649e412345f960203c9016404995a1619dce49e925a4998cca048927e6fa92722909a4d048ca4a693411b4989602366885203cd27a49d811a44280f20489282059925a07791e2576925e0cf834645f92620a88e5216386723729bb60bb981a495817a3108649077d8a249d4167048928203c9276442943a5b1412349d812249681c66029261048d27626e91c649740f349d812249881c649689ba44280f249a88be0779f9503cd2766028166499927603c927e49881c649689ba44288d280681df4708f4503cd27649881c64968cca26e811a4428dea298928217e833235891e26e589ee03c92522908321059d27649881c6496910a232816649f8dea4a08b52497863e0c94167)) (q (ReplayFast.packedGroup 6 0x50c3f61058142108831600a9d5e42985020c786027ee8d76659855212045030a49b350fdc416050802a7578502162831e50e92467ee922e49383f648a450300a841675782d6108851215584ef108802a757831e13b8481105c02a757802a1058d7618044ef35d83162f59f61105c02a1058601120d88266884da64b441712082da0b38142108831610e831e00a80fe13b8416140868a8039965140c9c625186c218c89a22cb87b513bc31e0c583fe5d396ca136978d12dca7a88a44830c5842b00a8599105d7525b384da5e441432f581410f9df3e60c412f04b80450d5c02a42943070c58595084ccde15f41430508bb106fc3566238306674414308481be27b842210a831610e831e00a8d762518d6a13b9a320f9865e1ed814230488e623a84161ab8219105c02a0c7842206f8d7635a831610e84ee0f984821608bed050c02a0c7842206f821235d8d6a0c5843a13b83e6251865e1ed83a227b9a3210581421238b3e1c885010f9cf6e1a39a1262784da66f41430c7842227b821235d8d6a68c831610e84ee06f841610a802a050909a17f41432c984b6123868e15985021e38786144814274296de5b6978a59c96ca0f99655140e19a23c44ef2519dda1b044b72c68b26122421306f84220c5843a00a83fe08484b212d802e091a1263198d7e35a85921a384ed084c1be27b8416108831610e802a180894635a89c63018d7e357855215584861228556154855a0c583fe5a985023069616008802e09181d221b81420f0821238c459329f86c230588bd13bc31603fa2a60c79f5e3db9a1262784ee613450306b804506fc1be2ec430b62a985213599c50c1c4ee60f41bf251831610e8d6a1cd89c635f8d5e35d830627b842a00a830a06f81a61b5859106fc316140831e173885e07285f623c8be244f911a44581be51382a27654be380c952e1dd878a54088420d192e64d2930a58c9ed517dc5f60c7485f0c585020c788ea17dd9c621783464b9849e4c245032a083fe12c802e0bb9eae2e8430b251831610e8d6a1cd89c635d841619d82ba29c8bee7bf81ca30343072a089ee10584220c5843a2ec8d762518d6a271873617d81a607281b223a87ce140830a0bb83062f88bee303daf62ac8c1a8274bef19789466d987b52f8d31e0c783164be84b212799c517dcbb2251831610e8d6a1cd802a4c7831e29c92fa17d82a20c382e64e9933e64393ad17dc31617d450335f8d5e35d831e0c59d560ff8a3a1409742136977927cd3360f7920127bcbee2f889f2222842a23488c6842802a44889ee44083de44749ef27b91252fbcbe200a860223d93712f8c9f222288ba230842a842913127ccbd6225c9f24dc88964e14bd723d8bb11cac02a75746af03a85a517cc3de7f7445309980410f7c336814a15e4e9431f0c592d20c783160c9c02a4af431f0c783164b5431f0c583460c99111097c34644441eb60081ea5f842331a69bd6010418b86082e1024d3aa8a3933d000c092300802a08c80022fa94d6802a03a2f58a4a06288e22f89bde3cf9b720978bee180932a175994d097c1a64e496d629c92f1062c0022fa94d6802815a06240f31488285000cc0200a823203c81a611081e60be87d205680021808a4d062c1a608940f330080f24eb99c223687ba6e99366231998103cc092300802a0d680f2062933e0978c264cd88a60c79a2e26d88e24cb425f23681aa534815a097431f2928d062298a8a3cf9b727ee8da5062c092300802a08c835a0c7818a2668f82670431f03c86020c7931e175815a09799f50c7cd067ee8da63f58f4e1808a322929bde0d083de0c786ae46543df65385d62c0883a4c340f329680f24e5933e4a990823f38f2a89993a5062d99e7998c2503cca5a28f8a0e06285f20c791927b583de03c93410f7ca3e2839bde114932e2299ba64cd431f17c9cf60c783426f7a01a46588a66e9919d0c7cf3e03c943d062ca5a28f8a1634182a2745830e182817606a8da63098fca3f58f123d39bde06293564e088e22299a2d062d42a4d49cb620e824e42592c9024c02a08c93aa4ee93460248a16296939e0d091ae0a8830e05d81aa50a938d024c23200a93ba0c786020248bea2fb83dd024c31e05681a61108c0207982fa1f48a4e000d7e6667980600081023848e22062818620d80923068b32635431f0568c0208c835a09793ba4ab8bf2667425f30994f63e0a26a1ca86c508cc23234a8c0223d825e6af815a1f497e6641997207980023878e066668ada6c3425f0c588f60568a763618a2e2988d56329882e6228e6d08cc232298802a30088f605684063618a763ac8a2e37199260c7988a39b8ca616642332988c0207987d223d815a28484063618c2629d85763458dc6346988a17a840239b802e2428ca66bda00a5fc99f6673985e000823201384ce0974c0300a8df92f8d3662fb93512f6cbda4e1889e4d64bdb23188a64d44bd74eb8bee4e14bd31a6830d2f3c2b21a245f746993ae17d92f9195caae) (ReplayFast.packedGroup 6 0x17c815a482920647e9d4e47f44bb14c8d7610d428b3568d66232853235e8d7610e8c6e10483f2189844a0a284ba6a18b0602087022d286fe01144bb10683ee10484ee1e8897e262871e12e964608688e2392885512ec04612e93ea1bf8a321b8428b6ce90b6144821a0a244ef10684ee591955612e44ef011821a06b85f205d84ed189cc9e324812a17e45db58193a516cc346445438369084a501fc21a54b807e0f78381139c2be15f428b54b8289136ca7623d8dc5132c4ca5e997aa13497a1132c4ca5f284e65f144cb13284da5f345231129519145c35a0d8833d0a1c8060a141bb06ea0fe01044eb26ba2d103cc34603c44df316865204a8cb90bccd4e34941b30bc81b20c344cf18c8dd503cd13a03c913d103ccc600e407f01f915d0e0c07e45042eb01f913d0a2c07e45141fb07e922d071c1c60a2968613896a90a2c4ce13296790a1ca7e0a49eb1096c3fa07ccb9a2e0833d071d7325ac84d65a241b744685d6052c02a447413f1769309046c09601040f30cd869e16f910204680f244596d63f38f2a18982a23f78a4a3418d2a1a78d9a04f912e09d89d20b8913607c80e626e9cde6d08ede31b8c52449888a6e6875e2248a0e285912a0c39d1679c8bce06d413f44586267e1411b16180f300d84f644d407f4468d0e01f91320c785ce03c91024458cce78f9cae513863e43f8fce0b989ea00a8e9a4479a627b38952443828a50781ca19040f3446807e0c785ce0ba944e445407f01f9119022dc6a046407f01f831e44784be44d407f0719131013c07e0528316149808a23e804e10795e5013c14a14984fe03c808a23e807e76f87d2137972234b967e5c4965e5b9804e10396de04185b204f8516096414b6af807d03cc07e02188fa24180f1022c90623e808a0c5807e021828676f837e2888a0a050882a1dd898625a82e2052807d022c08a23e89027f8408b01f808623e9dbe28984ea8b6852213f89320e096e602296ed0e0c07e0e096de0218b0e0d68e1a13788fe5b9967e597971a2df8e0113ac07e23e9dbe289893200a8dfe4ec8c725e0414b23e814a76f43831028382386408b10296de16c932501fc07e148807e1499722022807e14683165bb8a2623e8a0a0dc8d925c48d2e4e7408b01f808a14684de23e931a0e096de16c84fe5b944df0c596ed022c07e02283162898a0a36488fa146936e4e7971213787da5dd8d2e5d644df59a8d2e59b407f2dd86d213a84065b7946a01f873a1374bd700a85bd13ac6d251a807e13a46d300a807e7dd85a513ac8fa59f96ee146972213a92cd137c14200a831e24089061809af634a8bd62f884de2de86d1137d65a59b84de5994be35a5978613797452f5d7765a384de5cf4b77567837e79aa1ba2898a0a36488fa59f96ee5c495e2146972213a9585022ca22282808a20b88f600a8dfe5ca408b0d688fa24188520528e5e1488089052c02a28a8a26288898628285be42988e26de830e066814901fc07e8b149ef22e88d2449491714d8f160c948f309d951121fdefe06d82b521dc87619084fb22b93850f6c88a13e9a6e0f648771909131078c98625f890607847df00d92bd185c3fe268432700d83250d2c8921f74037185803621d425f2698a422b88fa63d08b423c48915055cf763e18f023d39c2e2789bdd00dc03644483464b4403700d82ba05592de4ae861a591831a4a181aa2fc8c2665741570a4887e46183424b4403719f867605592c24b492de1a792ba34392862fc803609792ca30988a677e425f19f867605592c24b492de4a192ba1c7834a4b18f82097434b29188ba3ae92d500dc0364b288de097403700d92c6238825d055c67e4b792ba34386764a1860a0ae92d205592ca2fea03e3f48fd63c28f4e53289e280941574b781563cf9b720d2415777d843a0d1824a44492c606a88da1ee830e2e89f1a055804122fd35a4e59bca4ea40ab0d780a9227c9b672346572a7865521bcd1221f485f00a98e11edc02a73543fb0fe833d1e1c89e32f474300a8181194c43a194438f0d8838d0b2c0d20b2472b0d98c5e17e470729e87051b5c2a245646c322795ad1abc4723d745f73348d1d170c02a76942073448741078c0ba01040ab07880a907cd122441913644f913a2708b5e58841eb07a97ba07c979907ac1ea081411f04783620bd82be6a4423f08f9ed5164c8f620940ab04280aa01044ef485920648291fa50a8a4251994750e3cb1a0e344b72bba1a5116c4b6619444f113980503dc73a03d442351e82da16941fb0d1924107cc1f25e541eb07e81e9081c20660043f700a804505bc16e170845a18483de50141df07783f660984da60b43f71359add050c4ee00a9d5e0fd8142108831e160c50a15645670c59536430450b7468c5e14295360c443f700a90a61ca802a0fd804603a804617c8b722dd9991105c5567a943f70fd8415156d88242b9831105c1420b889d6274831e00a804617c8bd648291fe47e92066a0920d0fdc3160aa829e12c84ed))) (q (q (ReplayFast.packedGroup 6 0x2ec863e3448a7e185840600a803a0c783161998e3216582d633788ca3f1857654d81de35e84d61ab43b30ec863d049c66a0c58bb218f803a8318c2a15d8d1229f81265739a1600b84060c785c6077466b2ec863e00ea0c630a8d1229f8406050831635e95ee045466700a858909cc2722ec8d1200e863e00a831616588ca0118b1a6a38b7109cc03a2ec827205084f2185863e42d941d09cc63e2e68bb2344831610e803a35e8aee18c827118fc31600e8bb2344a1e212b46170c585f700a85a5173c14200e84a1129c03a0c7855206f413701584a66a88135171c03a0c58c421788dd90f7c31654f83de50444d700e831e5d396ca135969904fc13e4d1459b2ac8aa21918931146c7be04e44f3285988513bde56268445f5c4970a30b9719094c25264e445314d8439110c61615f434f25f89022f242cb36ea2190a1cdc211798ed00ec03a2ec40674c786124a9403b1ac803a01990b100ec2ca00e8d5218f82ba19f9d8a42d831900ec6b2019803a42c428317c804500ec6b2019869e0d3803a37e86b24d0911e4cf80ae7b584422348ae23d18f2a199403b01986b20d3911e4c2933e1a7828235b8d660c5831e4b9849e114934233288d200e976224e89d20a180fe647403b4cf9ed61108039114d2e64c2933e0c785ce4d2a0325139cae33382e627a89fa3f49d165078f0a1a28176072933622a884a2529f2d0d3c69e0c5843a0a081520d3864d019c31601986b216940670b2863e1ac83de35980660c586690a0c2820b2437b26f89ba46a42cb1ac8df90a0c6f20f7859a35a84361ac8d6601983160a0863e0b285c617d85190b2cd6a10d859a1bc82820d086e20b242830da831e173931e0a0837a4be84f21838e823b286a50a0d3a6359831e0c584ee114890a321828260b445346983de482867e0ae93a635b8d660c593965ad8f3611444ef4e986b2359806617d84ed1bcc59a35a84361a786b20da8dfa1ac930a4cf8d6e359831e173934226e871a5d880ae4b986f21278b5213c932e3a286de3d39f8e4cc471b4d0933e574831d166c59a1a746e335980660c791aa3218ef645e44531b486b237e83de3598342482833a11491310b2c6b235b82ca46846d3472931d1afd49a4be459b359824e1ac80660c58dfa18f859a0f7866b17186e217dc31e3218ef649083460c5858a21b9105171c6b213b459b1ac8d6624e934201984423bd922d110c31e76c93410d3c6b20d3434b48183de4ce418306091f9061c3464c241631749b5d040d0023fe8cca1109bf648088a60408162481410322989d626e81e633284c610e896647f8a467e38e7a1ec9ae23cf8f4231b8c762d18f023b995021b2834a1f88c2e2ed88462138e261c68102061434f37e8dfe0d380ae0c144bb1739e623b386a50d3c60a0c785ce0d384ba0f7920e4818c8617144bb4d086be0d3cdfa0c58c3d0b2cdfe3548d6637ea07e23e831646483de45d84ba6e695027d6834e0b2808208e85f616644bb019919237e91a60d190fe46383de45d897a2739fd619a84ba7b0918119ac3de45d831619f859917dca3a0c5843a3379d8a4fa874a2199525148c3424c7445337f845219f964634a890a019834222f92a62d484bb1849955114c90a1148bb234a831e1838cca0d09e5e73488bd114c3424be42cf7e9823a6918bfe435428b148922d09ccfae12e838e15d85f5084c272114406701986b20c58dfa0a482126b387cd084c2126ae406708486b237e83160a480661659aba76240671ac80461ac831616982121ac88fe37ea07e37f828a0b382da0c5829210e8b422d99aba2dc85962c99e7619a80ae754890624680661f6428b0c586b237e829237f88fe0a2821210e8b4224e8b662dc85962c89cb619a84ee20c8a221b487da6ae9de1246c5f247d48ff0a286b2084831610e8abe6eb8df63548c6a1ad8595215d31e4eb93a64d68d0e6aa428b1ac8d661804117045828a10d482b08e9fa51f9c63237942cb0ab82a236b427f48288ba47f4067320871e237843a019827e0b280411f6c3de48291e627c8fa648147cf379a11e62546ff7bf90a51bcc31e17393424cf930a4b989ba332849e33e8e8e13c46430158ada1f68e29084cb421ac864218f869e2bc8aee2a8831637e8dfe2dc86d20f782121b8d3a6146d20e0d1886e44d42132d086d20f782aa0c7a2323e48f12146920a19f856611f8211146c9d60c7891a09396e21468e0d1b4c31e0c5922e4d0933e26b95f288c8a420938fa23d38a8a2349f0a447469f1ac8316169465346a93a60d09341190c6b20c585a61ac863e13bc31637e8dfe02b9ed613b83de21b920518fc3161ac8595148d2e60e4929113bd39660e9ed512ee0c6375428b0499a9d099c46e11d8de104bc02a2ec8d6614a843a707859614c82d60a286f2099827204b804617c865a477839e144428b14a8bb200a9c1e16582d60b6828a35e8d5a10e824e68584ba58280727e986fe08e84ee011852a1129f060b589de62685221f387e513bc046) (ReplayFast.packedGroup 6 0x3ca9bea4e584ea4e9484b00a8d9a37e483300a85a11fdc02a25343630d683620a047eb00a93411f8c41a7778b71166cb2a306403b00e85991f6c03a763425300e8251145c03a14541c700e81c5132c03a132425b00e82591f3c03a88444db00e84d91cac03a24541f300e81f11c6c03a83e46f700e87e910cc03a10c46f300e8a751b8c03a28046db00e89310a6c03a0a6435300e8351016c03a01643c700e83c50e5c03a0e5442700e84250fac03a0fa46d700e9f651acc03a2c546af00e8add1a7c03a2b4469300e9bc11a1c03a61b41f700e81f519ac03a2b0466700e9cbd170c03a170464300e8ab518fc03a2a9462700e8a4d185c03a5d9460700e979d087c03a087460300e89fd17cc03a1bd45eb00e948d178c03a7f943fb00e83f9173c03a6ef45c700e951d169c03a5d7458300e8d89159c03a676455f00e9935156c03a364455300e8d8514fc03a363450b00e99ad140c03a66a44f300e96ed135c03a64c44bb00e99d5129c03a669448300e9755116c03a645445300e99e5113c03a64f444300e99ed10fc03a652442f00e98c1108c03a64e441300e97dd101c03a5ec43df00e97f90ecc03a67a438300e99f10dfc03a66d436700e994d0d3c03a678434b00e86461819c5d0cfc03a10b42eb6e382e90c8c7ba721431f0a780410c5c03a10b88120cf40c300e8d1224c8c9632887f6030430b0d984510c1dbea18985950bdc15a2f5411704591190bac63237842cf416853e40c429349093a64d68b5e215428323d804909cc64618a8df507ec03a2a4993d06fc03a825418748f924648a8d3e492414300a8df104bc73a17a412700e9941041caee1ca4103161803502ac02a37f408f260834d01fdb162c0813d015c03a10f404b00e833d011c9d2739866d00ec02a0c1807e0df804601580aa185821a012824e06a9cb608b803a0c5850200088e501fc04a09380aa00e831e16083e5012c07e00e9906185810201180aa59182c22a0814200a81e6015803a0c59832666972a1088b7a012837e6af85325f98106049404b5f098d602385120129881040c02a0c140ab00a90a600a9f3602a812e2ec89d2297803a040812a32a9ca24774103015812e2748bb2297804600a9f3602a91f20c791f67ed803a0c591ee0e6849e18399be12e868e1a1810247e413700a9c8904bc02a0d5860202a802a0c79f367ed89ba48191f647c812e47b860e059412f0c580aa00a831e7cd9fb626e920647d91f202292160a48c86290803a232a1e22fa812e27c81361519e2e2a54137224803e5cd412f02a920600a91f67ed9f360c789ba47c808a485803a33782aa0118a1247f832222e89d6237977e73a40ab00a8281011c0aa00a804600e82ea50e830502ac05600e80aa08097c102ac0aa00e97e5045c1864c740ab00a837e02a803a0c780460bd802a0df8bd602a80460a881422ec803a0c7831613c81be0c485e254d99de3198a9502ac02a01181422ec837e2f5803a0c7831602a84f250798a62a58d166be848102ac02a050960a0118a822ec8d5a0df8d7a045831604b80aa7e982ce2e840ab00a837e015804604b81425828a822ec8d5a35e811669187d201c831610e803a242892e04d887e0ad80aa14481fa7ee989e1b699fd07ec02a011831600e81f904dc02a011831604b803a04d81fb50e859504dc02a0df805600e82ea1a2856214481f9015c02a015834a09c8136082830a74983060c5843a00e850229c86d6169430b0c780560d2821609c803a0df81360c290a603a85f248291fa22c815a47f4137015834a08281360c58c5e1429536165855601f848600e85f2659844e479411b018810a046434b01581360df827200e831e01182f714283e504dc0560c7803a09c837e156405709c805600e831e0c5802a04d806a837946a3b89abe2a897f62e385a60b782f6159893e13c83dd0bdc05609c803a5f6831604d9abe5fb946a5fd890e0c78b8e8378aa254d802a0b79d1624f834909cc3160b585f5015c05604c813701f814210d412700e831e66899721908c8e04d4057050803a666827204183166af806a8408132050803a0c78b7a66895a265c8056190812681e427301f803a64141273858c8e0e0407f09c8126101841200a803a0bd83b214484424f5807d110c27200e84060ec85120c5802a16585620bd812617397d211a816d0ecc616101803a0c782d60f984a617390b60ec86160b482de0c5802a16582f609c840610483fe155855e4fb8046110809a03a845a08944a7185802a0bd804603a8b710ecc6160b482de0b5831600a85960bd8126101803a0c7a0ae1a4856a129969e135847226885ce1da84b50bdc6162ec8406050802a0c5803a0c782a20ec85960b582de07785ce0bd85520f942f70a88a820c69d167bf809628a84f20bd80e612d43b309c840600a803a0c58512165856218582a2077831a4f585cd09cc02a049831e491922e49384be48a4127185863e04982a2077d0b60c6847269441270ec81262a88272)) (q (ReplayFast.packedGroup 6 0x2709caa46285b20a8995a4a2831a05585ed116c3422318b5241391a211692f66b88346210912e23d8ae6193445b21b9839073c42e0408b5200a81160408482116861223183421598ae23d28f7e073928a7548bea31141cf00a827a120834229f81ce276918a4fa82ba3379d5228a84ed073dd6204088c6073456709e92a24689d62073d95a23b81cd120c116183845b2dc856509ec102045842e116827a12085f22318a5e23e8d1229f86ba18486ca3f08c4a2fa8baa379855a25d899e327a1a611346cb2318f7a0d0a21625e89d20c6940e06991811aec10210b845a09e848217c8d12159a1ae509805a18c9c7a2d845f3297860a19f85f223186a60d08ece46289d288545f34f4971d120c27a116810210b89c2045848201985f219fa20a4be45f3045810210b845a09e848201984d5120d05a1a09d620a486ba4e196464698a6e1c392fa183848268d427b116842e344811604085d200d9bea32993c61b68baa17c937222d9bea4168d124f18baa32989c25038c4a81b8f862568cca3bc87464be86ca19f894209e864d17cc02a5148a4655a445b5eb842d04cc02a34481160409b3604c8a5e6fb86d21f783c617c842e174838211686d517cc02a4b993421278b52672413300a8d2a04c8d126cd97ae1b48102270866a17c9a225369caa3e88f4e1bd93722109bdd1bdc6ce09293951b4cd121739b55116c49e724413304c9341045c02a04584b210b810211693264c786d2656928e1bd87174c581572d4815677f46f721b92e23328d1240a81aa507851e2858a2a29187ca4c446d31b484b1172c02a4cd458b00a919112cc02a4c2445b116931d0f4c02a058828a0f4445b00a810226d8a4a4c2842e6f78b523d18f4a3ca8f7e72a92e27548bea3f044572288161114c02a34a88c6024442f4e996064e9842e6568e9510bc10204c92aa0be93a626d932218488c64e9962e80642fb1759321073c1622dc85ca11441334e981020d083464ec91aa44d995a4aa81324e28183058817b2fd889a7259dba3dd89e23c09c2d04cc2a26de8d1241981aa5078ba20c688c62858a2a18e87ca4dd8a3228a906629f87160868dd21cb813227488864e68dc21bd4103040912210b83464d641671848455040d35e00a818210b858a4d9935a04092966568bc1040c1024d689ba10b885a00d903a0be818e06681aa05e92ea1878342465930e0738166594935631b821224e42fb162936662f842e040885a00d92ea4c381ce2e8849e12c8459040c02a0be858a10b93664d8810206a935a37f88fe38f92964c3a0664ba48ff412901e3058d9d216d35a1629366344903a2168bda13a8a623e0897e1f2485b4d6885a4659bea16193564ba8a423329e91162c42e162935d216c34210b459f17583b1162d35a0d1912200a935a0cd858a36691fa0a89b7a37e930e167936217588ad167ca8226e8d9a59d8fd63d39f8e4d38a6200082821bc843228999260a3458b2f09359115c5d671491b505ec02a4d4817a3cf84564d98f4a3df8bda4d785837548bea126e29e058417b4d68bda126817a4d8449b4c38ae24d5935e26e83460d09122465964602b92964d997ae4f744576dc95224c3417b0be935e040d35a47e8bc24d6817a11592ea4d984f6040445705e9366341935a26e8a4a2f68edd05ed35a40e85824d589d216292ea0d191224c3995a1758456183929600d827621681621268179162d03a19f86ba0d19121160d30e4d689ba7b68fbe3d38bda80642cb28a82c90b9cf3e4e990667e393760d0833646a920e2599a1a3ee9399061cb5a2338c99058c02a16292460618fd63d38fd23df8fce3ca924226e88fe0d0917a0d19106058921e242924e4028bf27e38fc248d923220e896648894ee48f418723f890a4938162703921d058c02a058922623f924216283465919105058c8fe490859e00a88fe490922a242924e72b83364778fce3ca8fca3aa8cce1868d0e4028346441992628582e628d924605889ba737803631b86ee0618dfa160490b23f9242167924223f890a4878336477995a81d490b00a858a00a88fe4919242242917a24392263328346441922a819924a16592424029bea232923e69d9231243c90a45e802a23f92420d1943a4418dfe21bc58621b490b490834223fc02a48b48cb656883922fc02a4a448af00a9d7922ac06201a8055224c02a4d1442f00a932d07ec1fa10b486700a88ae4cd416b00a8169215c02a4cc484b0cd93a516fcff622e8ff10c8c3226ab94d113ac8ba231934d0a4d24200a82921a093ae13a85bd0a4c02a16f82a24c7933e44c905a7459efe1f1831a07282924e193ae21292fa213826e49090be4d693a65219dc9213c02a1f784b2181484b00a85be285a08e4e58a3684785862fa87de490887670c93a50a4c02a285a08e4e582e64cf82924be85861f793a626b80890a4c02a4cf861a3438d9a6db8fca3aa816200d826e42f829113ac02a4cf931e1868d0e212996619d92fa5059b6e02485d23f38036) (ReplayFast.packedGroup 6 0x592912e2fa849a21d89ee0959a7201390b60a0449b2b88f4a3df8499176c5b206d9132176911644c806612b9bea44b81622909635176c11627582a23448a7e21d89ee1d4871e29881de0a0804e2688e4e3348dba217869116cd40e05241b744e81b622b45af11d833d168c8f605042cf1fd806500ac02a0b3430700a830509cc02a09c42eb00a82e9165c02a1bf423f00a823d04fc02a04f428b00a8289151c02a151426700a8265024c02a024416f00a816d163c02a7c8458300aa039159c02a3db454f00a8695150c02a80c450b00a8711140c02a37844ff00a8f6513bc02a53f44d700aa07d129c02a51e448300aa26d116c02a2e5445700a92e510bc02a1a243eb00a868d0f4c35e0d683b10acc02a86080120e184fe0ac9f5616843b338c81610e5c51620583510e2c02a803437f23e804e39b434f00a90310c2c02a47d42fb00a93490b9dcde01942cb03a810101fc02a01f42c72aa835a2b38cae0c242932838a2e14f425733782ba73a4067095938a01987ea4aa90664e983460cd834244d920e46a81aa0a8941e68693222858a2a28d810204587ca4ed93760928f3e6dc9e110a1c02a02b812a37e8395095c7ea212825509ec89a2a342570198256483883657d8bea4e9802a04587ea01990660d18342592913646a883a1654257483827a0a182564e980661fa92aa4198292238937657093b64c886120d091aa72d883a21b824e03f98227f083ea129829737085090a4c5da1fa428700a8dfe1fa93b24c885d60d9427b00a93a61fa920e20d8066229828609e93b237f82fa0ec428700a8c2677e427b4e988a609587ea58187ea3a587ea019906672d883a21b80fe6089fc214042574e980661fa92aa040811622689b64ed862e09594ca27d89e216b42573c08f0a3cf8fd280989e680f40674c880664ec87ea175827a4bf860e0a19cca09542871fa932209e92fe183828648380664ec85d61a084d509ec7ea4e9828609e920d0a1c84a1fa427b5919605019c02a4e9806637e827a483802a4d083460d0913665691a909ec02a0e2406700a93424e98efa41980661cd89467648719019c02a01993424e9827a0a182a21619bea095939a6dc89a60b996050a1c02a194427b00a93426088365019c02a4d093a60198dfa4ed833648382862908a464e6937623d855232982790a1c02a4c8810223193420cd920e1868d0e26d8ede4bf86760588b722d69a09019c02a4d080663be427b00a93224d093b6608861a0d386768a99fc20df41cf1ee9dde040418763f816105fc02a4cf417b00a86be4b941332d78161045c02a04c8116040817a10b8dfe05f85d60248b026c6818650e9301061cb5223183466b8913a28f8a420d0939e1bb91ad05ec02a06192e6040817a22f9d622f6813222493423329be63e88f4e8078279061c17a22f813200a99b905ec17a05fc13222b417b00a817e04c8892040809200a88c626da01a3d28f7e3d19cba29281627879c9605e8bba2fa85ca21594d6770911e1c2818505fc10204c817e2ea88ae00a81ce224417f00a8132224810205f8126073c092292956a4d0417f00a813205f81ce09ec09222b41cf04c88ae00a81322248a4a0408d2e4d09d5233a8cca4b9417f00a817e06a911e04c88920408bea07380920758f4a3df8fc24d041cf00a817e21881aa163813237f83b105fc02a05d813222481022f685ca1e18f023cfa01e4cf413300a806607388be05f811680381324d092e633281022708b52058828a2dc83d272a82864478f8e3e78fa23a48eee3df8f4e5f585421539dfe464849e25785ca1f794d66fa885609289aa58341cf00a80664d0817e4b98cca04089c22d49d62172870e0589caa56e8f9e4648eee6568186447417f00a80664d081027548bea05f9d622f6922e00a9d621729646447a29e3ba88a105fc02a7548bea019810205f919207385ca1b08161073c02a019817e19f82ba05a9c76447417f00a806622f9d5219f82ba04093422d4886e447858e05f85ca2dc9976055c8620c6406700a8116040842e09e81564e5845a07392fa0ae9d522fa8292469886e44c88ce2ef8f863bc829601992a605f93860c68862654429775884564e1429300a81320558102045842e09e939611681ce4be9d520ae82c22768a7e0c682ca0c441cf33281ce469833a0a5913246f938628482c64dc41cf183853a7bf884e07392a66568291073cb522709caa3e78f7e3bb8f8e3a4905a77f81ce4e1937221f88f62b9445b10b81020558b5209e93962708132182867e1a08dc24be92a672a8f8e3e78e923998eee3df9dfe4e181ce4dc94d644c9e0205841cf3328b5226a895e7168161055c27a10b813234481ce19f868237081020558f463ca8459055c8c60d1824a2b8912e4db92a253581564e0445b04088c62d489c272a92f62b88f4672e81024bd8a422318b52270816287d851e31b895a1b694da1d141cf00a827a10b811604081ce174803623183421168ae23d18f4a3ca8f7e1608b52)))) (q (q (q (ReplayFast.packedGroup 6 0x1918235094ddbe0218b0e7fb821a6af423717f8559049c25204942230888035080ca7e33689a103ac20210140a313595cd009c06e00980a22c39dbe7fb9bea0ca40a3009806e0288b0674d9ac66fa843a03a89c60c140a300980a258782d624e40a3009806e02880eb03a86ad028c0267f69d59009c5f6009829601b80a21ab40270a59ffe01b894658797267fb87761d785f620c9ad2273800623e8572058802603582ae18d82360f042af05890420f088ba41640273dc80ee009865d0a5c06e2c39fee76f821a837423708d8c82225413704d85f509ac8028a1423b2019ac508dc10213a88b64dc400300093a9045ddca019400308e92ae000937a22e8a46224834600d8336484834246b906e4c9826a04587b6232823603a89d64c0832601f839a4e3849e0d986062fd829509ad3ba097ceba019423b000937a22e8a46224834600d8336484834246b964665693ba4c9818315081230488065000c8920cd92120d180360d091ae0a89b7a41b80020698ba218e815a57f40032248336484834246b82a20d1803641b81824e3823653581aa236a2b200081de2e883221968435060d2ae08e8182040423b22988924ab834600d8336484834246b906e03a9cb625988e2093825e4e74237224811668682a282640330fc8031083c502300852d06ec1e60fd40b7275810101cd55e65540330cf804a2a78aae2b18abe07c803201c80b61b185fe06e9d3a08d821602a820d08dc1f206e848e2ab8482575803208a81bb2a78aae2b180b60cf8032069804a12d8abe17f86c601c81ba083cc4e775835506ecac62af804a2ab85fe02a40b700c81ba02d81f22b1833e196819e82a822906ec03207c833e012881202d80721208b8a2b1865a054814606e88e6397883102dc04a0cf8aae2b18abe17f803212081f208d881a08e83ea159849208381ae02d423b00480220ab82d908dc906120804a2e18b8a08d83ea2a09ee108dc04a0cf8aae2b18abe17f803212081f2124820e06b81a615983da02dc1422259a0501ccac62af804a2ab833e02d85fe08e8032008807208d848207c814209a82db06981b509ac3ea159848a1249a0e8349ced08ec04a0cf80b608e8b862418b8a29f8a3a2ab8ac62af87fa17f8a6609a82de22b40b70cf80320568aae2b181f201284820cf807200c83e21238b8a196814682a80b606e81626ba849a0b788320b6827608a841e1e888e50f6c15a0cf403301289ca012833e2b18abe2ab803202a804a2e281f211e94fa0f6998111ec48213c8ac607c8a9e11e874e150996513cc04a0cf81f212384b6144816112dc9ca7e0449b2ab9aea1a144832af8aae2a78ac620f804a01985fe05081626ba9ca10b7cabe2b18aae17f807d09fc3f20124263300811636f9e79028c0560568152012811214582167e0826202883561a681b603581163009981028c0560569f8214580a20d58263120804a01581120569f8208585161cc806609889060588152034810e0a780ea0019a2614d82de16184b686c83c21d0827d120c0560569f8208585161cc80660588152034810e03aa0ba2dc8742106827e2b583c1108c9ba26b9395104d09a3009b120ba43df1e88101095c646298855908ccd1215642030808411086c5267d040f30158afa03c420b01594620cf41ff08681fd081ce3611981ff54b803507dc632050410f0a881b5042d2a6479833622f40772d7806500ac20601d810e2f583f600a82a207f81f6042909a6c48b7230088ae2758d120b880726919d6e1b6885e0fe41f707d803507fc2a2018820a06d80da07f420b018810a0468f225ba9efe1da87921168749081c3de058407705883de01d8b42058810e8689b1201987420d58c0222b8d12081855a31b96f22bb8632140860a8898309081c74248289ba28f8a6229791fe09f92067e58f466b88f2a47ba23206fc5860c940778688b7201d806208280ea035825606d407786881be01d94963c39aca0518b222e9823106fc162043820625e8c0222b81be2c9847e6caa29a199830d081c2060a882570ae8831081c16213c909a043804a06f93d6081831a15e8dbe7e842072a090ce0ae964650c410f095810e2f5815a08143df11383732d58065081c10e12082161088356028905a0d3834216f40a32e881460858062196869a03580a20c3a0ea2f6410f018810e08580ea69f81022dc820507fc116300410f120837200d83f650783de04381fe6c9831610844830dc81621209f8223d80a9120c4821a142570dc825605884836cc81bd095c3721a18161081c422113873e15741b72e88869052c5ca229817d03cc056852833d022c71e040404f081848100dc04e052913203c804e052913e44c911a18680364498a460954037019804e05281b600d913e4468d0e186913226e808a59d912e3f38f2a7828c6e6e59b2204041b7446804e052913206d912e269913e343861a01989622d58161095c06627b812106dc14a6fa940d013c3f644c811606d85b2275806617680ae) (ReplayFast.packedGroup 6 0x8c8f6008815e08740238408281006c28223d86f27948551004ca6223d80120a6868e173801a0ff801217b8c5e1bc8a1a19a88f610c8a6232e9e962bb9a8a128401b004801a02d816a15e401b1738d4e004802200684d60ff9d31008c8f601580121738a6223d8022013882e16c850d013c02201385ce2c280123178a6210e87ee1ef87c217e8322300850e0809f7224d82be0bf404f29888f6288837e20b40231738d4e00487f200680a2143401b057814e10e8a2a287824680d885213b840d004c5ce43780121738a6223d80222898d1a34482f20a6a2a661082420c9801a195815a19494ce0b681062c280662d4838261684e262c401b23d80221739842090a2a63468d120bc8012317843a2c1834a0068ce25428b2e128402323d8022201802f6af8055008c0121738a6200b85ce6c783261bc85ce13580667c19e961438b5204180225a485a613896c100bdb1e24d40131738c5e2228a6225a8012353802e32e89d20bd824655f8bfe1eb806631b843a3008b5233b8f8e3c084de0f1804e8a944df4e1919e0d085c90f1c70e211958a2fd882222f42f761085cd00bc5ce0048d4e25b896a2c290de008c8f674c8055004c96e25a8c5e29888f610c83c61779842008802e00482f62bb85e22c286560a0815a10084a211a86950bdc6f223d8cba137891e0bd86551a5c1e60ec45cf23d85c7154844308c8c010b8c5c6110985613898ad082d9925ca85ce76a410f0698225036c0da04341b30a881b202d820a8b382e209ba0726f181fd082c2a206c80e6036a0721f181b60108ba608245230b28521067ca0e28b8559045c2a60454193744819e07f8192010457f2a69435148c57a19644f7200a08112cd2a60e492f9124c04a205833d018c2ca03584922ae9e760188831044c11281c42ab02680f5018c0620aa82be03b814511fc5d6034443f18d8026040440f0af8115055c2ba19f8156592412b1ee8675034d31e04a80d10cdc1a629c40d3034931d027c09e07940d34638336034436f23d85510cdc34612c432b02689a207984e9093c08a159888104ac34212c40d312c80d24b885864ae806604a931a321824e01f8cb610f424f4c7852212c80d24b8833647c824e4ca82af33782aa0db867e11f82ee15f82ae0c681aa5a0424f12c80d24b880664ae812a4c68c860aa931e093840e53b93122228f9205685923c4891104ac4b203492e201992ba4c7902a274833647c86964ca84f60008a5e04a832a0a18c0232a89461788c9e2c4469702b87b5093ccc6291956e33c824e111468b0518041196c15a00d452314891f206984b229c80d24b845c30a8869514ee2ce01045234c783370cd84b1114c15a196442f06a81b50b9c18e06d419f06781fd045c39a26840d34c78346148918e04580024c780d24c6869a01983363328c7a47c9ea288d82a2093845211141174c791ca0b9931e0cd91f20a8842e4c484460928f463ca8116058444702d82ca0b8442f4c7833647c82a2034931a290853a29888f6056868a31b842e1a580664a38cca5cd85c22299d024c5442f10b8c0210c42e74c780d24c689a614e824e0d0918e111833647c868a31b963a3c48f920b9468b23d8232199842d111c0d24c6931e290931e01981621119635034c53a4c780d20d0918e197dbea12b45c3197871615e40ff29782a28239bea27488fa24e976203f80de34482326eb805a820868a08d40df170842d034d31e0008a4a1a6807e40a83420cd918e47c82a227482760b8806603780d20b281620438b5e06a9ae222693151a6d8b64c7869a01989ba22b836630086a65948ed231b8f4e08c9f8e4c4442f0a89d160c381a610b46971a086951a6c53a0e2860a4c7834246382a20d1869706983191a4c1ca743468f0f685b224d468b0c8820119dc08a21e41e70798e2d033c1e60334653079865103bc1e603b422f07988e9074c1e607440fb07980f9076c1e6076403708b8035089c22600d422b08a803515ec57a00d45671598035038c0e200d40d703580350b2c2ca00d415b0568035197c8da00d4217085803506bc1ae00d41a70698035066c19a00d419f0678035068c1a200d41ab06a8035063c18e00d41470518035054c15200d40d30348035037c0de00d41970658035064c19200d44df1379de9095c8f6095434b0d88349195ca621f642f331682f1177cac6195423b01e823904fc5de04f465b23d91d5194c73a23b464f1ce870118ec73a1be41031e9810118dc79604046071e6810117cc6ea04045ef2358101176c77204045bf1dd810116cc6de040457b2388101159c8de040455f1de8101038c0e204044f31d9810113ac75e04044b71d68101127c756040449b1b98101124c79204044831d8810111ec78204044071e381010fdc76e04043eb1e281010f8c77e04040d70358101036c0da04040e703981010f6c9ce040439b1c981010c8c72204042df10e85f90b6c3621c1411f335811d0abc57e1619af50a5cc02667423329888f608c4237)) (q (ReplayFast.packedGroup 6 0x44833d04bdd1201041136c9846e02840a701e806e0cf8466028c1ea08840832bf8af2106402b11c8049002c00a058401b012841e0cf400b00a85da16f808638c808600a85da002837261e400b00a85be176800a0dc97bd002c08600a83f612785be176a0d6002808204480321a7868600683ca60a84e205a80a60c98afe2f79bea08e80b1020d70a5a883ca593401b020800a00a85da12785be0fd80860ec816a029a0d609a88fa09d857212b400b002802a16f85da02183b1002c02a00285f212688fa04d8162159857a176849e16f83f602180a200ca0d600685726e69fee2f781b5028c1122a08a7e81aa00a05b854e5da401b23ea0d615c883209d84ad002c13600a857a176800a006a0be00b401b04d802a15e800a0209e8e82f87ce2a68666264835e058802a15985da12785be0fd80868358686015804a54581466a58bd211789a211680660069565002c13600a857a17685be0fd808602880b2545823a0638a9a00283b502cc2060cf400b0d7800a02ca286111812e06c40a305880a20c99bfa0ea857e0eb413700a857a16f80862c1813605c9ac5063c56e15884460c6835504dc02a15e9a8617685be0fd808604d816202a98825f083ca6644173003807a0cf8056081a18d04bc04a05c81c5044c57285840a383584c610584a613280a20f296a100ac06600a80862d4818e044812e033a08218e9cda2c182e20c9853601582160ec855606dc02e24e8831006c7f600641373298135063c18e02181b601e833d06dc11201241b314d8429063c06e01e818e021869e01581fe033a0b206ba18d064c0ce19481c2710418f003819100ac18e00a8082064c11202181920518055064c112029418f02087fe24a863904bc0861a7402b020811200a80a7021869e029402b020811204b80860638806545976e085863a820851601283b22a7840211a846212882b6064839e00a865e0d541930108212165402b00a8356715807d063c082044813b0218055044cafe13d410b1428309029c056012807a04440876af80a604e835a0268b0e021a08276f827604282a206c844504ec10a0269dbe02982762c3808682082520d68066000858e1fd830a0d182ca1119d1206482a61a2410b04e809a76f80a62c3808682083da09480060df8586858816201987f604291ee0e480aa635413b0269dbe02982a22c3808682083da09480060df80aa04e40d704381a60518ba208a80d601040a705a809a76f8b0e021a0820f680060df821a20c8a160ac835a0d582ba0c4801e0c3856a029804104ec066058959a728402f02a802e22b409b090815a04e80860d68356026899e063819a08981fe0ad880285d821e11681de128418f0d68086090899e007897605680062c3837e06d842e01081a60bb818e200959a08d418f08781de0a387fe296803680b8419026c13a0d5824205680860df835a026897a063801f00782e5063c37e021813a090815a026897a0d5835a063819a08981fe2f48802340a17628d821e4f181de02a84a1063c08604e83560d68bad026c356001835a02682460638bad091c22607f82aa15e409b026819a07f41c70d5859607182b5090c13a05a42370d689ca23d863202a859a14b413b021823604e82ca16c80be2c38022001837e0da82420a8832a330816201984222d583d62db8cf9090c23604e816211e82ca16f80662d587f665d88d24824237149813a034835a08d82a60a8829e21482420d9836e0008092175830a0cc857a00d424311080a908dcb0e0218022062413b2c38086008813a19341c706687d504ee23a8609b9d049c15a089404f23484f900bc16200080662d59491006c6a20c2401300488f6006802e10685ce049804e096412723d801200b841a2cb806604194e62989e9616c868e2498635013c8f6004802e1068126041801a10e803a2c2804e19188d21bc84fe654813a317991e16a80d104ec43a00688f6004802e106803a01981065398a6217e813a32e403b298803a08c8c1e08d413b16c9d75013c8f6004802e0498326013817d00bc01a23d86426c4802e053840100bc01223d802e164401b23d85c604180660c9801223d843a058863e2d583f2034813a071801a11241c70499976174886504ec7ba1f88c1211d9b2a5398129041c01223d8452067815a041946a01541070048659006c30617d401300685ce004840a6af84da29888f6840851a8328b0a10e8c0207f81068c4401323d805617381c609084d63538012298815e1fc813a28e882a8878c9e10e828612b424305880661738c6e22288f687d8f9e3dfa29e2fa824217b9772128424319a80d20c985821748365071c8f6071815a01541c7173801222288f60c9816231b816a0f98c0201984ae87d80ae3e79f063dfa29e2fa8f260fe413b0c9a2c607141070fc8632099402302d89d2193401b29888f60a08022067813a00680128b683260588076028c44e66384d2648404f17480d1006c282298801a0f685b21a38532540401b0068442) (ReplayFast.packedGroup 6 0x57814e0028cfe02d83de0e68539025c056000801a05a8812203800a01980aa2d5806a664807f2bb909a73e88f232c406b0d9999a34b99a1011c0560118002204851600681ba01a806685d8c02728406b0048682030404700287d234a804601a840602a99920d999726208b4e04f8ec101ac046015815e00680fa0279772034805634a880e002888a07e807e175858623c80667b584562d78a526b8817d011cd2a0118056057801a102806a027848e1218b6a34a8b5a6bc999101acd2a017c40602040470158812145815e203814e006811a8189bf23c880960a781e616e85ee0fa84f207489a20bb804602a8b921284057017800a26c8dc6015806a1b680a901ac05e01580a202a405700284da000805e26c81620158af62c2837201a40a3328801101ad4920e0405f058801a06e806a000805e02885ee02c80d202a80c5035c28a0d184b1031c0d650e836682d85d60a298d502cc14203b40a301a8b5a02881425dc9991028c0a22d6805e006816a06e82a277d80c601a8002002888a05584260da80b22ea8c4a3e18f7a3d38e6207584b20f340b32d6801a0a89df6188821e50784020708aae0389fea33f40a3194801901ac05e00288f6298882e15d821d017c00a006805e0d888f600486e21368622768800632585de30082ea1a081b9017c01a028805e07f80d610180b2300405f006805e07281b9017c0e6028800a00687d206e806a0c58c02194846665c8406144805e62040e7189835200681ba05a806a1a09d1616b8a361f940a300681ba0d4801a01a80a20c580f619480e675b867203a40f775881ca03ac14203540e7039816901ac01a03d838601a807e03a40f70d48002002801a0dd9d6e1f1816a18280d203d8baa202814223c8366175823d03dc622087867250740ef80299c1038c8aa07940d760181ee5f94047260804502cc652029dd6206e40472639d31006c01a011810623d815a00286e21498055028c0b20ec408f11f8001011c046006857a021c1622d680aa6644047006977215e401b00680460619772006404705680aa23d8049006c0a20218492011815a01289b22728352006808e29f86320298a262e7862a08883220b2847a0f889a20d58b3e0ae94a5029c08e056804a01189b227288f60d480aa13340a3011815a01289b227288f60d49ca602a84ce023c046073801a014e00a0a54047056801a011812a02281aa0d5806e02186b1011c01a056804605880520218592020c06602a9ca1014c01a0568046015833e23d9a9600083c207e847e05240470cb9c9e2c6838e56f804620940230b38309006c12606b81760088066006805223d80aa000a2c216387f60d58a4a480827a1484023056810d006c0522ba815a6ba97726ae8b22006806e00d8356038802101bc0b60b28605014c15a012c13a2094047021843500ccb1e2d940271cb81a221e401b00280860588016006806e0298e31008c1a654c80d5006c00a005841a058808600c80460098b3a00690e602c401b0218162005804600c80260e8804a0e9800a020801a0f8802203d404b00184ad006c00a005808205880462ac808600c80260e8801a2cd83a62ce8aba26880520cf804a01081460b480ed014c052012c29e20c401b021890623e805200640272ae800a02080864fb8e3225c808e0098b3e01282aa0c8402710680262ae8082028402723d8025028c1f614b404b0b48972002841a02080862cf832a0c8a082124881623d822602a87aa05b404700280161068162020808600c80464fb8e3201280a220c80220b582d204488fa0238a060b14113268832a13a942282081ae53440a30218016058804638c800a02080320288902045833e0448496025811d044c086005816238c93ee002841a020867a04d9ac68208111045c086005816238c93ee002841a02088161079b26820848a044c3da13a91d1028c5fa0b7835254c85866fc404b020804a15a8cd612a85f9012c08212b88320b58e4617e835254c83967e040470028016106808202180320d785fa0118996335a29a57590e60284047021800a005804602080320d785fa240841a020820e14b846202a8c02006833e3249fee3c993da2488f59011c98e001820e15884ad005c1620028082021803200581727ff9ac682088fa15784b6011804a0d785fa04489920d788fa6cb950a29f80060c985f612b855631a86160c18141044c6b63188c561ca892a20c9c5612b404b12d855e021803264485126ba851601285fa09c83ee04489a207d8c567fb8559044d91226782be20c81160c74047005800a02081726b188fa7ff81620218aba2c999121448c02538841202a8db687981127fb804620c41735dc800a0208b6612d847a15783960218492005816200280822c98512300841202a8db60448a6205c40bb2618906240804217e83a602e851211b8411005c1620028082021801601e806e0298112104851105cc67a0fb846e078820219b883105bc14214b4137168852d044c00a0218056))) (q (q (ReplayFast.packedGroup 6 0x6a8ffe00e802d009c2ce011920a05481462e8905a0094047006815205183560d08ba23f9802701080262f4403b058977200788b601d997500ac1a283f4023004801b008801e05f804600682fa19f964a0ae831a00a8bea05d9ede172887200e4047007817e22e8a46115806626e9a4a3d18f2a024403b06a8bea218816a00e800302d801e22e8a46019805669280023d2808e3df8b42311403b0078a466f78f4a3df8fc2019402b007817e22e8a463c08f3e00a401b0078d9a034817e29188ba006810a048401b00780d205f88ba2918d9a060801a16282a2034817e00e85ca011808a02d8a7a001834e883804a22f86922858a2a28d94ce26885fe13b853d012c01e034817e22e8a46097404700780d205f803a1728a466f78f3e6dc9e1272b88be115804600780d205f8a466f78f3e6dca0da01940472f9830900ec01e29187b24f2403301d80c9006c01a0b08355006c01e05f88ba26f9f963cf9b7200c88be00e801a68e85c900cde12034401b2f98019007c04a0298056000801e0148032197807201381aa01b803202180462a1806a2b8404f01c8032021801e01480465078a320168a86013806b3d18f2a019805f2698091016c07200c80860078052034860e011805e01580026fa8326174806603f89ba31b965100cc0720078052011805e01580020cd80d201e861201880967848fd63d380325078a3228d804e0168285013c0462a1806a2b89bde222809900cc05e00382a205d819a06a804e00c942a0848a85018c3360ab401f0d08045003c00e0a8801d015cd2a001c0822d08056000800601980aa018804a05f8bba29588ba6929ae268f93fe3d2845631f8cc63df83260be98621618bea5928355015c0560204063000847e22b40070208aee31b977273e8b6605880b223e9dee2c98006149807e01880aa1444083020816102cc00205880660298b5633b8bba2309c99029c012012409b19d806d004c34601188c201980124eb809a4a9862e6e18161026c01205a81ba30093ae019804623080d259d84be3f28fce0c99b623ca91b60009bea10899820268be67f340938b48161004c01202480a60264093034801201188c206e868202c92fa02f809218384b902cc01201980462308cde19e8502305809a05a80ba00080aa16780d1004c04623092a606e816a0348612004867e02c84ba17481bd004d2a606e816a03486120a88a7e01980460598002030809a00480b6022816270f80d62d5820a63196d255640c301992fa4a981ba05a80d218482a201188c205a8162035947e66099525c198ca02d8dbe0ee40bf06e806601188c27588682026816a02e92fa183995102ecf2616180ae2fa81620c99c324e540b30558099028dbea0c9401300480cd027c01282c409b004822d025c0124df408f004843d021c0124bb407f00480f101ec0124a64073004854501bc012225406b0048841017c0124104057004879d014c012466404f0049369012c0122154047004937100ecd0e034401b006845500dc9ba02f82ca09288b20588f462d79cba6f393fd00bc02e0d5402728c802500cc446586806500bc012068819602282ca02d806e00d810201e812e4f0402b2a289ba019401b72b80d1005d18257091b1004c016006801200b817e23480aa660401700480aa0d9808e004c8f617188f600b801610680322988362004866200a881e300829100ac8f600b80161068362004803a1aa8b2a2cc8032198804a0538ae6026802a14184e61508072058403b00c88f6298801200b87be011827d005c36200480162c6803a6c486a900ec8f6298836200b855a1798255005c03200b88f60048ae6298801a005881e06787ba88e9772013801213188f600b87d251c98763b0996900cc03a00488f62b9803288e8aae0fe403b00b88f6012814e2988012180855a026830100cc03200b88f6012814e298836200e86022bd825500edb2a00cc8f62988362004802e106803200e86aa1ef81f2011c09a207403323d802e106801a01180325398065011c02e23d8a62004801a1ee8c0a20782423008ac900ccb2e2ca802e23d804a006814e0048ae60d8804e06e970605a80b61d2402f0158096204880e0028032000802e02a807e01a402f015801a058804600c805202c8a7e025865202d8812057800a01783de266899625f943238ca23a00b405f0068052194816200c805d014c03217b9772021403300c85ee5dc8052058803217b8b5a3009991014c03217b801201588121458162057801a08c977232580a2027864a06e819207940330048006006805605880462048516025880e057814e19480b6030809e17190524269b120289b2a52a80320148d1217a8de619b860a79d81e259396d207683be06280b9030c1ba35c80d902ed6a20989871025c16a00640470118096027977201180960278012001801a015816a2048516057880e05380b612085c66c480a26ca80322c9a23a0c5851202e8d4e19b89a1027c0120dc801a015816a2048516) (ReplayFast.packedGroup 4 0x9c2a2008802606a9df65078ba228c805a008806600d81fe054805a00881625dc9dba0f48bea00a8041009c09e00e401b001800e48280b23d1801a4818a5e2748026019401b02c8f4672e805a058807602e895a1478065003c022007806e006800e48280660019bea4818ae23d18f2a161805e47b400f0018022007806e0b280b60a885868b38446019852a058826e0378b561709c3e015800e41690220169ae1003c00e01040570b2839a0669f4d006c0060c9804a0d98c0200680ae12b401f1598001006c3660198c0200680560169a4a3d18f2a0079206321a1f6058401f015805a6928f563b5802201885c20e28011006c422008920a4e580621708c860e280aa4be40170068016007403700d801d02fcbc600640bb227801d02cc24a00740ab5948019029dc2a007409b5ce801d00fc03e0074097223801d023ddb6007408b511801d021d5a600740833ea801d01fdf96007407b59d801901cc6ce007406b1ec801d016ca46007405722e801d014c33a006404f0d08019012c5d20064047187801900bc61a00640131a98019000c01a0048001009c01e22da215000c03a00b867628c8002089941e00940030b3920a00b824e2fa808a000835500bc2ce)) (q (ReplayFast.packedGroup 3 0x282ce0089176469809a016800e007919e006918200580120199a4a3cf8f02021817662f40130028022003801e006958a469919e460809a4628066011803e01a805a29a9a4a3cf8f563a48f023b5808e004895e255854a16d80d1006c00a469805a02680660de9a4a3d18f2a0068092462401b00282ce45d80220cd400f019800a46980b23d28f7e3d18f2a26d82ce45d813272a918a00391b25928bea029400f00291a602c8f3e6dc807a034400b0b380d2008800e00680260029386019808a02593ae17092a5002c026000800a001806604c977265b844e01c804a0289395) (ReplayFast.packedGroup 2 0x1980be05e80d200398f60584003003804e0348012001802200093ae058802e0cd92a66e18065001c00e014800a20c8162001800a003800201984c234483562d580167624003222800201b40172fa8c463dd8f863de8f023d38ef23ca807e33e895a00c80820079385004c00a0d5400f))))) (ReplayFast.packedGroup 0 0xa0018002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  intro h14 h16 h22 h24 h56 h64 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29239 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zp true [13,14] [32] 0 0 (by decide)) u14 14) u78 78),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z1094 u93 93),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1981,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1981,Z1981⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u92 Z1336 92),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [31,35,61] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),(zp false [30,39,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1781,(R (R (zp false [23,33] [46] 0 1 (by decide)) u24 24) u88 88),Z1781,Z1781⟩,bk113.1.2.2.1.2.2,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1148,Z1148⟩,⟨Z2015,(zp false [9,29,51] [] 0 0 (by decide)),Z2015,Z2015⟩,(R (R u56 (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(zp true [7,14,62] [] 0 0 (by decide)),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1381 u28 28),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2206,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),Z2206,Z2206⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1586,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1853,(zp false [24,39] [40] 1 0 (by decide)),Z1853,Z1853⟩,(m.sepC 51 (by decide)),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1194,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1194,Z1194⟩,⟨Z2047,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2047,Z2047⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z320,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1440 92),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.1.2.2,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1618,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1618,Z1618⟩,(R u109 bk107.2.2.1.1.2.1 109),(zb 25 1 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z1879,Z1879⟩,bk113.2.2.1.2.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z158,Z158⟩,⟨(R Z1306 u93 93),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2065 56),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z344,(zp true [11,31,41] [] 0 0 (by decide)),Z344,Z344⟩,⟨Z1489,(zp true [26,41,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,39,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z565,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z565,Z565⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [17,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.1.1.2.2.2.2,(m.conC 5 (by decide))⟩,⟨⟨Z993,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 1 [52,61,37] (by decide)),(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u22 22) u78 78),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1129,(zp true [14,25,41] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1985,(zp false [9,17,24] [] 0 0 (by decide)),Z1985,Z1985⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1343,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1343,Z1343⟩,⟨Z2176,(zp false [20,30,51] [] 0 0 (by decide)),Z2176,Z2176⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z386,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z386,Z386⟩,⟨Z1574,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1574,Z1574⟩,⟨bk109.2.1.1.1.1,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 5 0 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1164,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z1164,Z1164⟩,⟨Z2021,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z2021,Z2021⟩,bk49.2.2.2.1.1⟩,⟨⟨Z285,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z285,Z285⟩,⟨(R u92 Z1387 92),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨Z474,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z474,Z474⟩,⟨Z1590,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1590,Z1590⟩,bk45.2.1.2.2.2.1,(zb 17 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1863,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1863,Z1863⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [21,28] [32] 0 1 (by decide)) u22 22) u93 93),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1198 u88 88),(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2051,(zp false [17,29,51] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨Z329,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨bk107.2.1.1.1.2.1,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1622 u93 93),(zp false [9,51] [40] 1 0 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,bk49.1.1.2.2.2.2,(zb 26 0 (by decide))⟩,⟨⟨Z941,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z941,Z941⟩,⟨Z1883,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1883,Z1883⟩,bk113.2.2.2.1.1,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z172,(zp true [37,41] [16] 1 0 (by decide)),Z172,Z172⟩,⟨Z1314,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1314,Z1314⟩,⟨(R u56 Z2069 56),(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),(R u56 Z2069 56),(R u56 Z2069 56)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z348,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z348,Z348⟩,⟨Z1520,(zp true [26,61,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk107.2.1.2.1.1,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1754,(R (R (zp false [18,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1754,Z1754⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 31 4 (by decide))⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1943,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z1943,Z1943⟩,(zu 53 1 [49,61,21] (by decide)),(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1139,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1139,Z1139⟩,⟨Z1991,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z1991,Z1991⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1347 92),(R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2196,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),Z2196,Z2196⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R Z402 u88 88),(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1578,(zp true [35,38,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.2.1.2.1.2.1,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1185,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1185,Z1185⟩,⟨Z2032,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2032,Z2032⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z294 u78 78),(zp true [7,35,37] [] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1391 92),(zp true [25,26,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨Z488,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z488,Z488⟩,⟨Z1604,(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1604,Z1604⟩,bk109.2.1.2.1.2,(zb 19 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1869,(zp false [29,57] [46] 0 1 (by decide)),Z1869,Z1869⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124),(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [22,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1267,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1267,Z1267⟩,⟨Z2056,(zp false [17,33,39] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z333,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2241 107),(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u16 Z1628 16),(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,bk113.1.1.1.2.2.2,(zb 26 5 (by decide))⟩,⟨⟨Z980,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z980,Z980⟩,⟨Z1887,(zp false [3,17,24] [] 0 0 (by decide)),Z1887,Z1887⟩,bk113.2.1.2.2.2.1,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨Z180,(zp true [37,62] [32] 0 1 (by decide)),Z180,Z180⟩,⟨Z1324,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1324,Z1324⟩,⟨Z2088,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),Z2088,Z2088⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z352,(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z352,Z352⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨bk45.1.2.2.2.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1770,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1770,Z1770⟩,bk49.1.2.2.2.2.1,(zb 33 4 (by decide))⟩,⟨⟨(R Z1064 u22 22),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1965,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1965,Z1965⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1143 u88 88),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1995,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1995,Z1995⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨Z247,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z247,Z247⟩,⟨Z1353,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨Z2202,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(zu 61 0 [57,45,29] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1582,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1582,Z1582⟩,⟨bk109.1.2.1.1.2,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨bk107.1.2.1.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk113.2.1.1.1.2.2,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1189,(zp true [14,37,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z2041,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2041,Z2041⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R Z299 u78 78),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1395 92),(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.2.1.2,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z500,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z500,Z500⟩,⟨Z1608,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z1608,Z1608⟩,(R u45 bk43.2.2.1.2.1.1 45),(zb 20 1 (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1875,(zp false [30,57] [46] 0 1 (by decide)),Z1875,Z1875⟩,(R (R (R (zl 51 1 [50,55,59,35,19] (by decide)) u84 84) u120 120) u124 124),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [31,35] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1301 u93 93),(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2060,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨Z340,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨Z1471,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [24,29,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1664 92),(zp false [17,29] [40] 1 0 (by decide)),(R u92 Z1664 92),(R u92 Z1664 92)⟩,bk113.1.1.2.2.1,(zb 29 0 (by decide))⟩,⟨⟨(R Z985 u84 84),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u56 (zu 53 0 [55,49,61] (by decide)) 56),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1328 u28 28),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2101 u112 112) u120 120),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z357,(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z357,Z357⟩,⟨Z1558,(zp true [31,35,37] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1775,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1775,Z1775⟩,bk113.1.2.1.2.2.2,(zb 35 4 (by decide))⟩,⟨⟨Z1072,(zp true [14,22,26] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1973,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z1973,Z1973⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56),(zp true [11,37] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1126,(zp true [14,22,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1982,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1982,Z1982⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1337 92),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z366,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z366,Z366⟩,⟨(R (R Z1570 u78 78) u93 93),(zp true [31,35,62] [] 0 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z761,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z761,Z761⟩,⟨Z1782,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z1782,Z1782⟩,bk113.2.1.1.1.1,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1159,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1159,Z1159⟩,⟨Z2017,(zp false [9,29,57] [] 0 0 (by decide)),Z2017,Z2017⟩,(R (R u56 (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨Z276,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z276,Z276⟩,⟨(R Z1382 u28 28),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1587,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1587,Z1587⟩,bk45.2.2.1.1.1,(zb 14 4 (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1858,(zp false [24,53] [40] 1 0 (by decide)),Z1858,Z1858⟩,(R u56 (zu 51 0 [50,55,59] (by decide)) 56),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [21,22] [16] 1 0 (by decide)) u22 22),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1195 u88 88),(zp true [14,41,61] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(zp false [17,24,29] [] 0 0 (by decide)),Z2048,Z2048⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨Z321,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1442 92),(zp true [25,41,61] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1619 u93 93),(zp false [9,24] [40] 1 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u16 (zu 47 0 [45,39,15] (by decide)) 16),(zb 25 2 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1880,(zp false [53,57] [40] 1 0 (by decide)),Z1880,Z1880⟩,bk113.2.2.1.1.2.2,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z160,Z160⟩,⟨Z1307,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1307,Z1307⟩,⟨(R u56 Z2066 56),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u56 Z2066 56),(R u56 Z2066 56)⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z345,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z345,Z345⟩,⟨Z1490,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 62 1 [60,58,54] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [17,57] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk113.1.1.2.2.2.1,(zb 31 0 (by decide))⟩,⟨⟨Z999,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zu 53 1 [52,61,21] (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1130,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨Z1988,(zp false [9,17,29] [] 0 0 (by decide)),Z1988,Z1988⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1344 92),(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2177,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z392,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z392,Z392⟩,⟨Z1575,(zp true [31,41,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.2.1.2,(zp false [33,39,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,bk49.2.1.1.1.2.1,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1166,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1166,Z1166⟩,⟨Z2026,(zp false [9,51,57] [] 0 0 (by decide)),Z2026,Z2026⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z286,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z286,Z286⟩,⟨(R u92 Z1388 92),(zp true [25,26,41] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.2.1.2.1,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z475,(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z475,Z475⟩,⟨Z1591,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1591,Z1591⟩,bk45.2.1.2.1.2.1,(zb 17 4 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1864,(zp false [29,30] [40] 0 0 (by decide)),Z1864,Z1864⟩,(R u56 (zu 51 0 [55,59,19] (by decide)) 56),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u124 124),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1199 u88 88),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2052 56),(zp false [17,29,57] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨Z330,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1623,(zp false [9,53] [40] 1 0 (by decide)),Z1623,Z1623⟩,(R u49 (zl 48 0 [49,50,52,56,32,16] (by decide)) 49),(zb 26 1 (by decide))⟩,⟨⟨Z945,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z945,Z945⟩,⟨Z1884,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1884,Z1884⟩,bk113.2.2.1.2.2.2,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z174,(zp true [37,41] [32] 0 1 (by decide)),Z174,Z174⟩,⟨Z1315,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u112 112),Z1315,Z1315⟩,⟨Z2076,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2076,Z2076⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z349,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z349,Z349⟩,⟨Z1523,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1523,Z1523⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u92 Z605 92),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1755,Z1755⟩,bk49.1.2.1.2.1,(zb 31 5 (by decide))⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1949,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1949,Z1949⟩,(zu 53 1 [49,37,21] (by decide)),(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1140,(zp true [14,26,31] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨Z1992,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1992,Z1992⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1348 92),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2197,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),Z2197,Z2197⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1579,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 6 1 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.1.2.1.1,(zb 42 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1186,(zp true [14,37,38] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2034,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2034,Z2034⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R Z295 u78 78),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1392 92),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2225 43),(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z489,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z489,Z489⟩,⟨Z1605,(zp false [5,24] [40] 1 0 (by decide)),Z1605,Z1605⟩,(R (R (zl 45 1 [47,41,37,61,13] (by decide)) u78 78) u112 112),(zb 19 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1870,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1870,Z1870⟩,(R (R (R (zl 51 1 [50,49,55,59,19] (by decide)) u84 84) u120 120) u124 124),(zb 53 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1279,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1279,Z1279⟩,⟨(R u56 Z2057 56),(zp false [17,39,53] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z334,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z334,Z334⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨bk43.2.1.2.1.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,bk113.1.1.1.1.2.2,(zb 28 0 (by decide))⟩,⟨⟨Z981,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z981,Z981⟩,⟨Z1888,(zp false [3,17,29] [] 0 0 (by decide)),Z1888,Z1888⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z182,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z182,Z182⟩,⟨Z1325,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1325,Z1325⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z353,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨(R Z1541 u22 22),(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112) u124 124),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨bk45.2.1.1.1.1,(zp false [29,39,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨Z1771,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),Z1771,Z1771⟩,bk49.1.2.1.1.2.2,(zb 33 5 (by decide))⟩,⟨⟨(R Z1065 u22 22),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1967,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1967,Z1967⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120),(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1144 u88 88),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,(zp false [9,24,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(zp true [22,26,62] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨Z2203,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,(zu 61 0 [53,45,29] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1583,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1583,Z1583⟩,⟨bk109.2.1.2.1.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1833,(zp false [24,29] [46] 0 1 (by decide)),Z1833,Z1833⟩,bk113.2.1.1.2.2.2,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1190,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨Z2043,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2043,Z2043⟩,(zu 57 0 [56,59,25] (by decide))⟩,⟨⟨Z300,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z300,Z300⟩,⟨Z1397,(zp true [25,31,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z501,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z501,Z501⟩,⟨Z1615,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1615,Z1615⟩,(R u45 bk43.2.2.1.1.2.1 45),(zb 24 0 (by decide))⟩,⟨⟨Z926,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z926,Z926⟩,⟨Z1876,(zp false [33,57] [40] 1 0 (by decide)),Z1876,Z1876⟩,(R (R (R (zl 51 1 [49,55,59,35,19] (by decide)) u84 84) u120 120) u124 124),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1302 u93 93),(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u56 Z2061 56),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨Z341,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z341,Z341⟩,⟨Z1472,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),Z1472,Z1472⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1675 u80 80) u88 88),(zp false [17,29] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,bk113.1.1.2.1.2.1,(zb 29 2 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,(R u56 (zu 53 0 [55,49,37] (by decide)) 56),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1330 u28 28),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1560,(zp true [31,35,41] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1778,(R (R (zp false [23,30] [40] 1 0 (by decide)) u24 24) u88 88),Z1778,Z1778⟩,bk113.1.2.1.2.2.1,(zb 37 0 (by decide))⟩,⟨⟨(R Z1089 u93 93),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1976,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z1976,Z1976⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1127,(zp true [14,25,37] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1983,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z1983,Z1983⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1340,(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),Z1340,Z1340⟩,⟨Z2155,(zp false [20,29,51] [] 0 0 (by decide)),Z2155,Z2155⟩,bk45.2.2.2.1.1⟩,⟨⟨Z380,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z380,Z380⟩,⟨Z1572,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z764,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z764,Z764⟩,⟨Z1784,(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,bk113.1.2.2.2.2.2,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1161,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1161,Z1161⟩,⟨Z2018,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2018,Z2018⟩,(R (R u56 (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) 56) u64 64)⟩,⟨⟨Z277,(zp true [7,31,35] [] 0 0 (by decide)),Z277,Z277⟩,⟨(R Z1383 u28 28),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨Z455,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z455,Z455⟩,⟨Z1588,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1588,Z1588⟩,bk45.2.2.1.1.2.2,(zb 14 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1861,(zp false [24,57] [46] 0 1 (by decide)),Z1861,Z1861⟩,(R u56 (zu 51 0 [49,55,59] (by decide)) 56),(zb 47 3 (by decide))⟩⟩,⟨⟨⟨Z87,(R (zp true [21,25] [32] 0 1 (by decide)) u22 22),Z87,Z87⟩,⟨(R Z1196 u88 88),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2049,(zp false [17,24,57] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 57 0 [61,49,41] (by decide))⟩,⟨⟨Z324,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z324,Z324⟩,⟨(R u92 Z1445 92),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1620 u93 93),(zp false [9,29] [40] 1 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R (zl 47 0 [46,45,43,39,63] (by decide)) u64 64),(zb 25 4 (by decide))⟩,⟨⟨Z934,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z934,Z934⟩,⟨Z1881,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),Z1881,Z1881⟩,bk113.2.2.1.1.2.1,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [35,62] [32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1312,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z1312,Z1312⟩,⟨Z2067,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2067,Z2067⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z346,(zp true [11,31,61] [] 0 0 (by decide)),Z346,Z346⟩,⟨Z1492,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1492,Z1492⟩,⟨bk43.2.2.1.1.1,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1731,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1731,Z1731⟩,bk113.1.2.1.1.2.2,(zb 31 1 (by decide))⟩,⟨⟨Z1005,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1005,Z1005⟩,⟨bk109.1.2.1.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,(zu 53 1 [52,37,21] (by decide)),(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1131,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1131,Z1131⟩,⟨Z1989,(zp false [9,17,51] [] 0 0 (by decide)),Z1989,Z1989⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u92 Z1345 92),(R (R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93) u124 124),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2178,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),Z2178,Z2178⟩,bk109.2.2.2.1.1⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1576,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1576,Z1576⟩,⟨bk109.2.1.1.2.2.2,(zp false [33,39,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp false [23,54] [40] 1 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,bk113.2.1.2.1.2.2,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1167,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1167,Z1167⟩,⟨Z2028,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2028,Z2028⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z289,(zp true [7,31,61] [] 0 0 (by decide)),Z289,Z289⟩,⟨(R u92 Z1389 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1592,(zp false [5,9] [40] 1 0 (by decide)),Z1592,Z1592⟩,bk109.2.1.2.2.1,(zb 17 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1866,(zp false [29,33] [40] 1 0 (by decide)),Z1866,Z1866⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u124 124),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1254,(zp true [14,61,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2054,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2054,Z2054⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z331,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z331,Z331⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.1.2.1.2.2.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1624 u93 93),(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),(R Z1624 u93 93),(R Z1624 u93 93)⟩,bk113.1.1.1.2.1,(zb 26 2 (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z959,Z959⟩,⟨Z1885,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1885,Z1885⟩,bk113.2.2.1.2.2.1,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z176,Z176⟩,⟨Z1316,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1316,Z1316⟩,⟨Z2079,(zp false [18,24,30] [] 0 0 (by decide)),Z2079,Z2079⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z350,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z350,Z350⟩,⟨Z1526,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1526,Z1526⟩,⟨(R (R Z2294 u112 112) u124 124),(zp false [29,30,51] [] 0 0 (by decide)),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1756,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),Z1756,Z1756⟩,bk49.1.2.2.1.2.2,(m.conC 11 (by decide))⟩,⟨⟨Z1042,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨Z1962,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z1962,Z1962⟩,(zu 53 1 [61,37,21] (by decide)),(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1141,(zp true [14,26,37] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1993,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1993,Z1993⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1349 92),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2199,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),Z2199,Z2199⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1580,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.2.1.1.2.2.1,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1187,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1187,Z1187⟩,⟨Z2035,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z297 u78 78),(zp true [7,37,38] [] 0 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1393 92),(zp true [25,31,35] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z495,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z495,Z495⟩,⟨Z1606,(zp false [5,29] [40] 1 0 (by decide)),Z1606,Z1606⟩,(R u45 bk43.2.2.1.2.1.2 45),(zb 19 5 (by decide))⟩,⟨⟨Z883,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1873,(zp false [30,54] [46] 0 1 (by decide)),Z1873,Z1873⟩,(R (R (zl 51 1 [50,49,55,35,19] (by decide)) u84 84) u120 120),(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1283,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1283,Z1283⟩,⟨Z2058,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2058,Z2058⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z335,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z335,Z335⟩,⟨Z1467,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1467,Z1467⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,29,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1652 92),(zp false [17,24] [40] 1 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,bk113.1.1.1.1.2.1,(zb 28 1 (by decide))⟩,⟨⟨(R Z983 u84 84),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1889,(zp false [3,17,57] [] 0 0 (by decide)),Z1889,Z1889⟩,(m.sepC 53 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z185,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z185,Z185⟩,⟨Z1326,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨(R (R Z2099 u112 112) u120 120),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z354,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z354,Z354⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1772,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1772,Z1772⟩,bk113.1.2.2.1.1,(zb 35 2 (by decide))⟩,⟨⟨(R Z1067 u22 22),(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1969,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z1969,Z1969⟩,(m.sepC 54 (by decide)),(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1145 u88 88),(zp true [14,26,61] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,(zp false [9,24,57] [] 0 0 (by decide)),Z2003,Z2003⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1360,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1360,Z1360⟩,⟨Z2204,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1584,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 14 0 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1837,(zp false [24,30] [40] 0 0 (by decide)),Z1837,Z1837⟩,bk113.2.1.1.1.2.1,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1191,(zp true [14,38,61] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z2044,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2044,Z2044⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z308,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z308,Z308⟩,⟨Z1404,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1404,Z1404⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨Z505,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u124 124),Z505,Z505⟩,⟨Z1616,(zp false [9,17] [40] 1 0 (by decide)),Z1616,Z1616⟩,(R u109 bk107.2.2.1.1.2.2 109),(zb 24 2 (by decide))⟩,⟨⟨Z928,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z928,Z928⟩,⟨Z1877,(zp false [39,57] [40] 1 0 (by decide)),Z1877,Z1877⟩,bk49.2.1.2.2.2.2,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [35,38] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1304,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1304,Z1304⟩,⟨(R u56 Z2063 56),(zp false [18,20,30] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z342,(zp true [11,31,35] [] 0 0 (by decide)),Z342,Z342⟩,⟨Z1473,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),Z1473,Z1473⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,30,54] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [17,39] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,bk113.1.1.2.1.1,(zb 29 3 (by decide))⟩,⟨⟨Z988,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u56 (zu 53 0 [55,61,37] (by decide)) 56),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u92 Z1334 92),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z360,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z360,Z360⟩,⟨Z1563,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1563,Z1563⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R (R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u120 120) u124 124)⟩,⟨⟨Z724,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z724,Z724⟩,⟨Z1779,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1779,Z1779⟩,bk113.1.2.2.2.2.1,(zb 37 1 (by decide))⟩,⟨⟨(R Z1090 u93 93),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1979,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1979,Z1979⟩,(zu 54 0 [62,38,22] (by decide)),(R (R (zp true [13,14] [16] 0 0 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1128,(zp true [14,25,38] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1984,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1984,Z1984⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1342,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u124 124),Z1342,Z1342⟩,⟨Z2175,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),Z2175,Z2175⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z383,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z383,Z383⟩,⟨Z1573,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨bk109.1.2.2.2.1,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.1.2.1.2.1,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1162,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1162,Z1162⟩,⟨Z2020,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2020,Z2020⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z283,(zp true [7,31,37] [] 0 0 (by decide)),Z283,Z283⟩,⟨(R Z1385 u28 28),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.1.1.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨Z459,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z459,Z459⟩,⟨Z1589,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1589,Z1589⟩,bk45.2.1.2.2.1,(zb 17 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1862,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1862,Z1862⟩,(R u56 (zu 51 0 [49,55,19] (by decide)) 56),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u93 93),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1197 u88 88),(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2050,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2050,Z2050⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z328,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z328,Z328⟩,⟨(R u92 Z1451 92),(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z512,Z512⟩,⟨(R Z1621 u93 93),(zp false [9,33] [40] 1 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,bk49.1.1.1.2.1,(zb 25 5 (by decide))⟩,⟨⟨Z936,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z936,Z936⟩,⟨Z1882,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1882,Z1882⟩,bk113.2.2.1.1.1,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨Z162,(zp true [37,38] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1313,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1313,Z1313⟩,⟨(R u56 Z2068 56),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z347,(zp true [11,31,62] [] 0 0 (by decide)),Z347,Z347⟩,⟨Z1519,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1742,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1742,Z1742⟩,bk113.1.2.1.1.2.1,(zb 31 2 (by decide))⟩,⟨⟨(R Z1012 u24 24),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1939,(zp false [3,29,57] [] 0 0 (by decide)),Z1939,Z1939⟩,(zu 53 1 [49,61,37] (by decide)),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1138,(zp true [14,25,61] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z1990,(zp false [9,17,57] [] 0 0 (by decide)),Z1990,Z1990⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1346 92),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2195,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),Z2195,Z2195⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R Z401 u80 80),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1577,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨bk109.2.1.1.1.2,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 5 5 (by decide))⟩,⟨⟨Z776,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),Z776,Z776⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.2.1.2.2.1,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1168,(zp true [14,31,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2029,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2029,Z2029⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z292,(zp true [7,31,62] [] 0 0 (by decide)),Z292,Z292⟩,⟨(R u92 Z1390 92),(zp true [25,26,61] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.1.2.1.2.2.1,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R Z484 u14 14),(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1603,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1603,Z1603⟩,bk109.2.1.2.2.2.1,(zb 18 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1867,(zp false [29,51] [40] 1 0 (by decide)),Z1867,Z1867⟩,(zu 51 0 [59,35,19] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [21,62] [16] 1 0 (by decide)) u22 22),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1255,(R (R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u84 84) u124 124),Z1255,Z1255⟩,⟨(R u56 Z2055 56),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨Z332,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (zp true [26,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.2.1.1.2.1.2,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1625,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1625,Z1625⟩,bk113.1.1.1.2.2.1,(zb 26 4 (by decide))⟩,⟨⟨Z979,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z979,Z979⟩,⟨Z1886,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1886,Z1886⟩,bk113.2.1.2.2.2.2,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨Z178,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z178,Z178⟩,⟨Z1317,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1317,Z1317⟩,⟨Z2082,(zp false [18,24,51] [] 0 0 (by decide)),Z2082,Z2082⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z351,(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z351,Z351⟩,⟨Z1532,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1532,Z1532⟩,⟨bk45.1.2.2.2.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1768,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,bk49.1.2.2.1.2.1,(zb 33 2 (by decide))⟩,⟨⟨(R Z1063 u22 22),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1964,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120),(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1142 u88 88),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z1994,Z1994⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨Z244,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z244,Z244⟩,⟨Z1352,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1352,Z1352⟩,⟨Z2201,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2201,Z2201⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1581,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨bk109.1.2.1.2.1,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.2.1.1.2.1,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1188,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z2038,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2038,Z2038⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z298 u78 78),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1394 92),(zp true [25,31,41] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z499,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z499,Z499⟩,⟨Z1607,(zp false [5,57] [40] 1 0 (by decide)),Z1607,Z1607⟩,(R u45 bk43.2.2.1.1.2.2 45),(zb 20 0 (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1874,(zp false [30,57] [40] 1 0 (by decide)),Z1874,Z1874⟩,(R (R (zl 51 1 [50,49,59,35,19] (by decide)) u84 84) u124 124),(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1296,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1296,Z1296⟩,⟨(R u56 Z2059 56),(zp false [17,51,57] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨Z336,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨Z1468,(zp true [26,31,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1658 92),(zp false [17,24] [46] 0 1 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,bk113.1.1.2.1.2.2,(zb 28 4 (by decide))⟩,⟨⟨(R Z984 u84 84),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1890,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(zp true [41,62] [32] 0 1 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1327,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1327,Z1327⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [18,30,51] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1556,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1556,Z1556⟩,⟨bk45.1.2.2.1.1,(zp false [29,51,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120) u124 124)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1774,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1774,Z1774⟩,bk113.1.2.2.1.2.1,(zb 35 3 (by decide))⟩,⟨⟨Z1071,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1071,Z1071⟩,⟨Z1970,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z1970,Z1970⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56),(R (zp true [11,21] [16] 1 0 (by decide)) u22 22)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z1147 u88 88),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2009,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2009,Z2009⟩,(R (R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56) u64 64)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1371,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z1371,Z1371⟩,⟨Z2205,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1585,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1585,Z1585⟩,⟨Z2329,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zb 14 1 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1849,(zp false [24,33] [40] 1 0 (by decide)),Z1849,Z1849⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1193,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1193,Z1193⟩,⟨Z2046,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2046,Z2046⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨Z310,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z310,Z310⟩,⟨Z1412,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1617,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1617,Z1617⟩,(R u109 bk107.2.2.1.2.1.1 109),(zb 24 4 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1878,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z1878,Z1878⟩,bk49.2.2.1.2.1,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [35,41] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R Z1305 u93 93),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2064,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z2064,Z2064⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z343,(zp true [11,31,37] [] 0 0 (by decide)),Z343,Z343⟩,⟨Z1477,(zp true [26,41,61] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [17,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.1.2.1.1.1,(zb 29 4 (by decide))⟩,⟨⟨Z992,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u92 Z1335 92),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u93 93),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120) u124 124)⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1780,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1780,Z1780⟩,bk113.1.2.2.2.1,(zb 37 3 (by decide))⟩,⟨⟨(R Z1093 u93 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1980,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1980,Z1980⟩,(zl 54 0 [52,50,62,38,22] (by decide)),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
