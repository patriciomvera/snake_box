import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s39090 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 68727329366077) (lf 8560136017098110894116) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 14228676692) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7121298999747529801888) (lf 9150449838557864919070) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 843877) (lf 6124949611188743929864) (lf 843877) (lf 843877))) (node (node (lf 756688309476966532) (lf 3440927) (lf 114361557975096) (lf 756688309476966532)) (node (lf 24741897609229) (lf 774702701744455704) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 113261241024556) (lf 5302231115) (lf 5302231115)) (node (lf 108807751456828358694338600) (lf 8781289767206029213708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219401) (lf 3490133) (lf 5436219401) (lf 5436219401)) (node (lf 401449) (lf 9371900836136794882072) (lf 401449) (lf 401449)) (node (lf 131955422773448) (lf 139652204838996) (lf 131955422773448) (lf 131955422773448)) (node (lf 1135039063399415980) (lf 129751768203276) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7969822190145161576584) (lf 3539327) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136902151184537) (lf 954873077803057180) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101272217) (lf 9150593983432754987092) (lf 15101272217) (lf 15101272217)) (node (lf 68727597867093) (lf 792724804620124198) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1089541) (lf 14093884496544902398014) (lf 8560226090190170095654) (lf 1089541)) (node (lf 57728185999399) (lf 17046683683) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 9371900839435329765406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 765699906710355976) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3309867) (lf 127556100358206) (lf 13624254603)) (node (lf 97318390292621) (lf 711652309108768792) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 1135001672419475500) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 936836692819181580) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182728842672787832836) (lf 3309923) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 927828389891653660) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206549) (lf 9150485886046581620800) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203907735759) (lf 101164599672846) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10478164980977407000588) (lf 107212987154460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004373065187482) (lf 1117005965339246620) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1810635) (lf 9372081028500401651824) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980628) (lf 936845490254381104) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 129753781469226) (lf 11074183301)) (node (lf 101716705222823) (lf 109964249628744) (lf 101716705222823) (lf 101716705222823)) (node (lf 1646665) (lf 136350717116456) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 8560036922513145774088) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136196747268) (lf 3440961) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488486540) (lf 94568200896536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532717199) (lf 109964048269376) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 6494019602851450667020) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080563207) (lf 3441009) (lf 2080563207) (lf 2080563207)) (node (lf 16577405107) (lf 1134999473395925020) (lf 16577405107) (lf 16577405107)) (node (lf 974871) (lf 9150666030031676768320) (lf 974871) (lf 974871)) (node (lf 13577312605488510992432) (lf 1044923084413141012) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 8191210140627843104910) (lf 138551552344092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 1144052852273938460) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 14161182740) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 12751994942) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 8707746005082144538672) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 1117009268907638868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035269) (lf 1134999473396219944) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8560145008904202862600) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3293515) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210703) (lf 136349643374616) (lf 4228210703) (lf 4228210703)) (node (lf 7583965263) (lf 13825065036) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630630988) (lf 7010591487311040937996) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330573028832560988168) (lf 3539321) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974287171734) (lf 14227767324) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510288981) (lf 1008919572671742028) (lf 6510288981) (lf 6510288981)) (node (lf 1085498367919587504) (lf 103364025614356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 417827) (lf 13087604776) (lf 417827) (lf 417827)) (node (lf 35738356260921) (lf 9150359766565317345310) (lf 35738356260921) (lf 35738356260921)) (node (lf 2089183) (lf 14161412144) (lf 2089183) (lf 2089183)) (node (lf 1121530463204868280) (lf 7674593222366639472676) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1335429) (lf 14020088513050138345532) (lf 104464611000356) (lf 1335429)) (node (lf 11342766215) (lf 15033983072) (lf 11342766215) (lf 11342766215)) (node (lf 869299194036617376) (lf 8265042151815214858270) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581))) (node (node (lf 900812294652502150) (lf 3178789) (lf 134152767569976) (lf 900812294652502150)) (node (lf 59926403964941) (lf 83567984214040) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 136350985551916) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 6936642381429482881036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1225023082331226120) (lf 3359067) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 925745) (lf 9371954879332323426328) (lf 925745) (lf 925745)) (node (lf 696403) (lf 139653010145376) (lf 696403) (lf 696403)) (node (lf 69826572574827) (lf 81373390077966) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1946378251) (lf 10200834072) (lf 1946378251) (lf 1946378251)) (node (lf 12819341467) (lf 1135017065582231580) (lf 12819341467) (lf 12819341467)) (node (lf 761931) (lf 9298239993616737894484) (lf 761931) (lf 761931)) (node (lf 13724918087124272316500) (lf 1098969579281874982) (lf 13724918087124272316500) (lf 13724918087124272316500)))) (node (node (node (lf 4630585349) (lf 140204310388927) (lf 8707655929791062081578) (lf 4630585349)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 954873085387358340) (lf 9298239963929923944478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852597349) (lf 1098966279136378888) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3506479) (lf 130855037943876) (lf 11476885643)) (node (lf 130304812884139) (lf 8855148807692109463576) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 9298086849239174463532) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 1098966279404814348) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117108257235077) (lf 3309929) (lf 117108257235077) (lf 117108257235077)) (node (lf 131953275011240) (lf 1116979577059786780) (lf 131953275011240) (lf 131953275011240)) (node (lf 9003002018649834406036) (lf 1080969471202000960) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788374734) (lf 107761669537806) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1302559) (lf 1335324) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1117009263874179100) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 950367282642059272) (lf 1826971) (lf 1826971)) (node (lf 8523800691) (lf 846777895753318456) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1006706695) (lf 3293449) (lf 8707691961886615994416) (lf 1006706695)) (node (lf 128105521160359) (lf 1144024269602144328) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 7822284270745919422504) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 6936768480020026228744) (lf 16443547813) (lf 16443547813))) (node (node (lf 11543879818) (lf 3547567) (lf 11543879818) (lf 11543879818)) (node (lf 4228259883) (lf 8264916047727113371672) (lf 4228259883) (lf 4228259883)) (node (lf 8781650092566125297806) (lf 123158187999296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 8707628891700623392780) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253527) (lf 3539313) (lf 1253527) (lf 1253527)) (node (lf 12416508055) (lf 94563100622876) (lf 12416508055) (lf 12416508055)) (node (lf 2023641) (lf 9372081002112122585152) (lf 2023641) (lf 2023641)) (node (lf 13577312604388730732592) (lf 90169885884436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 123705863954585) (lf 10603749406) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 7822176178857304195102) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 950356289404665892) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 1098986071956291652) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2751668233) (lf 3473689) (lf 127555160834096) (lf 2751668233)) (node (lf 8560118009301034107016) (lf 1080987068958376032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595131529) (lf 9371900844932887904296) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113260302033034) (lf 3490125) (lf 113260302033034) (lf 113260302033034)) (node (lf 7449600039) (lf 9150449835259330035736) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192781) (lf 16643981388) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824868412175078228012) (lf 8707709956493916209164) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349911) (lf 3391869) (lf 101715631349911) (lf 101715631349911)) (node (lf 66524816023593) (lf 16912449564) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 1080987063388209228) (lf 6510288969) (lf 6510288969)) (node (lf 1085497268139327664) (lf 107762072190996) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1466531) (lf 11544059948) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 109961766567966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 14161510460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833451) (lf 6789167521225479897124) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1335431) (lf 1139548161054703836) (lf 129753378816036) (lf 1335431)) (node (lf 1384489) (lf 16643981347) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 1134993975838081054) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 6493893499862860808200) (lf 1876131) (lf 1876131))) (node (node (lf 1812045835) (lf 3309861) (lf 114361826410556) (lf 1812045835)) (node (lf 33538393350157) (lf 1080947480969052184) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710733) (lf 7600959372857044434988) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 738678309214519308) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 9372062965723380514840) (lf 62126769446957) (lf 62126769446957)) (node (lf 1990867) (lf 138555109113976) (lf 1990867) (lf 1990867)) (node (lf 8523735147) (lf 792721504877281294) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671579283) (lf 878307490654584856) (lf 10671579283) (lf 10671579283)) (node (lf 12684976283) (lf 123151745384476) (lf 12684976283) (lf 12684976283)) (node (lf 1007699) (lf 9372081013107238862932) (lf 1007699) (lf 1007699)) (node (lf 139104933028069) (lf 828755800662409258) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630814725) (lf 1148553160883421374) (lf 8707709972986590625834) (lf 4630814725)) (node (lf 31339370061833) (lf 954870336271843392) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 9372080983420424912926) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 6936714436824497684488) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167489035) (lf 3211577) (lf 130855843250256) (lf 5167489035)) (node (lf 130304007577765) (lf 92369177608216) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 8855446056262632734764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 954846693886673028) (lf 3244397) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 168228701880338) (lf 864783491727163420) (lf 168228701880338) (lf 168228701880338)) (node (lf 974937) (lf 7822347334334842257472) (lf 974937) (lf 974937)) (node (lf 62129856946281) (lf 114358739402766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 109964249595932) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723570745373) (lf 1117015860944044060) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056395) (lf 950362884863918092) (lf 2056395) (lf 2056395)) (node (lf 16712130791) (lf 12349341752) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 8781496952580097933360) (lf 4765048839)) (node (lf 128104984289445) (lf 136352529055820) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 9298023796645367906344) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 96766150443016) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080497675) (lf 3260741) (lf 2080497675) (lf 2080497675)) (node (lf 3288653839) (lf 9371720692151699734552) (lf 3288653839) (lf 3288653839)) (node (lf 44535523156041) (lf 139650862661696) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 7010555458514021908492) (lf 1941613) (lf 1941613))) (node (node (lf 1302679) (lf 3277173) (lf 1302679) (lf 1302679)) (node (lf 16577454259) (lf 1080958476085461020) (lf 16577454259) (lf 16577454259)) (node (lf 1728663) (lf 1117002666804346952) (lf 1728663) (lf 1728663)) (node (lf 132507192074449) (lf 8707655917696434176020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 123156108132504) (lf 107212987531294) (lf 123156108132504) (lf 123156108132504)) (node (lf 12953575583) (lf 9371702681051725103134) (lf 12953575583) (lf 12953575583)) (node (lf 16980386013) (lf 14161313828) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456441) (lf 13959954512) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 134152230699056) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 1135039060579942512) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 9371954888128416448552) (lf 128107668906121) (lf 128107668906121)) (node (lf 66527500738601) (lf 134149546344456) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288457229) (lf 3440975) (lf 3288457229) (lf 3288457229)) (node (lf 11142328842870677880846) (lf 1080947480969445400) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 6510223433) (lf 131955220676686) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639725) (lf 104463000387596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715631349897) (lf 3506557) (lf 101715631349897) (lf 101715631349897)) (node (lf 1405189058732695592) (lf 927847081589604380) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 5973286937) (lf 1144050653250650188) (lf 5973286937) (lf 5973286937)) (node (lf 16577896691) (lf 747687708834709540) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348921001831055364) (lf 12886237248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115691421873) (lf 123155906297886) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890961617) (lf 14161526846) (lf 123709890961617) (lf 123709890961617)) (node (lf 2072827) (lf 6936768495413189017636) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 101166210285606) (lf 1597579)) (node (lf 57727112241189) (lf 16912449571) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 6936642379230459625480) (lf 1990891) (lf 1990891))) (node (node (lf 80396297311661228071944203) (lf 3227943) (lf 130854501072956) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 6198817661073102192664) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162573) (lf 927836086473424940) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 828750301762093068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 7583703081) (lf 10603446300) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 7600959383852160712768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 90169483231246) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269899) (lf 1080971123154092056) (lf 1269899) (lf 1269899)) (node (lf 16845889707) (lf 139646433067036) (lf 16845889707) (lf 16845889707)) (node (lf 1007643) (lf 9372063005305799114848) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513108) (lf 1062942981286101034) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221568645) (lf 3260675) (lf 114360618450986) (lf 13221568645)) (node (lf 97318121824421) (lf 1135012670153392192) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512007) (lf 11274911784) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 90169080578056) (lf 15906709733) (lf 15906709733))) (node (node (lf 3020136461) (lf 3277117) (lf 134155988795496) (lf 3020136461)) (node (lf 103915460010125) (lf 8855193843688383250456) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 9372026947921477763116) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960523) (lf 90169349013516) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910035) (lf 3162479) (lf 1677910035) (lf 1677910035)) (node (lf 1990835) (lf 954855485616750620) (lf 1990835) (lf 1990835)) (node (lf 679959) (lf 9150539929242110165056) (lf 679959) (lf 679959)) (node (lf 62129722695761) (lf 792721505279934484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521357582479) (lf 116561319460892) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980123837) (lf 1135039055815114780) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 14966423564) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 1062952876890751036) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 7674701315354766327856) (lf 13355786375)) (node (lf 101716705222793) (lf 1080980466318344259) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107132035271) (lf 9371846801737359360040) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560136001704948105224) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301854223) (lf 3408201) (lf 5301854223) (lf 5301854223)) (node (lf 7449485327) (lf 113259898847256) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434569) (lf 131954818023496) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 8707655913298387664908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 31337759285257) (lf 3424633) (lf 31337759285257) (lf 31337759285257)) (node (lf 855785096216887446) (lf 12885426204) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1630359) (lf 9298113886230101524552) (lf 1630359) (lf 1630359)) (node (lf 132507057856689) (lf 101165002326036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123158188531864) (lf 1135014319085289502) (lf 123158188531864) (lf 123158188531864)) (node (lf 2089151) (lf 7600833264370896437278) (lf 2089151) (lf 2089151)) (node (lf 1040479) (lf 14966669354) (lf 1040479) (lf 1040479)) (node (lf 1121531563521933496) (lf 15839002732) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 92919001325701) (lf 3490077) (lf 8707709980683172020280) (lf 92919001325701)) (node (lf 33538393350187) (lf 1144052852273938467) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262138234951729288) (lf 9372080988917983051816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500509225) (lf 6936615359831718608908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219407) (lf 3375445) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 8265096191712208519192) (lf 4362477613) (lf 4362477613)) (node (lf 132505178595529) (lf 123159530176596) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 114358605185036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6789122479188201341064) (lf 3408255) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416524441) (lf 1135012667535654940) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 8855446074954330406990) (lf 16711885013) (lf 16711885013)) (node (lf 2007157) (lf 936838893184614436) (lf 2007157) (lf 2007157))) (node (node (lf 125905692565637) (lf 1335372) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557171377) (lf 139648580960286) (lf 106115557171377) (lf 106115557171377)) (node (lf 8302034753247350751392) (lf 16376389748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056435) (lf 97867541135396) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 1106053) (lf 14020088513050675347548) (lf 8707709969688055742500) (lf 1106053)) (node (lf 1026915284114751620) (lf 15033172003) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 9298023791147809767454) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876647) (lf 6493884492663606050824) (lf 876647) (lf 876647))) (node (node (lf 900803497552822404) (lf 3473695) (lf 127555697705016) (lf 900803497552822404)) (node (lf 59926403964965) (lf 10200776728) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 116559775957036) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487591464) (lf 78074720927756) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1225005487863463944) (lf 3539285) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 7583703081) (lf 8855446045267516456984) (lf 7583703081) (lf 7583703081)) (node (lf 131956429430990) (lf 131956428636256) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135037413930598572) (lf 130851279847436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7969822190145161560200) (lf 89620398440472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 136901614182553) (lf 1008916274136809500) (lf 136901614182553) (lf 136901614182553)) (node (lf 16711885001) (lf 9298167936022699835476) (lf 16711885001) (lf 16711885001)) (node (lf 66528306045013) (lf 828753601639153702) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 872488965) (lf 14093884496544365527102) (lf 114360350015526) (lf 872488965)) (node (lf 57727112241161) (lf 17046986878) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 9150593953745941037086) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 792721504474628104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3326251) (lf 130854635290686) (lf 10403045515)) (node (lf 130304007577771) (lf 7600770210677578252312) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 1144008871808434220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 1044923083876270092) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182981046450943836164) (lf 3342691) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607913) (lf 954849988058529820) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470204565) (lf 9298059838636526469184) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017742) (lf 103363622961166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10478164998020038606868) (lf 92369915805724) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126004373065121946) (lf 1135020364117164060) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 2056413) (lf 9372081032898448162936) (lf 2056413) (lf 2056413)) (node (lf 1135043461982748884) (lf 1062946279820984368) (lf 1135043461982748884) (lf 1135043461982748884)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 134151828045866) (lf 13221666949)) (node (lf 97318121824393) (lf 954873085252239432) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 138549740404776) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 94567463469188) (lf 3473729) (lf 94567463469188) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 7379472332187444281368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532684431) (lf 12885524544) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 6789167508031340363788) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893331) (lf 3457393) (lf 10268893331) (lf 10268893331)) (node (lf 12819308711) (lf 1144006672784883740) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038938879508502) (lf 9298239982621621616704) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111225344864161882050265136) (lf 1062937482922655764) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8191210140627843072142) (lf 139651063988252) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 92369580261406) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 122607358967856) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 936856485370658884) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13356032135) (lf 3375385) (lf 107763951239216) (lf 13356032135)) (node (lf 8560081976655523119240) (lf 1135023667417153620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 1144006672785178664) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 104462731952136) (lf 16040911015) (lf 16040911015))) (node (node (lf 86871016292486) (lf 3375437) (lf 86871016292486) (lf 86871016292486)) (node (lf 7449600043) (lf 138548666662936) (lf 7449600043) (lf 7449600043)) (node (lf 53331750395977) (lf 14227767372) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630956) (lf 8707691942095406694412) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10330573028832560971784) (lf 3187075) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107989973884518550) (lf 15033171996) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973385289) (lf 1080977167783411788) (lf 5973385289) (lf 5973385289)) (node (lf 8892402629997261095088) (lf 8781505944386189901844) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351843) (lf 900827139132686376) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 9297933719155262193694) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826975) (lf 14966718512) (lf 1826975) (lf 1826975)) (node (lf 2056315) (lf 8560036937906308562980) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1597573) (lf 14020088509751603462204) (lf 8560226089090658467876) (lf 1597573)) (node (lf 15503532199) (lf 16107044899) (lf 15503532199) (lf 15503532199)) (node (lf 869298094524989600) (lf 9298059819944828796958) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349))) (node (node (lf 900812294652502148) (lf 3195173) (lf 104466221613116) (lf 900812294652502148)) (node (lf 33538393350181) (lf 927825091356753944) (lf 33538393350181) (lf 33538393350181)) (node (lf 1053955576127045770) (lf 138550008840236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404841) (lf 7674512144379207122956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225023082331209736) (lf 3391835) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 35737416605737) (lf 9298239960631389061144) (lf 35737416605737) (lf 35737416605737)) (node (lf 942163) (lf 136355548954736) (lf 942163) (lf 942163)) (node (lf 69826572574799) (lf 738678309348737038) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080595987) (lf 10939990040) (lf 2080595987) (lf 2080595987)) (node (lf 16845889725) (lf 1144024264971190300) (lf 16845889725) (lf 16845889725)) (node (lf 1007709) (lf 9372026969911710318676) (lf 1007709) (lf 1007709)) (node (lf 139104933028083) (lf 11141382182) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483134469) (lf 1148555360443678942) (lf 96768432144426) (lf 2483134469)) (node (lf 31338833158153) (lf 105558217064483) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026930679425286276) (lf 9372026940224896368670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 10738532360) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3162419) (lf 134153572876356) (lf 13624500363)) (node (lf 130303739125901) (lf 9150296712871999160344) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 9371873825534146887724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 10738565132) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83572884127876) (lf 3342697) (lf 83572884127876) (lf 83572884127876)) (node (lf 131954281685164) (lf 1134993975837704220) (lf 131954281685164) (lf 131954281685164)) (node (lf 9002984002601856041108) (lf 1116998268757835840) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341966) (lf 8560226076996030562318) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 34636696870935) (lf 1597468) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738221912093) (lf 1135023662652096540) (lf 35738221912093) (lf 35738221912093)) (node (lf 1728715) (lf 950337596096102412) (lf 1728715) (lf 1728715)) (node (lf 8523800679) (lf 882806692772347960) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 101166881374256) (lf 2617319431)) (node (lf 128104447402121) (lf 116561319460940) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 8265006128515753967656) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 7010555456314998652936) (lf 15369543845) (lf 15369543845))) (node (node (lf 94567463469188) (lf 3178821) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288686607) (lf 8855211858086892765208) (lf 3288686607) (lf 3288686607)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846250155) (lf 93467883945996) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671546515) (lf 3391859) (lf 10671546515) (lf 10671546515)) (node (lf 16577405095) (lf 927836086473162780) (lf 16577405095) (lf 16577405095)) (node (lf 1777815) (lf 927851479636213832) (lf 1777815) (lf 1777815)) (node (lf 132507192107241) (lf 93468420816916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 123708011454623) (lf 13087522846) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581247) (lf 8264898036627138740254) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 1004399484933111844) (lf 6241755165) (lf 6241755165)) (node (lf 13872496543862660726840) (lf 13154648132) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 4899151881) (lf 3490073) (lf 9003074054247129382960) (lf 4899151881)) (node (lf 1400875) (lf 1117015865977405536) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 8855446054063609479208) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 114358336749576) (lf 1908841) (lf 1908841))) (node (node (lf 113260302033030) (lf 3539277) (lf 113260302033030) (lf 113260302033030)) (node (lf 7449403407) (lf 7822320290746845429784) (lf 7449403407) (lf 7449403407)) (node (lf 6510223437) (lf 16912449612) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623227781164) (lf 9002857861673805905932) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023577) (lf 17046683676) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 1117015860944044108) (lf 8120967257) (lf 8120967257)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 107213927055404) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 10603823134) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 12617244732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114833147) (lf 6936741473815424745508) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597575) (lf 1139548161054703804) (lf 134151425392676) (lf 1597575)) (node (lf 26940786663461) (lf 16644333688) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1144001175227039774) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6936615357632695353352) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3326245) (lf 127555966140476) (lf 2885787659)) (node (lf 59927477755949) (lf 1116976278524887064) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 9150485875051465343020) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 747685508469276684) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 9372080980121890029592) (lf 7583703085) (lf 7583703085)) (node (lf 1728659) (lf 139654620758136) (lf 1728659) (lf 1728659)) (node (lf 8523735143) (lf 936836692953399310) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671579275) (lf 900827138058944536) (lf 10671579275) (lf 10671579275)) (node (lf 16845873323) (lf 131948912148508) (lf 16845873323) (lf 16845873323)) (node (lf 679963) (lf 9150666047623862812768) (lf 679963) (lf 679963)) (node (lf 139104933028053) (lf 846770199171924010) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 9463472261) (lf 9408965512754617893054) (lf 103365502009386) (lf 9463472261)) (node (lf 57728186064937) (lf 1008913531800387648) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302198343) (lf 94569274638376) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 7010501413119470108680) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3277113) (lf 134154378182736) (lf 42333143932939)) (node (lf 103915728511117) (lf 756688305382555672) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 9371954890327439704108) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8255283307) (lf 6936714439023520940044) (lf 8255283307) (lf 8255283307))) (node (node (lf 116558232961156) (lf 3260781) (lf 116558232961156) (lf 116558232961156)) (node (lf 168232929878050) (lf 900812289282998300) (lf 168232929878050) (lf 168232929878050)) (node (lf 729111) (lf 8855365002464456196160) (lf 729111) (lf 729111)) (node (lf 62129856946257) (lf 130851414065166) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10551960982613777367054) (lf 5100560412) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423205656265465900) (lf 1135030259721961500) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1663131) (lf 950373879980359692) (lf 1663131) (lf 1663131)) (node (lf 2040055) (lf 882808891795603516) (lf 2040055) (lf 2040055)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 9002857881465015205936) (lf 9597689991)) (node (lf 101716168319113) (lf 138551552344140) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 9371810772940340330536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 6936804508817045258248) (lf 7047274535) (lf 7047274535))) (node (node (lf 122891) (lf 3293509) (lf 122891) (lf 122891)) (node (lf 7449485351) (lf 105563317338136) (lf 7449485351) (lf 7449485351)) (node (lf 53331750412365) (lf 13422395464) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930667) (lf 7231916387398939181068) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 12013854871) (lf 1116987273641295900) (lf 12013854871) (lf 12013854871)) (node (lf 1827015) (lf 7822347338732888768584) (lf 1827015) (lf 1827015)) (node (lf 132507192074417) (lf 8781442893991406600212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1008911880453079192) (lf 954870333990141982) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 94568603549726) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 14966620196) (lf 16980353237) (lf 16980353237)) (node (lf 136905641238713) (lf 1062977066146562152) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 92919001325703) (lf 3391773) (lf 103366038880306) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 1144046259834699888) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443769540) (lf 9150666016837537234984) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642313) (lf 720654015100207116) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435940877) (lf 3457359) (lf 5435940877) (lf 5435940877)) (node (lf 11142328850567661961230) (lf 1116976278525280280) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 7583965257) (lf 136353267253326) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091621) (lf 7674728317161321299980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 119307817394313) (lf 3539325) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526441) (lf 954868679756480540) (lf 12953526441) (lf 12953526441)) (node (lf 8120901657) (lf 9150539936938691559502) (lf 8120901657) (lf 8120901657)) (node (lf 16846332147) (lf 765702107344224292) (lf 16846332147) (lf 16846332147))) (node (node (lf 10773348923200854310916) (lf 13087801408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691389105) (lf 131951999451166) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 15570985064) (lf 123709890896033) (lf 123709890896033)) (node (lf 17114816755) (lf 8560081973902582349860) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 1335443) (lf 1139544861982818492) (lf 103365233573926) (lf 1335443)) (node (lf 26940786663433) (lf 16912769148) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 8855392005370522796062) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3326247) (lf 134153036005436) (lf 9597722763)) (node (lf 59926403915789) (lf 6346391613663047041048) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1008900880974053420) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108474212521) (lf 846764700271607820) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509587) (lf 3539297) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583834161) (lf 864777994168942620) (lf 7583834161) (lf 7583834161)) (node (lf 102762089264516544363790356) (lf 7822320312737077985344) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192090831) (lf 91268994875406) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 33537051025429) (lf 1116999920173121560) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845791403) (lf 954876376337989660) (lf 16845791403) (lf 16845791403)) (node (lf 104576584825608356753915930) (lf 9372081019704308629600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982863588) (lf 1098971778305130538) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 8707908131370195288106) (lf 10000375941)) (node (lf 101716168335525) (lf 1135014321366990912) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503843527) (lf 116559507521576) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 6272640657369000624136) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167620109) (lf 3350935) (lf 134156257230956) (lf 5167620109)) (node (lf 130303739076749) (lf 9150341748868272947224) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 9298276000423524368428) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 6789149493632830849036) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3285391) (lf 2080579607) (lf 2080579607)) (node (lf 12819308723) (lf 1008898681950502940) (lf 12819308723) (lf 12819308723)) (node (lf 778263) (lf 9298113881832055013440) (lf 778263) (lf 778263)) (node (lf 62129722695729) (lf 828750302298963988) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014166282383) (lf 123158389325852) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091053) (lf 1144046255204073500) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 14966439950) (lf 6510321749) (lf 6510321749)) (node (lf 2089207) (lf 1098981673909780540) (lf 2089207) (lf 2089207)))) (node (node (node (lf 10134610055) (lf 3490065) (lf 8707718983484380266544) (lf 10134610055)) (node (lf 128105521225897) (lf 1080980471888609364) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614601) (lf 1008898681950797864) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8707709954294892953608) (lf 15638257863) (lf 15638257863))) (node (node (lf 647183) (lf 3424585) (lf 647183) (lf 647183)) (node (lf 4228210727) (lf 116558433779736) (lf 4228210727) (lf 4228210727)) (node (lf 5436465225) (lf 136352864600136) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 9002803818478277361676) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974287270054) (lf 13422362652) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 2023575) (lf 9371900862525073948744) (lf 2023575) (lf 2023575)) (node (lf 132507057660081) (lf 7010609506107596963860) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 7822194193255813709854) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 950362887279837232) (lf 778271) (lf 778271)) (node (lf 1121531563521802424) (lf 15973220462) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 110511187370117) (lf 3522845) (lf 103366441533496) (lf 110511187370117)) (node (lf 26941055131661) (lf 1144052856904466556) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 105564659515436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820872) (lf 7674485122781442850828) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3288440841) (lf 3391829) (lf 3288440841) (lf 3288440841)) (node (lf 401453) (lf 8855392002071987912728) (lf 401453) (lf 401453)) (node (lf 132506252353743) (lf 131955623329876) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135039063399416036) (lf 8707908114877520871436) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16711622825) (lf 1144019866924613660) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 9372026966613175435342) (lf 14564368537) (lf 14564368537)) (node (lf 68727597867123) (lf 1062939682751217700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 774711505958748292) (lf 1597516) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115557171361) (lf 7379562407478526738462) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976714764448) (lf 5239505895649074839560) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056427) (lf 6936804524210208047140) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 1138821) (lf 14020088513050675347516) (lf 103365099356196) (lf 1138821)) (node (lf 1368103) (lf 15033720928) (lf 1368103) (lf 1368103)) (node (lf 869299194305118368) (lf 9371810767442782191646) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 6789032397843495747592) (lf 942183) (lf 942183))) (node (node (lf 900812293645844612) (lf 3490079) (lf 129754720993336) (lf 900812293645844612)) (node (lf 33538124898317) (lf 864774695634042904) (lf 33538124898317) (lf 33538124898317)) (node (lf 99740291179273090748661770) (lf 123156845821996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205353373736) (lf 720657313635139596) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1225023080049508360) (lf 3359063) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 532529) (lf 9150593950447406153752) (lf 532529) (lf 532529)) (node (lf 1080987069898670280) (lf 136354475212896) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063399366828) (lf 134149814779916) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1269787) (lf 107212584484888) (lf 1269787) (lf 1269787)) (node (lf 1116998273120665752) (lf 1080973869248479260) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 14564270233) (lf 9371954912317672259668) (lf 14564270233) (lf 14564270233)) (node (lf 68727329300565) (lf 846768000148668454) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1409359877) (lf 14093884494345342271550) (lf 129753513033766) (lf 1409359877)) (node (lf 31339370061861) (lf 17046683715) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 9298167906335885885470) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 828750301493657608) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3359023) (lf 114362363281476) (lf 11476787339)) (node (lf 95119232770189) (lf 7822131139562495524888) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 8855364991469339918380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 1062937482385784844) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182981046451145187332) (lf 3178857) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105564995944616) (lf 1008893184392282140) (lf 105564995944616) (lf 105564995944616)) (node (lf 9003002018649834406084) (lf 9371846814931498893376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788374758) (lf 104463134605326) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164998020038606860) (lf 107213658325020) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1126003272882405530) (lf 1144027563506122780) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810587) (lf 950356287525617672) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 1098975076840013872) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 97868346441776) (lf 13221798021)) (node (lf 128104984289447) (lf 1117002671837872200) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874309) (lf 139649252048936) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 6494019600652427411464) (lf 15906676901) (lf 15906676901))) (node (node (lf 9463480452) (lf 3506497) (lf 9463480452) (lf 9463480452)) (node (lf 8707709976289488437388) (lf 774702703892070424) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 113262583201856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 6936741460621285212172) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3482023) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 11543085084) (lf 12819308695) (lf 12819308695)) (node (lf 1777875) (lf 9298276011418640646208) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510795824) (lf 1098966279941685268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 8191210140077751713934) (lf 10603487262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 7084306415907579953182) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 1826976) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164312) (lf 1044942876427747396) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7305658333200028598407) (lf 3408153) (lf 8560226095687728234544) (lf 7305658333200028598407)) (node (lf 8560118005452542083208) (lf 1144030864524427348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 7822347321140702724136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 3391821) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449436175) (lf 139648178307096) (lf 7449436175) (lf 7449436175)) (node (lf 62127843418185) (lf 15033172044) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 101164465455116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515577) (lf 16107044892) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1117005965339246668) (lf 8120901717) (lf 8120901717)) (node (lf 1085498367919390896) (lf 104463537258516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 9371720695450234617886) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 14161477688) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 91270471270436) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1138823) (lf 139104664527069) (lf 114360215797796) (lf 1138823)) (node (lf 15503515783) (lf 16107462768) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 9371846796239801221150) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 76974940848136) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3227941) (lf 8707746011679214305340) (lf 1138699)) (node (lf 26941055082509) (lf 954846689523630104) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162635) (lf 139649520484396) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915977) (lf 8707529812508821061644) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 3288703017) (lf 9372026936926361485336) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 138554572243056) (lf 1745107) (lf 1745107)) (node (lf 8523751535) (lf 747685508603494414) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080595979) (lf 10201096216) (lf 2080595979) (lf 2080595979)) (node (lf 12685041835) (lf 113254932774940) (lf 12685041835) (lf 12685041835)) (node (lf 761883) (lf 9298276022413756923988) (lf 761883) (lf 761883)) (node (lf 136905641320661) (lf 792727003643379754) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630618117) (lf 1148555360443547838) (lf 8707691958588081111082) (lf 4630618117)) (node (lf 57728185999397) (lf 105564055633984) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670170696942895236) (lf 9298275992726942973982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 6125057697579801018376) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3227955) (lf 127557308317776) (lf 1155085)) (node (lf 103915728511141) (lf 9297870665461944008728) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 8265096202707324796972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 6272631652368769122316) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 954846693886673028) (lf 3178861) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 131954281685160) (lf 1144001175226662940) (lf 131954281685160) (lf 131954281685160)) (node (lf 9003002017000365523092) (lf 1135012667535753280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144045712696983758) (lf 8707800029585975410702) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10551960965571011592206) (lf 105564055535644) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311917) (lf 1144030862041055260) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056403) (lf 950349690724188172) (lf 2056403) (lf 2056403)) (node (lf 16712130803) (lf 1062950677867495480) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617368583) (lf 3358987) (lf 7231970450385677025328) (lf 2617368583)) (node (lf 101716705222821) (lf 123158389325900) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877828) (lf 8855301938875533361192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11543879812) (lf 3195205) (lf 11543879812) (lf 11543879812)) (node (lf 7449485355) (lf 9150359763266782461976) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092016033906830) (lf 136352327729216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15772246187) (lf 6789194529629104635916) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237139) (lf 3178869) (lf 1237139) (lf 1237139)) (node (lf 12819259559) (lf 954857684640038940) (lf 12819259559) (lf 12819259559)) (node (lf 1728711) (lf 1008916274136842312) (lf 1728711) (lf 1728711)) (node (lf 132507192107217) (lf 6936768486617095995412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 123708011454617) (lf 878307491057238046) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 9150341752166807830558) (lf 12953575583) (lf 12953575583)) (node (lf 8389369885) (lf 950362886474530852) (lf 8389369885) (lf 8389369885)) (node (lf 13872496542763149099064) (lf 1062963872007028816) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4899282953) (lf 3522841) (lf 129754184122416) (lf 4899282953)) (node (lf 10994736873683535806474) (lf 1144037463741677664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 119311039013001) (lf 9150593959243499175976) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642343) (lf 127552476479496) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 927828394254614662) (lf 3359055) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449600015) (lf 8265042148516679974936) (lf 7449600015) (lf 7449600015)) (node (lf 7583965261) (lf 17046683724) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091627) (lf 103363488743436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279021593) (lf 900825483422728220) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 1135039055815114828) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 130851816718356) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773348923201055662114) (lf 1080971124496269356) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1441187619047669808) (lf 113260301500446) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348688) (lf 14966816828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980599027) (lf 8707628904894762926116) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1204363) (lf 1139548161054572732) (lf 8560081975002093977638) (lf 1204363)) (node (lf 31338833174565) (lf 16643981379) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 7822347315643144585246) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7231763262812585050120) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3162407) (lf 9003074060844199149628) (lf 2885804043)) (node (lf 59926672416781) (lf 1134990677302804504) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9298059827641410191404) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 765699906978791436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 4362477609) (lf 756691601501437980) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 139654889193596) (lf 1744981) (lf 1744981)) (node (lf 8523735119) (lf 1071944681774759950) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302683) (lf 107212584878104) (lf 1302683) (lf 1302683)) (node (lf 12819259563) (lf 136347495530524) (lf 12819259563) (lf 12819259563)) (node (lf 1007691) (lf 9298240000213807661152) (lf 1007691) (lf 1007691)) (node (lf 136905641205973) (lf 882798996190953514) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 104465013653546) (lf 10000343173)) (node (lf 57727649128457) (lf 1080971125838446656) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 105564391079976) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549))) (node (node (lf 1946263557) (lf 3178813) (lf 129757942218856) (lf 1946263557)) (node (lf 130304812916909) (lf 7822176175558769311768) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 9150666019036560490540) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742795) (lf 7010501415318493364236) (lf 7315742795) (lf 7315742795))) (node (node (lf 116558434312324) (lf 3309933) (lf 116558434312324) (lf 116558434312324)) (node (lf 1378164161560985618) (lf 92364077334556) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 680007) (lf 9298086860234290741312) (lf 680007) (lf 680007)) (node (lf 62129856946225) (lf 134149948997646) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86441664369572064459407374) (lf 13086851100) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656064000028) (lf 1144037459110920220) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 2056347) (lf 9395920908) (lf 2056347) (lf 2056347)) (node (lf 17114783987) (lf 936852087324147772) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10134560903) (lf 3408145) (lf 103365904662576) (lf 10134560903)) (node (lf 128105521160357) (lf 139651063988300) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147973) (lf 7822320299542938452008) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 8560117987306438590472) (lf 7449927719) (lf 7449927719))) (node (node (lf 122887) (lf 3342661) (lf 122887) (lf 122887)) (node (lf 4228259855) (lf 109961363914776) (lf 4228259855) (lf 4228259855)) (node (lf 62127843434573) (lf 116561655005256) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792478765) (lf 7674638245168773726220) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 12819161239) (lf 1135001672419213340) (lf 12819161239) (lf 12819161239)) (node (lf 2023647) (lf 8855365006862502707272) (lf 2023647) (lf 2023647)) (node (lf 132507191877809) (lf 96766955749396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 123158188531870) (lf 1080971123556745246) (lf 123158188531870) (lf 123158188531870)) (node (lf 140200686117023) (lf 7379472335485979164702) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 1004399485067329574) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 15570567272) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 110511187370119) (lf 3440925) (lf 127555295051826) (lf 110511187370119)) (node (lf 1417261) (lf 1135043458626453624) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 9298239969427482083368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642281) (lf 6051171644292049518604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288457225) (lf 3490127) (lf 3288457225) (lf 3288457225)) (node (lf 11142328850567661928462) (lf 1134990677303197720) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 7584096337) (lf 138552290541646) (lf 7584096337) (lf 7584096337)) (node (lf 132507057823917) (lf 8707745985290935238668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119309428072601) (lf 3359103) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526425) (lf 1080969471201902620) (lf 12953526425) (lf 12953526425)) (node (lf 15101272277) (lf 9298113889528636407886) (lf 15101272277) (lf 15101272277)) (node (lf 16443662515) (lf 792723705108496420) (lf 16443662515) (lf 16443662515))) (node (node (lf 95119098552453) (lf 13422362659) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691389089) (lf 136350046027806) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 15839518828) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816747) (lf 8707655926492527198244) (lf 17114816747) (lf 17114816747))))) (node (node (node (node (lf 1597587) (lf 2089087) (lf 104464745218086) (lf 1597587)) (node (lf 57727649128487) (lf 16912449603) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 9150539910550412492830) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 738678308946083848) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3162411) (lf 7674728344649111994430) (lf 10403029131)) (node (lf 59927477723149) (lf 86871619387416) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947140) (lf 1080958476085723180) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 855771899526365196) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46731190542357) (lf 3162467) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 900806791724777500) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 8265042170506912530496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 7674638246268285353998) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 33537050976269) (lf 1135014318682636312) (lf 33537050976269) (lf 33537050976269)) (node (lf 855787295240175770) (lf 1008919572671741980) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 9298276037806919712880) (lf 1827037) (lf 1827037)) (node (lf 1135043461982863572) (lf 11409817642) (lf 1135043461982863572) (lf 1135043461982863572)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 127554758180906) (lf 11074117765)) (node (lf 92919941079177) (lf 1144021520621748288) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 123156577386536) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 6494001586253917896712) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167751181) (lf 3375425) (lf 134156391448686) (lf 5167751181)) (node (lf 6936768500368374268044) (lf 9297915701458217795608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717255) (lf 9372062976718496792620) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040960235) (lf 7674593209172499939340) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910023) (lf 3375473) (lf 1677910023) (lf 1677910023)) (node (lf 12416606375) (lf 1080956277062172700) (lf 12416606375) (lf 12416606375)) (node (lf 974919) (lf 9371900858127027437632) (lf 974919) (lf 974919)) (node (lf 62129722499121) (lf 846764700808478740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191075032088930599054) (lf 131954482479132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472877) (lf 1135043453861691420) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321741) (lf 950356288330924052) (lf 6510321741) (lf 6510321741)) (node (lf 2023655) (lf 12617777212) (lf 2023655) (lf 2023655)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 104465416306736) (lf 11208351879)) (node (lf 128104984289417) (lf 1117009263874179107) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147913) (lf 1080956277062467624) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 9002857859474782650376) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301854223) (lf 3457353) (lf 5301854223) (lf 5301854223)) (node (lf 2886000655) (lf 123155503644696) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192783) (lf 138551887888456) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 96766418878476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573011789929414664) (lf 3473785) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974287270038) (lf 622620) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002143725928598) (lf 8855446071655795523656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132506789224625) (lf 8707709960891962720276) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 319523) (lf 11274616867) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 8264916051025648255006) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 950363986791481392) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 16375873652) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 110512261111941) (lf 3359007) (lf 104465953177656) (lf 110512261111941)) (node (lf 59926672416811) (lf 711652306021744664) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 109962706092076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 8559928838321111941132) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5435924489) (lf 3424597) (lf 5435924489) (lf 5435924489)) (node (lf 7583703085) (lf 9150539907251877609496) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 136353669906516) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167084) (lf 127552744914956) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7969822190145161576596) (lf 3473791) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 109956263641116) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 9372062995410194464846) (lf 15101272265) (lf 15101272265)) (node (lf 66528306159701) (lf 11007164452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1026915284316102818) (lf 13826023502) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115557105825) (lf 864777994974527518) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714698912) (lf 720652915320127496) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 1204357) (lf 14020088513050675216444) (lf 8560145024297365651492) (lf 1204357)) (node (lf 10847144904496058220550) (lf 15033172035) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 869299194305052832) (lf 7822320294045380313118) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 106994141370981130044981282) (lf 6936606350433440595976) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793297612932) (lf 3522847) (lf 130854232637496) (lf 7379454317793297612932)) (node (lf 59927477723179) (lf 900803493189877784) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772278987) (lf 131952938975276) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 6493920523659648335884) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1225023082331226124) (lf 3424599) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 7583834161) (lf 9298167903037351002136) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430984) (lf 138553498501216) (lf 131956429430984) (lf 131956429430984)) (node (lf 1957999) (lf 7674512145478718750734) (lf 1957999) (lf 1957999))) (node (node (lf 2080612379) (lf 878294296514854936) (lf 2080612379) (lf 2080612379)) (node (lf 12819341491) (lf 1117002666804314140) (lf 12819341491) (lf 12819341491)) (node (lf 16711884953) (lf 9150666041026793046100) (lf 16711884953) (lf 16711884953)) (node (lf 13724936103172250681444) (lf 1062940782262845478) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 2483101701) (lf 115457101795695841518534718) (lf 6936768498711723900970) (lf 2483101701)) (node (lf 26940786647049) (lf 17047249022) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 9371954882630858309662) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315726437) (lf 1062937482117349384) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3457327) (lf 129755526299716) (lf 13624270987)) (node (lf 130303739125925) (lf 8264852997332330070040) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 9150512896649229615148) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 1071944681640542220) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117108257235091) (lf 3211625) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564863656) (lf 1080950779503951900) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8117540287063797563540) (lf 927847081589702720) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1080995317913796814) (lf 7674728318260832927758) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10478164998020038557708) (lf 107213926793244) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1126004372394033306) (lf 1080980466318344220) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056415) (lf 792708307583631368) (lf 2056415) (lf 2056415)) (node (lf 8523817079) (lf 11812470832) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 6936804530807277813808) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 1135017070347386952) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 7379562412976084877352) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7010528434717234380808) (lf 16443547845) (lf 16443547845))) (node (node (lf 94567463469188) (lf 3522881) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288686631) (lf 7822194189957278826520) (lf 3288686631) (lf 3288686631)) (node (lf 8191291231262545068174) (lf 116561118134336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 8560054939110678544396) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893319) (lf 3506545) (lf 10268893319) (lf 10268893319)) (node (lf 16577454265) (lf 900814488306286620) (lf 16577454265) (lf 16577454265)) (node (lf 1777863) (lf 9372062987713613070400) (lf 1777863) (lf 1777863)) (node (lf 13577312605488242360368) (lf 10738630676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 106113677910169) (lf 10940039198) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823350956063) (lf 7600815249972386922526) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 1004393987374891044) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164280) (lf 1062957274937262148) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1122313) (lf 3424537) (lf 114361021104176) (lf 1122313)) (node (lf 8560118009301034123400) (lf 1144030866671910996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502109321) (lf 9298113868637915480104) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959))) (node (node (lf 113259295359110) (lf 3457357) (lf 113259295359110) (lf 113259295359110)) (node (lf 4228177935) (lf 864774696439644184) (lf 4228177935) (lf 4228177935)) (node (lf 5436448841) (lf 16107044940) (lf 5436448841) (lf 5436448841)) (node (lf 110016824881924623630434348) (lf 7231970430594467725324) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 88520954929289) (lf 3375485) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953443865) (lf 16643981340) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 1117009263874179148) (lf 5973385241) (lf 5973385241)) (node (lf 1085498367650955440) (lf 7674728321559367811092) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1400995) (lf 11543085091) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 105563719991326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 12617146428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8523833459) (lf 6494019616045590200356) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1204359) (lf 139104664527037) (lf 127554355527716) (lf 1204359)) (node (lf 1035920284480454790) (lf 16107724912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 581699) (lf 1116979577060163614) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 720654014831771656) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3260709) (lf 107764756545596) (lf 1006739467)) (node (lf 59926672416805) (lf 1008889885857382424) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 900814488574951468) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 81373255860236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 9298275989428408090648) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 139654083887216) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 765699907113009166) (lf 7584211023) (lf 7584211023))) (node (node (lf 10404098780955983101962) (lf 13087473688) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16845873331) (lf 116553870311452) (lf 16845873331) (lf 16845873331)) (node (lf 680011) (lf 9372062998708729348180) (lf 680011) (lf 680011)) (node (lf 139104664576213) (lf 801734202898137130) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630683653) (lf 1148555359906676926) (lf 101166478721066) (lf 4630683653)) (node (lf 57727112224777) (lf 107215269232704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 9372062969021915398174) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852630117) (lf 6493992579054663139336) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946263563) (lf 3178809) (lf 129756331606096) (lf 1946263563)) (node (lf 97318390243469) (lf 9371657641756916432920) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 9150539918246993887276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 6493992581253686394892) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 116558434312338) (lf 3195245) (lf 116558434312338) (lf 116558434312338)) (node (lf 1080969475564863656) (lf 11274616860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729159) (lf 1144019866924712000) (lf 729159) (lf 729159)) (node (lf 1974385) (lf 8781587005880947834894) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 107215269134364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723839311901) (lf 1080987063388209180) (lf 68723839311901) (lf 68723839311901)) (node (lf 1728667) (lf 950356287794053132) (lf 1728667) (lf 1728667)) (node (lf 17114800375) (lf 1098979474886524984) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 8707709976285125509168) (lf 2617434119)) (node (lf 97318121808009) (lf 131954482479180) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 9150449844055423057960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 8707655911099364409352) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 4228259879) (lf 9297933715856727310360) (lf 4228259879) (lf 4228259879)) (node (lf 1712209) (lf 138551351017536) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 6936768482219049484300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 3195253) (lf 10671546503) (lf 10671546503)) (node (lf 12819259543) (lf 1008900880973791260) (lf 12819259543) (lf 12819259543)) (node (lf 2023635) (lf 1080973869248512072) (lf 2023635) (lf 2023635)) (node (lf 132507192107185) (lf 7010555462912068419604) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 105563922088088) (lf 900827138461597726) (lf 105563922088088) (lf 105563922088088)) (node (lf 17114341567) (lf 9297915704756752678942) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 1044957720103157796) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 1098992669026058320) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 40134926082057) (lf 3293467) (lf 130853695766576) (lf 40134926082057)) (node (lf 11611234443) (lf 1117024662070427760) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 9298167911833444024360) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 129751499767816) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1006739465) (lf 3408207) (lf 1006739465) (lf 1006739465)) (node (lf 11142112670088564097038) (lf 954846689524023320) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 62128917192777) (lf 123159127523406) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873069) (lf 7674701295563557027852) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715631349909) (lf 3473789) (lf 101715631349909) (lf 101715631349909)) (node (lf 1405158271937216536) (lf 105558217064476) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8120901705) (lf 1144046255204073548) (lf 8120901705) (lf 8120901705)) (node (lf 111830139851395719213236274) (lf 134150351650836) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88255274378863047984037892) (lf 1135014320024813612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 116558836432926) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457315920) (lf 950373883335802942) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599019) (lf 93469494558756) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1335435) (lf 1139548160517701820) (lf 96768163708966) (lf 1335435)) (node (lf 22542605918217) (lf 16644595832) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 9150512888952648220702) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 78074452492296) (lf 1892547) (lf 1892547))) (node (node (lf 2885902347) (lf 3211559) (lf 129754989428796) (lf 2885902347)) (node (lf 33538124849165) (lf 1143997876691763224) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 9371846803936382615596) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388457) (lf 792721504743063564) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 774706000279355420) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 900825483691229248) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332567834702) (lf 10738581518) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269907) (lf 954870333587488792) (lf 1269907) (lf 1269907)) (node (lf 12819194011) (lf 138546787221532) (lf 12819194011) (lf 12819194011)) (node (lf 614427) (lf 9298276029010826690656) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 1044928582776586282) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 107763548586026) (lf 11074084997)) (node (lf 57728185999369) (lf 1116999922857476160) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 109962437656616) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8707601867903835865096) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167489029) (lf 3244349) (lf 130857453863016) (lf 5167489029)) (node (lf 130304007577741) (lf 8264898033328603856920) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 9298239971626505338924) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763))) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 927833887449874460) (lf 1466515) (lf 1466515)) (node (lf 974931) (lf 8855392024062220468288) (lf 974931) (lf 974931)) (node (lf 62129856913457) (lf 765699907515662356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521357615247) (lf 116559171977244) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953559213) (lf 1117024657037197340) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 14161117196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2023667) (lf 1044938478381236284) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 7231979457584931782704) (lf 11208302727)) (node (lf 128104447385737) (lf 1080980466318344227) (lf 128104447385737) (lf 128104447385737)) (node (lf 110514274869385) (lf 8265042157312772997160) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 253967) (lf 3375433) (lf 253967) (lf 253967)) (node (lf 7449600049) (lf 10201169944) (lf 7449600049) (lf 7449600049)) (node (lf 5436465229) (lf 123158724870216) (lf 5436465229) (lf 5436465229)) (node (lf 68727060930661) (lf 8560081960708442816524) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 31337759301641) (lf 3408249) (lf 31337759301641) (lf 31337759301641)) (node (lf 16577454247) (lf 1144008871808172060) (lf 16577454247) (lf 16577454247)) (node (lf 2023623) (lf 9150539933640156676168) (lf 2023623) (lf 2023623)) (node (lf 132507057856721) (lf 7010591491709087449108) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1008911880453079192) (lf 1134996726899245086) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564831) (lf 774706002426953758) (lf 1564831) (lf 1564831)) (node (lf 778319) (lf 1044957720237375526) (lf 778319) (lf 778319)) (node (lf 1121531563521933528) (lf 1099008062188847212) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 110512261111943) (lf 3473693) (lf 8560136028093227171896) (lf 110512261111943)) (node (lf 26941055131685) (lf 1144050657881211000) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 9372062974519473537064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 6493893502061884063756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5435940873) (lf 3539279) (lf 5435940873) (lf 5435940873)) (node (lf 1450033) (lf 9150512885654113337368) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 139651802185806) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091565) (lf 107761535320076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119309428007049) (lf 3383707) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711688377) (lf 1116998268757737500) (lf 16711688377) (lf 16711688377)) (node (lf 14564368585) (lf 9371900865823608832078) (lf 14564368585) (lf 14564368585)) (node (lf 9224480056519836713138) (lf 846766900637040676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692598437) (lf 13423370312) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691323553) (lf 138549069316126) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714764496) (lf 16376291444) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089211) (lf 96768029491236) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 7158066364012550996100) (lf 14093884496544902529118) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 9298113863140357341214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 747685508200841224) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3244331) (lf 114361960628286) (lf 11476770955)) (node (lf 97318390292645) (lf 7379409281792660979736) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 1116987273641558060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 882793497290637324) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 46731190509573) (lf 3195235) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030833321) (lf 86866519113756) (lf 132503030833321) (lf 132503030833321)) (node (lf 121510330671253) (lf 8855337980866691924032) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058063) (lf 96766553096206) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10478020865789331144716) (lf 1144021517937393688) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126004373065187498) (lf 1080977167783411740) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810643) (lf 9372063014101892137072) (lf 1810643) (lf 1810643)) (node (lf 1117027414004498644) (lf 828759099197292592) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 9003074050948594499626) (lf 13221601413)) (node (lf 128104447402149) (lf 109956263641123) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 131952670539816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 7010510420318724866056) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3408193) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 9371702677753190219800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 9372080991117006307372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 91268860657676) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3408241) (lf 2080563219) (lf 2080563219)) (node (lf 12416606359) (lf 1116985074618007580) (lf 12416606359) (lf 12416606359)) (node (lf 581655) (lf 8855446067257749012544) (lf 581655) (lf 581655)) (node (lf 13577312605488510992464) (lf 882793497827508244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 8191210140627843104918) (lf 136352529055772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551351550124) (lf 1144050653250650140) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389402717) (lf 950363984912433172) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 1098982773421408318) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 7674728336952530599984) (lf 13355835527)) (node (lf 128105521160329) (lf 1117009263874179139) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013061) (lf 1116985074618302504) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 103363220307976) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955787) (lf 3490121) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449436199) (lf 131951596797976) (lf 7449436199) (lf 7449436199)) (node (lf 6510223439) (lf 139651399532616) (lf 6510223439) (lf 6510223439)) (node (lf 68726792233005) (lf 6936804511016068513804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560988180) (lf 3506553) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986675349635222) (lf 13825064988) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 9372026963314640552008) (lf 1777753) (lf 1777753)) (node (lf 1085498367919587536) (lf 9002857866071852417044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 352291) (lf 11274838056) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 8855211861385427648542) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 1044957720908464176) (lf 1827023) (lf 1827023)) (node (lf 1121531562716496056) (lf 6494001601647080685604) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 107764488110136) (lf 110512261243017)) (node (lf 33538124898341) (lf 756688302966538264) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 11543347244) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 8707502790911056789516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219405) (lf 3473749) (lf 5436219405) (lf 5436219405)) (node (lf 4362477609) (lf 9298113859841822457880) (lf 4362477609) (lf 4362477609)) (node (lf 123159329751240) (lf 138552693194836) (lf 123159329751240) (lf 123159329751240)) (node (lf 1080994218402152620) (lf 9003074034455920082956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184553) (lf 927851479636181020) (lf 136902151184553) (lf 136902151184553)) (node (lf 16711950553) (lf 8855446078252865290324) (lf 16711950553) (lf 16711950553)) (node (lf 68727329415253) (lf 765703206855852070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8412490009117514285188) (lf 14227767331) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 7822284265248361283614) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976446263456) (lf 6051162634893771505672) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 68727732019261) (lf 101166076067876) (lf 68727732019261) (lf 68727732019261)))))))
set_option maxRecDepth 524288 in
private def p39090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f44628977123221f448b81af0b1a17aa8cad19512e948c61828fa6a42f17642e09216a45f1c84262522d8bc20f540df85b5105947f68fe887ca4571fd43f98622a45322148f983eaa44f1434294522587824762911c5bf0baa22f4487896707d617b439e8808a44323148d281b0a43f0c1c1f7521d8a1a149290dc919122d486635e874b22dd485e2b691f70bd548560d1921390e621928c7c1870276463c0d75211a1b2057a907c14f011710e42ae40898112000c045520d8ba22052905c30507d548262ed80d70365481e06480bb1dd9481629985eaa40719ac1b287dea4030c1c1f651b1823a14248d8471d8fbe18ec3d047198e321c7431151ff8b0e05f28fcc5d923f147f64bb890ea37317648dc51fb8bc60f440a881bea3f317ac4878977237321f44ba91b8a357161c8d551bb8b9a46ea8f0c5dd23c146fe2b38509237d47de1f491f5922e47ce48c88c4a3e3160c34e87dea383470447d51ef921e47b64bb8974a38f14243bc91c6a3d703bc0d051e9875e46428f3c90f219147961eb8151219946ee1e391baa3c715b42f551e18af2173c2fd51df904225d44bb88bd07d147763868822a3b717748d951d9860e0faa8ebc43508f547568748806a3a725ac4b451d181761b6475251cf88a6473647d88d992d6236247ec95b11f9472e2e391c98a1215848e3c51d0d0a43228e2c5d90fca464441091c392d247064b58978a37f14740af91bd91f625ac43251bb8bb21f948c8896912d621fc4bc91b9835e150441051b78fee1ebc2f083cf105946d647d896b10fd46ce2bf91a0a363147447e895b10ea068a8d7c657105546b640385eb21d343a44b451ab829205f28d4c779100d469e3c587910c45469648c8884a3471ecc3ed487392d621ca8d0c5d10bf5467e2ad87daa33b0c6c27a80670211466e48b891912bd46661f4919790fa46564bb88bca32717843d7882ca3231f94403518f8346463643e918b92ee21c28c4c14521991c162ee8704a30f15e43ed41ef806207ba8c2c36b0ae605828c1c48921c1460604f9116a2ff199c332855ca2fb1b24392517b8fee45e63dd882ca2af07941a5855d0cce455a8bbc03b019545d64af886b923221aa8b9c09f018545c631c86a6a2df18e437f516d901e1904381516b8cc61c92066c641102903260648005019945a62c1855ca2cf191c3cd51658d7a0b0a8b1c65d048a44da8b0c0e300b61572883c5470a92441a45cc93b1171457e32b8724a2bb173c294515b8f6645662c186a30fb9455e031820ea2ab029413951538006038a469c90d11a5454644a8888a29f1964311514d87e60cb28a3c731228d452e21c801ea293103428b841ea28f1ac437150fb8aee15723f0c04321f51f663ec85490fc1451635e86fca28706640cb801ea28318643924835906a000289fc9531261253e4a78965124d108620686350a2e1082860c1e3218122ae4b188aa90db0584421c84310d9206e303892d12c62472409c8130b46206a217c413085d44f6031855ca277195c35451398cae1a9a4a8c93b12a10ae60f1803d057207ea89bc05d041d24de0078132907f20fc49b489592c6225288ac09309364454136492383c601143258200913324b43724837906e2262451c8a30c0e20fc4915135882a017c2618661087d44ce37d91318d7e1b042db420d8c46007c1068623003e1ef4897c15306c1448e11c81e3225a07fc304860b224544b60018005041e184c139512b8d8609ca894c413008a192c2155127890212b244ec9631139449636186fea247083c0068272a243152c1b04851921a214288fc84f223b254c467511b83c6011432581fea23324c4446c9531119445e3648272a22b1b9444e896312591c162e785750bf11c06380860b0e09444e4298e4792ee21f2075c643102103a6074800d01d535563ba879e9a97391c6a58d4f09ae35526a5c4ed09c2352a886d09107c2427a723c4f309ce136c6b14e45a21a11248554e3b9c7642e271fcae100d6336a71dd0bb0e6242f2164c2c91c7639141678e468593444c71f82c91c79444e16d82c71c95444635282510c720b0a887c0ab0b6d443672b87c31ce1442e3d387cb22130fb44ac895b1181441e2ee85f5105616c426246af928a2372356c6af0c121ab2882c5dd0a1a15d42ae4e35843a084c71a51038bba15fc2fd50e38bbe438a880c09f0542030a87fc46508aa157287ec6c90e4d1b2e365827288fb1fec3fc862288ef11f42a38476a1f7104c2918647085d2a8e06b8aa2a1f31b1c36285b6a1ef16140bf4aa381b62a8a87ac58503011a16488868392d623ea300c6850c021a0a879c5c70a3643c60d090ef91fa256c43a50ed8b8206842f490eb90e643a64b5891091eb120424f4841908223d2873c57d0bba13dc87085a10bed14ee2a0853b104143961dd83a2a1c710d426550e1886a177427b84c6a1bf1fdc417472b8fe22062394c72b0c261ca286ec5db0ae604ec1b581b321b7058486cc87d12ee218a86bc37d0b0e060286ac821073f221448c897e83071b342db41798306152c0bc439d873e16d41ce4191829606440e250d38c761a92868c31b09da02ec08350cf8de21be431150cd832a06fa865ca171426188a864c5d50ac216ec2f550c78b7a13ac24f50c58baa13d42b685ee813b027405085b6a187187430590c18082080a85fc1db03dd) (ReplayFast.packedGroup 6 0xcbc6198c7b062a32ae95080c924ee3b72649c67520d1324626788ed18f614a42e885db18664a1c27d8c911926329c64f831501b210cc240927325d9324606485290ba24a1c4768c7b0bba06a461983151956324464792b981b202ec19280e91ced32ae18a806d19560364975810911b6256c42b4c978a52174494385dd2542325a655d2a1195536964768c7b0a5230cc1e392b9062a0cbc06492d31b4a327a969c0c9062a0da48858edd0cea02ec64e52bd992632d433b9068a5730f1c2e885dd0bee061c2ed928709f64ae46538c9f062a03640d8911325d94ae61e385db06d20c5488583ed0cf222f464889772571229e4a288a705e949ce25691cba5f6214a64dc5cb257914a647681870fe230cc9698c7b23964bfc564836702764c0443e897710c621c4939855f0ace32b428687931936172c2945301830e176c0d783c7257632ca939d27302be32b408c924d8af2493297fc8ed18f6472c95d8c8d078e4bf456051cb990a4b4c2c388ed0f660df43ed837d03521de43c98c83239604640ea91aaa5cf1ebc3ed52d3a5ce321295ac3c70f4e0da42ed813b0ae64b4c95a483b8002243441d52e7a5ce322297ec5c1030e49162ed9244a22f079c88b52f98276057a97bc7970c454a2628685d325114b9e4768c7b18660da41e192e6a5cb01a40b052778176328a294c5d3102a14a41d48119034548be21a922e9b4f15640bd49e98f961c2c972895c91db27a44768bd2920324644804da581763b7242ec8c910b923b62ee8c3318f64be48d981c911da0d9c56048ed8ba24be42ee857f2366072463d81950fe20f5c95f81510f6623b41978c33062a17742fb8de10b6e157425a80a700be039a476cc330ba215fc2ee87b3062a033c2fb84cf250e13ec04492f701920424429885912ee251447688c31b4a1d6c93b88169b4b369c6d28e030b6e157405d847f086212b464c52fb92ee23b297ccc7b18664be41b48c88a5f34bd463d838518660bfc192904aa5ef01a40368ac2a5af00cc061512b8bb21e9c96b416383ce44aa0adc1630a66056a97ac5d1253317740e49298a5af1c343a38825225b47b449e49e997a644b41d487f1186631ec96b8c8507ae464c64689e915820d9c90b49e98fe20f5c8c98c8d032a178c0a28587038a1ecc1be836100ba30cc18a89e9064a083c1e28ddd22fd4bce2cc858b03454bc60af92efa47a2302926c50d24994b5e8968c7b075230cc6448c8506d24b5a976c0bb09ae041a975c6790ade01b421984db08a145ee2f183d722f54ba646383eea5af175493489171232231496b52e785fe47d2972c747128725144a1519f8a96467a971c7b10d0e1f5a970c55d0fae1a7421f512da57644b28fac5d523e94b562118524a25b4b548968bd2a5bf0bfc1e283eca5b3204c96c87daa49b1e4c926512d87ae32243f8819507460e840f492bf066e44b40a891e50f660d841be81d8a25b029402e912d226e185c00f52dd917a0fb296dc56724e54b6637986ed24714b5696a8c8ca5af0bfc1f752d598f617641e28c3325a2231448c891724d23212968c36925a14b4e4bb88bd12aa218c1f687cb046a05828fad1f524d14b4617f83eca59f25f4966c945114d4b2e08e81a2a59304ec1e191998bb646624b4c7a70fca0f148ef435b8f920d6c4b452218bb60c1406b922107d54b1e8e988bea1ab176486a52b18ae64ac294ad2950f91477e2ec91dea58b1de440a52c387a64b062f0917aa547142408e92a2a57f178c0a8819503894af605d81a0a577178495052b990fa03640d852b78f1e188a933c5d50b7e1f9493352b590fa25d40d7859910414ace2e288faa563057c8ba87c8a55f0f2c2ee917a86b725ac4ab435986b2156c1ad52ad90f224644b848fb8fca1e9c28485650f0223ea955c5c7023a04ec8df525ba4b61f1286ad0d5035d49f63dd927ca55305242bd817ca4fb178493e52a78b4616941d052a58a124a8e3c0851ca5430f648bd529f835e465e8cb83eca53b177494c529b897603a294cc5810bf54a5e8ca83eaa3cb178c8f248fb8a3a23ec480896b1232255c4bc89710f8a207c3988802a52b1a0c4ab52938f4e47128d6c5d50ad616fc8d652918a12106c28c528f92ae1f22946d1ed12a924164bb89050a854a2e3da87b90c4547d68fa83eca51315ec29452878bba13f42be85f6918f23244635285860a0fb2941c97d25032514479527f8ef248d293ec7eb105949ee0358160a4f302ec0358e04a4ef0ea41f752758ba248d2939c11d02bd49c6064926f81763aaa936c0bb1d4949ae1dc8406a4d315ac2e085eaa4cf20848f785eaa19b178c1ed90cca4cb15bc33987caa4c717641e491dc8bcf15a427785e6a4c314442db525f8cba1aa292ec55d09861ca292dc53d08a148d61dc9234a4b301ac0ae52578e1612c292ac54b249d494e37687ef102146e631f81fca317068c8c591b8a49f178c92752518ad213c42f4524f879a4332926c5d30a51492e2e091e2a40b22f44628977123221f448b9205035d49261e385d90e1a0c1c1f588bd12ee21f44ba81af0a822092923c70d0e8d4576286915ca48b478c09d891b035e221e4648886a4870ebc1df8fbca48316d440a523f8b8215b48f1815f122648f64ad8866a4771b6485d52398f621eb43115199a33206ba91bc96b12d2202291ac7f11029485e1e29216a467)) (q (ReplayFast.packedGroup 6 0x44460a980590ab943ce2e785f6a1db0104295414d829a007a71ad2fb11c525de88886ac92d7175c98b45258a1a14924b2c6312229258e2ea923e92b7175491949598bb6463a4a5c5c7236125162ea92049277142487949398baa43b2497c5bb239124ae1d791ba924313e4917491f8baa49420f7c63703dd24762e691e892331754934490d8bc6483a485c627228d17be10d8e348363176c0d843338baa17ba0f0c1e106650cd60f0833486630784198426d83be09b220ec40d0839107e206841e83db076c0f641f383b607ca256c5d709591476284851c8a33142428c45ed8baa17b2410c5d9104106d62ed81b4835b176c0d641b38bb606ca411c5d91045207e2ec881e904f176441344b38bae12ca258c5d7096112ae2eb84aa895f175c25741f183b607c242dc91910b521e648c887891bf246446f484d92ca2132466c9651199222e4b2888a9213259449748e7928a239a42cc94510b1150e4ad8542920f256c4ac476f92d61dba41ec96b107923964b588e48b3725dc2cd409992ee0262452c977114922ee45d892a91ab22ec46a4485921a12120c7c90d031d21264868848916724ec459486192762182303c9630c0d20d64b1883491c3258c49c476f92961dba303c91d0c0d21be4908606909b247c303459b9212166a41ec90b0b35150e4838542890b2384242418f90de063a04cc84d0131000641e8000907320e400042078ca607760ee82068bcf17542f341af8bb606ba2f4c5d50bd14c8e0a281be904b176441252d58ba64b528d7c5e1235d329e2c38ca6a3570df48d551a18bc24682210c02f084145560f39154a2b70dec8ad513783ca44da8c0c1e7230135563248d548d97079c36550df8bc2437a101c1e3040508060f18200884f104c213442d882610b23bbc5110eed045e289811683fb078c0fe41ff83c607fa0fdc1e303f517f62ee85fc8bf717742fd45f98bba17e22fbc5dd0bed083e0f2820e8a5b143429645278a1a149a295c50d0a55122e20b848a8853104c214442b882610aa263c5df098d17fe2ee85fe887f105421f427383ce09ca264c5df099113162ef84c48997177c26544cd8bbe1332419c5e1106520ae2f0882a905f178441750d78292435a0e1c5e3038506f62f181bc837f178c0df41c18bc60702416c5e1105920c62f08830a57f0f5c95f51938fd6464a93ec3d324f9458e0f29162a2470a7c89141918bc60642990c66b0fb14c7e2c1869d0fb907162f181c4a63b10dc2ae531b89d24c6636c90aea62f06b42cb84aca62b1b647ec4131801e04c2436c86d12354c4e2c1869d0fad4c4694687c8a61f00cc040530d8c2a1a9a96ac50d0f2e4b528d7c7b9235d4c2e3f588eca613177c21a855ca60f0f5c0a8835ca60b17742c184fd0bfd44fe18c8746919f1b9489f88cea3f325c4474c91911d1478e480897091b310cc47a844f11b2239248bd1cd0899219e2ea91e3122e244c48c895b12be219c8fc524b8baa492a46ec9450a7a237422852a38ae6173495151f98ae60db4037867923f143360a290cc8bd717542f55303879243528bac16122ea1f2a980c1c902f94bfe0e491e4a31317740e49188a5d7255c3e252d38bb604ec0d752b989de1d1a8dcc1e323714ad62b8806f21b54a868ca83eca3e704640be48db8fde1fb431148c992b6236a376c6f30dd9221644291f307cd21ee464887aa4e7067408151f9992e0582376c6ed0c4547762e8928692eb25dc2ec89751041254e2ee91a0915b254c45651b3a3361f2a8bcc0bb1c1943762ec91dc9b4b47e4299853121a9329e3d98c9386fa1f7a476c5e307ba45e246bd2fb11ad146e284851a90fb02ec0d24529817613ac77c432791da06a429485dd10fa0c9c0e791b2958719d418b83c3194d149629284230dfd23ce97883ee864f437463d887d11da14a42e885dd030e23cc6d290dd0a5223b40d485d118f621f40c388f31586495c2be85dd064e1ab46198c93254232e2561c2ff186523ce61988f303520f1c939831724ae32ac2af857d02762b0c5665273996a4ad456550dd986631ec43e88ed0a5217442ee81a9250e495c2a4927307861fc46448ac1191a31f4415806f0e42437494fc0dd190149ce29488ed0352174443e92570abe4a1c6198c7b11e60bfc6448ac3878e442c95a86791585495e2ee81cf0bf523ce1b48367159921f6294887d11e5449e95d8c8c91e717749508c8c90fb14a42ee85810ba217dc63d88ed18660f1c18a88f309ee21f2479cc3318f614a42c088f30bba23b4893832f062a495c1b287b302921f7c3ed8de10f22157432d86a8a4af0df48255127878e16042e885dd0bee13ec17f887d830e176c893897710fa035c0d8512790a6320463f80d925d932ae2ed929e994f176c1f688bd118225dc4ad887d12b206bc64bc5410f95324643988be91e714a42c085dd0ba2325c1978c3318f60c5447681870bee32444798caa992f23b429485d118f616042ee85f7035230cc27d80c9192e329c64f83152571325e29485810ba217742fb88ed030e31ec64888f30ade325a479c52f0a66133c2ed8c33078e06bc43e888312ee251445e88f3224e0c54197927309ee4af465a8ca701b2495a95ec36907d949ce61983150d5a4b4495e5127878e14bc26785db09f64b446538c9f01b2449a6d2d2a11979324629485810bba17442fb8da51922) (q (ReplayFast.packedGroup 6 0x526e0a883770f660f44a4d8360a93f2b04488868302a20ddc3d983d106c2171c08e851d29371de43ec83d107724afc8b18402909b2d144268c83190a43244888c8b15824dd6341949a909b320c560949d158e2d14642811d0b8e492c488891b0d06217428e877917a6213427a949f26ea4afaa4fc06900d630cc8ad8c94909b31ec925891117a6171c08e86830a3a146c31a840d122a250c48d885d121e1dfc8f687bf236e4afc0678c8d13ce13d43f2870d0612207c3a281090e8e1eac369806900d6213434047098e1221baa4ec1a903a1526e9518c88a9331d6c2fb5497a77e12c2a4ac5a10bed524ea468812a40b24444898683119248f490252e586da4b92a48c09f04e5523e02b930ea91b1d643ec548b807210baa44c4170b6d521e1b98323080552160368108a907246c42e8108a4130f2490454818b7617a2a3fce47121e247a973c13b0fca1e9c9cd471d86ee1eec38e92e6a8fb0c2406b8108a8f719ac3a354798ab60712a3bc82d10624b9c3ef87f50fe6195c31d8622a8eb1b3413954738d9a02ac139547187924b4aa37c03d040551b63d387c8a8d7182c13946918d221a6c31154698c821af4311546590de234c20e416180d251941b6895f10d60582a33d1ed239151961b686750f99500606c9401095d518e35187dea8c3165c251545f81b20412a2ec0d90359516e36c8b48a8b307fc001820ea8af089c8254ac7a8ae2b1c2b68caca8af159c2b08ac8a8ab23544495453a0c6145c7aa5451a44e48744088129289f190c215544d830e06baa25c43f0ab9512606c937ea6af14649ab84a6a88f170c47a93570a315116474897ea85b241c46485430f96114409b83652859510e4388e4725f65026a0481aca8834bb439a84a2a87f035c0d844538a2e114aa1ec05f087d50ee30a879aa873191c21354378db23c02a1ad0eb0bd550ce90d85ea8ee71dcc3cd54318de610aaa17c09b018550b60338180a85705240c05429886a13129a5c87323a64d2aa13c5950945509648388c924d1508e0c381a2a84312042cd541f807e10a2a0ec55b02f9506e2c3869f07061f7a9a9c5bb0ac2138c20d9352a8331a7c1c187d8a6b74d6c28e525b8f863eb244cc6071131206e036867924b51ba640d86e8a82f1fac3d7882a8eef0ce43bb4ef381763bcaa0ac5470ab205faa09c6990c454de6464890726f150462c3838302fd503e325842ea81b156c0c0540ba5022452a04c53f0959501e269923ea80b1c2ca01c4b1095e14fca00c59703594ffe21a8502a7fb19ac3a453fb8d7a1bfa8a3c575228d4fe602b8260a7ef15f427e85fea7eb21cc0d053f380ce040a9e9c13b030e4f4a9f8c69f0fb14fbe32b8726a39f106c2e191cf0a354a5694a851ca7db00fc21553eba74625f29f4c13b01b205749f3d23d11e14f962ad81bea7c713e49c253e1878206fa9efc43301b24f744785329a65214729eec8c908a120e645c8838a7b7106408c8526a71b15c43bc852d0832114c9c6844ea7b3082c3de8668a7af00e404153d58f760f7441953d381ae06b29e8c4a3279f239c43b53cd91f2240c8f6887b103e16640d053cb8d461a6421553b78fca1e9c9db53c981924f0636c93c0a6b315c420d811d26b2165c49d53c787b64f0a9e2c083001e04aa9e1c7f710594f0605d8f00a77f4a04441408b80b6022a9dec7f10b6d481628e815d0ef214fc90253bb8fca207a9dcc5410f914ede385881ea76b17442fb53b38b9621cc47281a12763165c24f53afa37a056a9d6c595103d4eae2cc8820a753188c9d3c4870e3613129d2c6b10c4e19fc3728909124d4e8e94084aea7434dec852539f8fca4e763d3881ea737035c1e481b3073e20829ccc03501054e5e00a812aa72b1064239539388a647368e68518a723029488b538f8a8623c644088f112d54e3629f87c302c14e2e01980c7001a020a9c4c7a710414e1e87c84c109154e1621a84c6a7074b8c46d8814a7031e9c933537f886612b29bec7110cfa21364268926a6f700e421453798f024dde339925aa6eb033c9b9c309021105360a9814ca6e325fc9b7d1a503654d769ae88f8a6db15fc2fb50f18b9a047487892a2a6d70f2497e53698276061c0d65367832a07129b2c7e510054d8e2dd878121921a163428518a6c317042f5818726bf243c9aece4703594d6e34189110bd54d6620d851b093a4d5e47388fea6ab12c49418822a6a7146c34189110bd1245e2e1841b122e146a420c841128d4d460a5801ea69f1e9c9a6c7e5104106f60ca81bca6974bcc40353498db21d129a3c5830d4648ce9198478a68b25b440353438c8e10aa3d1c5d10bf91e763d1860d0f394a3e2b387810b8a14748df86830a824a3a9a0c57f0bfd4cfe24084aca67b165c256533ba39a113a99cc3c103894cde3688812a41f172c08e92db0836483a99ac83b10dd4cce96991a512fe4cc63868824a65f18f4215532d8d4211da64bd23d120e15cc64b92daa65715cc08e92a3265346f40ae512f841244ba934d2690f894c9e2e785750bed4c963d387e526051cfe36c873e90bf20d442f5317808a192c10152698a7a1132928c7eb105548fe24084aaa467155c3ee522f808610aa907d1bd0a3548169908450a3d347b493151c98fca498a8ddc63d084d46c63d987dca31f10d423950f38af243ca8a3c5cf0bf5445601a80390a4d) (ReplayFast.packedGroup 6 0x4fd443f550f90fe543605d85cb27e9542e2b9815eaa131654255544589021c2c2519445103d541e320879aa9ff4874a7f9226aa0b433c40b5503832a0742a80d227243a0454a7fc043025553f62d185a507454a363f287c9251a207aa7dc003018953e605d84e7020953de01d803f0a4d42de33990b6a9eb18e41314df9807a37e2a79c09b01cd53c640180bd284d53be2b685eaa9db19fca75c8bb112553a61e68195074107060ca81c0a9cf152c2ac8478a9cb18643cf54e3854a0e8a9adc5bb26b55386a2a841c959f0f340e049398ac2171c27580bb0bd224e4488859711ca1a0c2518acf0a39000605a8000a9bf212449454dd8976140aa6dc09f29b300cc06254d7890212baa6ac6f7102d534e3858824a88f035c1848106a6a3053c9a853e58176511a916c5650ade2baa2fdd3e50bf615242a5922ca7cb16942d183d527ca0f5441654d18f023f72a67cd0f0ce6337aa66c11d1e8d532e0c392d2a9931bdc40954978c321bfa0dac0dd292e06d29abc5c308364d5aa63c79d1fb94fa621993e8a98b1b7c40454c38f0233e2a60d4c1298a530c81382971d81531613b828d05163b12a61c27f05023b3aa60d4c11fe23abc1428fe6a983530475682911fd5530613d82791d6504c60018130a97f0104a5ec649040552ee339912aa42304ec90892d2a9731fb440b54b789f21d9aa5ad28d0f954fa603593e8a967162c2f554b1a3de17a2a57c46b08b21572a56c65b0cb21572a55c4e5239d529e2b085670ac62bb2a4dc63b2935529613f828b205537e632282bb040537d66fa88011bf1528e20d851aa93b478c8c853118fca4c44410519b8f92466c2f454718ae6241c91e87cb0a82057aa35c00504e54dd627d85fca6b30aac0b15333813e51aa995c58d0b164352994c2710c4548162b287810b8a4a5265fc57d0bf532f621a84f908f532d627a85ec992b01fc1bc814921e914a62948c8291630224706484da91611ca38ec3b9293d14a62948ac08e13106c77b452998f614a40e58b450e1232d438e932b17a51c7663d811d0b8e1c7442688b117c62f849ba92a30fca1e9c3c0897911fa4a3c410896d06da0f044038c330752521a458d0f1030e04742e388b10f020f24969887f10e6068405d8ca0916304ec0c38567023a171c65d878528e221fc44088730d0648f40d0851b25b6057405a80bb116121362b3811d0afe47ac1bb87b30ef247c43ef866b0d3e30cc8788bd717aa01a427391ce8e3b213465e91eb0ef243c438e8be4909b325442692af197d32f69578cbc996b072c5ef90f10ef232d493a8cb6996b43c43bc884d23d632d2294c5291581471e1bb87b323e114a69998b4518f614a49ac4ac786da5292294cc85023a2b1c2e383b9238e14a209ac11d1eb104be09a8007025d14a699483d1240a521c29494a718654ca6a519205023a171ca4e83d126ba0ee4a43852918661de403493288a530d94201948710261d6c619836d019214a464f549da93a2f4aa1bc3cb290d48161bb87b323e204742e39204a79b0ee4a435205a40a31f29e4c3b906ee527a9aec11d12c54d663848c86a6672d143848c7b1582321c9998c8aa40b01ac48f84f124094cde2c1869d08e54cce99b933319094cde6428ac706ee1ecc8f8811d0b8e4324a4e891117a61a0c1e881510a3a0d743bc87d90d3e022419b8c7d025e01ac70d5333a1924dd448847098e12320a93fc7a7158b0f2499948fb86721e823f9c00501051c2663d8709168a1fcc56088fb03964cdc3d385650ba2171c08e8ac524fe147434189570f8a19cc5ea857d0bee2f5c27b80bb17b21c2c9e65337958217442e3811d0ace4cac5f0857f26da0ddc3d987df23d6133c33587790a3a23fc4a187f107720f2c40b84030da20bdc3a1870b17b213dc5eb8bd501764d62995c5d1158b49fc87848fba4fa323241cc7c31df91fce5a2883915891c763dd83d3105a1fcc2bf871c907331ec5a28709039620e45e985d9023a171c99588fb19154cae8788779191247ae2bf91a386ee468a878c13b030e159c08e85c72652147447c89031c8e21ec8f581ac99670914194483998f620e464ad2af17c920e663d813b030e176c2b3811d0b8e20e44268cbf0f760f4c41688310b461f8c3838cb3192a13cc035867302ba218c43288691c8e21cc4a181ad034203c43a34cb38b8e14242be85f7194213dc05d8ca9034212042cd8870907320e463d4acf8ef24cda562cacf0e5e1c049e48ac493cf474c403484d8276061c87892a3265603bc9ae483ba7822f5a41cc72f107232ec38080c92782327a41cc72f236e32fc3809277019250dc651470999062b046428c7b168a2b1c426927d023a171c3fe90c91222245434189430a3a146c31a8cb30efa1c243e18c8d09ea491a384d0c912221034489923d10e6243c8f6811d0b8e258c0ad8c970a8204e409e80290cda32344f38709034606841d980af10711c262cc8189103e20ec3844001817602bc20e88d5000132ce6598c88916301a40358371083a233445854a9807a030aa53c11d2192244c91e94a580d2056aa51c13b17a5528633592478612491a03bc077003d527e1e58402a93718e44094cb398f621345a285c7158e49f41bb87b303a20f440a88361040a527c8648ac919660474a4d851d11f222943f883b9032a4afc20183a3019e0bdc135870d05e1)))) (q (q (ReplayFast.packedGroup 6 0x42262a4941ca0a754fc0fe8649102141360f481e506bd3d3682690530a2e3d326d3c5471b4d3d668448f590a2e41fab06c47b08ea18f4217560b80a600cc04256098a12170c41e49b7936e26e400f51cda9ae21043a349e98f4e27a23e6d1cd08991f1e3e385310f99581e2728673239d581694194d693af275c4ec801eabbf051c03a817aa38b1e9c1e391c48b2317648f689050b224e22adac5c3294556860f295b49bbf07946ef41ed845207b2a55c29b2b414a363d3928c90fb172c43e52e58ae64b92a11c56329554e1e2d09386a39f158c8e749178ac6245a910c3c324414d8e36195de8edf15849b1450b8b82508a242c50b0edd104620884849257061c495442d8c8e10b2a47c243291d55660a29558aafb027cabe5545806e5512916c573245924862f0892083df076c0f752b38bb24aca3dac1450f6957562ba95d4aaa71604aa945fb839617eab01c5d126d94b562bb92d4a26b441499384b9226a198427e8726ab2b0dd40a49594aa131c2ca848822ac031f941e38da4abff48a40d8524f8bce13bc417c91512861d223dcc1cd228d1ed60e3924e8e331ee43da922b0e3220ba87dc50d21f512f625e8726abfb16dc9c3c0a7270d57ee3d3835b2321405627584a7202a52029b9c06b26e527be4f689ef14a61b7453855f994021e0450f49edabf21b6436f89ecabf3293c36d89eaabef25e48e98802a88b1354a2255f58aea173c90e5357937226d44d880bd26ad57ce209861f0c1e15ec3cd921c9fe71c942664fe3849e07fa720c5b5102d17be387871514e508d611a8ff30bde3f8c1138e40a9cf539c87a55f1904257be2a081aeabdb07ac7f582992acd0e5e1cb85b6abd71fc440b55e98bc2143c20a95e38f76578a80ac8e712293fce11a8e4d1fe6085c80a53378826105499b55e78af2149aaf2c5870a1e10543d995e382921572af0c15106c1577e15186feabbb1c347a955db945e106c51855d994aa292420d8a66abaf0daca85534989da4d228c7c4f9231d57562e785268a4702e405d8bd6885b148c2165477800604aaa09c68f2825252e2b3894a901715fc3d79476900b20142c5880aaba71b6c3a255d18b02468294fc5df0bc64a7c06d8bd8ab67061cad951fd8bda47f40d852458b16166492255cf80ce042aa2cc65d047218fca2c55bfab7e36e2ae6c1e903ce0e929acc09f26b1572e02b8080ab9316a42d383430741571e1f691951049558601e9560ab8b18fcae1c03d03fd37666ec82811b7157060068272ab7f0a5c6e955bd8c7e095caddc03703fd56e630986feab6f11bc042476d97fe106c5fd43358eda043419a5175827645d26fac6b10dc9377e32e95b49baf015c1074dd580ae373e32e820e9b9737d46f64dc79b96373c6e382291bad373e10e82131b9d372e6e58ddf0432375268dc5691a3556d610780130c4556ce3f28da4ab63090ca76c0570cc6083a39bc04b03b907b631687370ca253b40f655af8e6e56b6328867eab57061c2e081a0ab53243ca40c5612901569e45d889aa00f198c89b4e618b0e1f7a719ce33045a08ac7304e33a00e08dc71955a5804e42faad1c6c305464552ad0c6332b36567e88c86e4ab3b194431694ed2b3700ac85f559988c644a2acbc715104556562c081cd02f9549e0199526ab271af437d55918af2174c3c9921cab1f1c7c21d84c4ab1b10c438384cca467160c919545f89ae517aac5c51d21de326a9abc56326ad562608980a3003d544e2b49512ab0f15a419954258ade19cca1244ab92fa25fc940921b095614bc2f44ff19d9e3fc414d904eab0b1a643ee5583807218f4234842aab031b0c32282a70dfd55fe33a867318ad55f615294a8aaf726f433989b0aaf30c74aae5577854653f2a8cc56b2a320ccaabac94312295466a8c89149fbf002400b80c29c7b190c32388129c5b30fc3398c36846b38f4114821d046a38b271ecfdf045e086471e5571aae255cc82a4fdf9fbe38baab9cff7052e3b72ab8d56f200a0a34776556f85160a4475c556d813e454e8a980c4810f00d4043556b898e1c9aab4d5691fde3b2c14b9032aad35554142827f1d715556aaa90049fd755a47f58ec505063aca7f5c2891fd555a67749003050240c2ab3d567050a0a5c7f655679d9209fc75b5565800a00540965563836e028c07140cb8032002c06555618c8a07faaafc31d080555761b98402aab7217448d5559838e06faaabc0bb0215555677682812065554e0e68952aaa319240fe554f9d2a09fc7484feb85363faaaa6c03d03f503ae2e9879701d64872aa5cff71d720a5480855499fb20a247ce4fdf84463f7aaa3c56b0cea46cc2f55545849e07eaaa1c0150265550604e94f7018554fe32281fc834f00ec099419f833e16340d3553d8ad617aaa9dc5d30de61e5c4085539895e54de2c485e8aa6b1a8465e55338b7a17a2a98c5bd09d217a2a97c0e12a5b037c00f552b81923aaaa94c03f2a4f026c0625525813e0312a91c76909fe54863b484bb0ec1547e0f281e304c55476020852caa370104022852690bf185c30d872683171844004862102561e6c9134123804a4b4c0d98593030e06340c580490a86048c207885eaa33250c3a25517aa2e1b6c36c8c7eaa2f33ac36e8c8aaa2b0ec40d255138b7e17a2a88c1e903ce0e722c7c883250222042ed80d90866150c2c784aca7eb) (q (ReplayFast.packedGroup 6 0x1e74a6880b2922f13944ab40b395862da46838cdd0b0202cc686867309ca106c2b287bf0292581c48b811902f605f41bc86ad26f63f12059ccdd083616040c38565029202cc1b2817d023202ec49d40b3830e530c95d8d15078e1e9c3c1877d143228742e185652a1a588c8ef83e9027e05043f488bd117e23048f68873120e20940d181a50f96194408f80b32669543666e92bb08360eac645950d18860de418f969eaa1b345466e867905fe58aa561cac32a1a33fc5b08adb030e0ebc1b592c8a7a302ec9e8887caa1b2b0cb878b6915c604740c3813b2bae54344324ac3ae262b0c5b083af192a5c24b8a9717a5763402b8ac7a7078e1f948ef5713958633fab88c6d9175d2b0e561970f8f02530e3df94c6958715943df879d1fba530c5b48187192a310c1b493f715863432b55c5bd0ad617ac48791ed2dc21efc3ce8fdd25765aaab86c36918855c2e39096f4ae130da461d570588365c12b83c85d12055bf61e396fc92af170c20d867312ad5c162b285c30a31443e88785b6ae073b7472880ef1e3d5c0633c962aaa6b01fca9a56ff8a824422b7ec7a72c3614cc88454c3a986341a98ec7bd263949a606c848124d15bee1529172adf3035c1e49614ac9311fcb2456f7a22a05fab7ac7bb10630f6441856f38c86109a4abc56f12ad5bc60a4837902fd5bbe0a4807f06f243dab4fd69f1f554b3e96782f2addb13ec99356cd89da02f4b669174add715f4b74c4f70bed5b6e1cf9388ada344a4b68842aa4d306cc9df96da92af146447f86830d5e255c93456e78cea1f1a884d1090f91443e3fb910f07465b96366848a91eb135c47a56e3860a041ab70c3c7269d4a8618292a0adbf1c1c41856dd8f0257dab6dc4d709595b66b6184a4a893139c2409448a2bb15d48ae563fac7e3432b6bc57d086a13dc23a56d58276465a8a5c41522955b4e273810aada3190c15f56cf875a3232b66c10711d7217447556cb90a60422a51c4ed0612210248bc5c30ce6528c48b86830a7a255c93256c98aea53dcb4256238f4e588a426c4f7086a15f4426962cad8f019cb1656918cd658b2b13c36b0ae61e9c1e39690a2eb13b405e86dd09452376889810690d345d446e8868a20f1c8427d9375220e17da29ac5db0902036426b9627035a14d441e887ead8b01ac70656c388321de4afa56c184ee4012b5fc6390d495af617f830718d55aee3c08806a30b0f249a7415f8f2e489a091c36b027615cc2ed87a7078e1f94410961712f625fc4aa8863234a1f248c2815f0f02048a8cbc305232d585e72391ed2c2d20663cb86f310315ae697d84b2ad6f19cc2728746ad6b1faca6a56b3807a597aa1dc60928755ac6307861f0f355abe30786170d4d59c63049670ad5b183c30b86a4ad571e046804ff38c2e105430d84171fe55aa620d8cd6a52b159494a56a781365a9602980e2ad47530c7ee56a180da2ad2a07c045281d5a7e2148427225200e431e8268ad3b01b4733569b80d638aab4cc0891c555a5e71e8426ad2b010410056938c824d8ab48c7c912aa391c8f693ab25a55a3e23786acad1b0104b31568b8136038ab44c7bd0f6e433ab3cc6732cf15a1e09d939aad0b15d48ae93432ba95a0e107806106b95a062319115085559fe36e8313017a3b621f9c3f31f8110e621c90faa92f1834a4b44a783d20cdc10644a189421624253567da3da4e22b3dc4870b6d59e6184912aace759cc32185b70ff61beab3bc72f0cea38b2997c461265d05862b9813b02c159d608a83a0a54b159495256738c861b0437d56718c261beab37c5490a960d72b36c60b0c321e6ab35c0d90959599e0298080abef1f94afb4fad9f5a3d0c0ac8e26acbb597456e565bacce596a1a8c13b28b90d3e1a8834f0ab957deafb934eacd31dd4b2256678c1a186437d56658aee54d2b31c645040558ee3d383c92c75598613783a2acbf1924100565d86da30f2b2dc6410f315966819902b05163fbab2bc3f51f7959562ef843521f5594e42c8102aca30f3c86f503fa07e09a29fcc32108051bbe3778622a2431524890503fa7f2020a81dd03f2075593e06b82fb020d59363c086df26c9592e36f80bd09454ffe23c93ff08ed592606784ccac8f09ac1d1560988364292342c0570109123e8e986830b9215943c08519091e5822271c4e308361a142f456458c921e6ab21c4c9099a10d4283510f8bc21fdc88783a2ac830db461f563f8f0233ea247c48f100558f609d92e4a9e3474c47285c90dbe53c23b9c7730f360ce41d054e58c165392292c5770a4958ee9228820ac7316640d8560786ca06040be8cff00ce0464b035633a22a05ea950c3c525424d3a420c70f2c6621043a25637860e1e9c38683c52b8d58d6276870f2c6621049a456338e1e535ab18d2c707d558be001800501c558b62be84f723ad465e06b83c3232e06cab15c3c72c3614cc8855629862a0c3c6195627890203640d693bf0959589696383eeac470f1c8cc96218b32477ab0fc809284f162ca13561d8f7a10ec882561b8f4e0f1c1f68cab117a16644ba40778d2215f427b843508e611ec01c8076ac331b644025617a712166496956159c8e47b40d88599271145d62b99174ac2723a44a35611999e1e04663503fa05a1f0c81f560f882a143c2ae541d8dba1d1276dd1710c7256e20a1cedb0a2e3a1a08bc143022d) (ReplayFast.packedGroup 6 0x391ca01500b862a5212297c88320164a0429784b0af6f17b419985892f6d5efe2df85ecaef7137c9dfd33d121e4efa9c3c011002e038a0cbc5b3270d045e0cb8116ac031584bbd47778f6e1ddaadac5632b69577e2c295dea5c34b8c970558b8b8e562aaa0c50d2a81062e00d818a903715bc40d53798ac64de2a28c5d328a14e4e2df96008b1f136c2c749658ac64e4a46cc4d111b1077e0ef8964af7b1a343eb57af8af25ebabddc90f2a6f0f24a9b57af8f26468abd6c0e91e6159ae1e4870d2f5d58e6331917cab53137cbd895a8a65713d465a932b066554de72396392f594efe06c84df2a6e0ccc2c685890a5e06c49df966aaf730294b0f57b78a66509ab1cc0d72c715ed62c685eca84f0364a1384aea803036426f95370bda0f0448788331c8e4bec3839400914f229c44157b3848a0cb2995c5330a624caabd8c4df267914ee0d881b30b3214eaac3c4f12b0d54de26f85ed267a243a4b5c4df01b215a448f8433121e54dc97d896a9af7137c6bd49e78b32279c45f497592ea22f2bd7c90f2967391c8f68823104a1664af7495b878e22f4462895b23da486ca59853aaf5b47b472383c90a764822759c2951d655eae3d887deaf53243c2f657a7a82609a262ac06b18a95e9632087a0894f0ce425357a38fca202273dce7b01f63c72acbc3c92b2d5e864a68786aa13209429e9508ab2f1f94acb936f12fe14cc90d93b8a6df565c4bf80dd26dd49161e4870d248a208c4bf921b234a53bc2c692d2af3f1b6c404579d8792565abcdc0130032105407184c6af331a4c3ec533da5f6391c06c81b3036214fc99e5797827606cabcac0d7060a0bcabc9c36b15ad5e461b58ae48247491409d856b0f4e585c09156e381ae5b8a344c6950d115e3e1b2835c8d131a243114cab827632aaa44c50f29115e36142902aaf171e941b05789861e041ab73c3692dcd5e1e27a8332ab9f02b4ae7578589e213d468f4e459c8a42e2bc1c5bf2321045e19b8116af034444042577f80ea43dabbed0e910115dee2dd8518aef3019c0bf57778d4211cabbac32104e5501606c9404aedf0c2406b83c90e1a0bcaa00d76f28015dce4668926a803137ca00540381b2500abb8c36d2a8d5076189941ca6ef01ac9bb576f8a7e12c2bb6c06b02115dae03396f0aa6f220c7239281121e54dc25657698bbe563c930576783620bcc9668882aecb137c2de85e9121e391c97d9408a4c3188c23e9260aec716342f454098902408606c9408a017220c7239281121e54e2734ce692016085c810524f8ce6493aa1ac5c1286a56aabb0c43b0ab95d7ea5686a6aebb010c23a540d8a925032badc70b16e15d6608e851caeaf047466357558012006c0955753a44e14b42bb91288e331c6441657518c8610baba7c3bb1f795d368ef91afae7a0fa2869d1af2d7e434c408442d808610b2ba5c94507d55d261b58a82ae8f151c26349339f4e0f947de48b9917224ca95cc67325715d162939343244d501e2199587121e4beca035433a8662312ba1c04103f55c662b59718ae8316140948424ae3322f446291ed24365c62b9fc1e903ca0d8ab9ec8bf10e64bcab9dc3170cea58aab9cd5750e8d5cde3bc915cae6b047c99a57338f1e1dda900c3c32401255e09d8956ae63168c416572f833a3aaab96c3c903615cae21984d1089d5ca6321864124395c9e1e48fc0a84f23dc44381aca64b04ec99253cfae4a5c549e79426ae4b1734b9253038f4e4c0ab92c3b10dbe5c54b91d2ad10115c863bc852aa54b4d3c8e092a4a1b704ec86d81ac922f1e0448b571f87d65c7664881a4927702ec20d893aae372eac5c4841b172d5c66a599388ae2f16240d2494d8c0e2532b8ac5cb017e0692b89d1130211237646e81b0ae1f13c4085570987864bf2b61c62d03e558c618d9630ad4703640748f16ad3f02e40d25237a46e22fab0fc05d01c55346a7b80c4a85b1274b618802884b109488a94f72a36011a914d229035d441e883872109f616842d184c50aae20aa964c6d90b9a02ec27681a510ee21ec47389732c3d4aa61d78187259127fe13983a68247243ca6890d4816702cc67587bf2d3e5b844bf921b13fe5434091879d2d45048eb70897f24365434501812315ba25e4439970906ca4aa45b1811928595c26b70897f24365434b8a83af16c554362b593b893ff5a7c05989ff0b025b844bc88732a1a0d940a4817d02322d74a16c187075e50b2a86d50d2e295aae08c92a58b8a4a924ffd14713fe1e044959627150527fe4ff812315b55a7e95d80b319d9588e1b59210ac0f07dc326550d875e2d72a68c58d0bd550b62e681a2a77316fc2f5519b8ad6466a655c3c3060e32aa974d2e912c1459e29993b8891b149c8b39226816712342e492bb016650b4a61c18728870ebc910542d96c615ac2f5890f23da5b845b540b3a28e02ca907c3c307d52b0e1e181b0943b3e9c71582271ef9286606c848128860692246c48d0166451c6834539830e4882059c0b32d5614e24abc187078606ba29cc0b3091b16f42b585eb121e4aec68a83c701ae5852059c0b31586255c5b08187075e33e466a97170ade27fc2e485db0f4e048c1e387e52dc24714b8a8adb21aa25e44bd87c30b0214e429f91d3107a50b4246880892af33fc059cac30f7e1e7405994d10aca2da466e8ae306d604ec90740b38f7e))) (q (ReplayFast.packedGroup 6 0x4ec1b5961ab12f216c46258958c7a1f5ac49c583261162462c1847ab11f12ec39455e78c925a541ce94fd0eea248caf357f581ae5fd2bafc63f2ebd5f263249694ae631ebcb98910283d307a40f283589fc318acbe44e69832a1fdc1ed83a28e871b643a141eb83d63f841118e6883d707ac1178e68b11b0f1c09d9268a5db120497684acb07f1e9c4125023a0460bac79852018e1a60fc900482f863632d427a882eb1174264819988985be406a949c5c50f024a4ac43c7e5075a4a5c9c45885a28e05bc8ae584b8f660df42c38ca730961f6ac41c3c924c60e7ca26588180fe43d2a06d089281a046403391cea75f0d9c08e806f275d44fe33a913ea3ef47dc925587f81de05724f4c4e113d161f608c915c893b2fa420d8bee889b1274398844cb0eb61d45fb587babf2285ac3cc0a701cd61deaed8a28a23f447c06055e38bc2578a7f3c2891fcd5846b088ccc80b3116c02c843eb0eb1e045f7563fac7e342aaffc305030e035caff576b8176326c08181192ed546661e381870fca0ebc8ef8541233161ce05d8e82af0302ec03584e71c1147fe86b814906fa47fc01a87b30b021774881941b260a167cbc05719ae320faa8b4c6a90d4e1ecc8b444118342326c0578410b0e341ec8028215203561be84d87c3212561b612891b8b0d701d403d9661803e450cb30586989ce259620d8964b0cf1c6ca1441b58866136c0da586589c2500ac31c1c9304561860dd80e88c53009431484490a2e107cc2fd7730d0161760ba81690ab94546013873722a242fac0cc24d3031616e1569544b0b318cc14d959a959f072c56753eb8e2a036c9f5881ea8c30ebc2e680bb2f4625c443c88e928c20692c2bc70b09c21f949a4893d247f4bec8f6923f0a7a207ac2ac3770f660d72c29c14906b95e7e2e683b12f3d61461e4938082470f24091584fa356435c01a8132b09b1ecc1e5838102920d742c391a3194e612e31d88fab0930f2c202584783a21012b8ac3b12e29562632b87250c161a9a0e1d58903856116099817eb0870ef49fc50dd8fca43728c9c3db232550ce3d397b6a70315ac9c0494da8660faa3c4c62f129a1e2278bc0dd03aa3c5ac20c187075e48a2c1fd4b311795cee1b4973a906757f4419583d860e52eac1dc36b2c6d60e6031820ea7571ebc9e3495b8f5e20c24a2c8bd12b625148f68531275560de38694b2b06b20543ec87db0cb2236ac19c14700ea43d2c18c7a706d6477ac17d097200a0a0c819582d8ba260ae37b98298fe20eec40b5745a22a5d12c13c5cf222a5a12b50c6390fb15196206946498ab197489b4aeb95d601a462a4aebad422baa223c493088e1072c12c461084d608e2c085feb0431ab431d833f0eea1a9ca5685770f3d607e13a86feb03b1d74a5786aca2af0d248ab581b8292161498e5819855a07f2c0bc093302b1adc1365813a23207cac04c4693011604600680050109603e0798e96aacf003400280809fd73facab3829d050e3ab2399c7331be91f563ea846b0d5907c631681f0b01b54a4a938474b01716d40e24959878e2562c04c63d0d5549ee2b8927ab00f16148a5801f00ea11d2420c6d9060e2102a04c1cd25394ebe9d795b4a5bb4bec7238187281104861e39537060a4b72086c10d0241601610b8227202d600e72f8449211d600621b8478afff160c2bf8506affb121c26657fb801e0054073522b8cc603a442f87290e4e23b4305922aaff3126ca555171ace245c2bfbc5bb0b7a17045c7535f830e4d7c2f651fd830e47f2bfac18707925d9abf9c4eb017a5fc6be797efaab6041a8d4d1a922b9156e1ed81952786437c2ad9391038956262c38381030205f402980352b115fb601b96778c7e08026fbc5130a1a04ca6f9cdf31bca1f0c6fb4e2dacee38b433c8cd8afd741a43e19070ac6715ec0949632a56f174ca9d92b71021112e313865308961ce433f57e984b205c404057e789be5efabf2c05301063fc600280e69d673fc4759510f87b606543fb85e1221d51e6afe9478afc714cc29f8450afc301b42738e6a82af15c429f815708a110962bb8424afbf073429449758fca0f1c0c383af24520fac2a08974866715ac19957dda5f647b494157db8b8a0ebcbb157d98ae60dac3e4573782325cdabccc7b10f5a188c8d397988d7f1b0c35f83a2afaf1314264843d01c55f562c387daabcf1e84af3879aa00708a4acd4ff1a0063fc4145828d1dd13fc68018ed9052e3fc2801c29905360a3c7674eb3a0063acc757829d1fe13ace1498eb2a0073fd475b82912005512e8bf944aafa71fac90657d1a5f6391c81057cf8b7a13ac2f644af8902135c06d84af25db472c9764113822604aabe6c50d0a221e82bdbc3c526615ed60e4814503794dce2799372aedb0f6440553ad89e25db2941c4b1095e14f49d644b3904a4a0c25955c78e2a0f1418295c6a90b137ca01890f2f6a5eda413c1b3036214fc2a085970b3212cc9418826a883137cbd8852f121e5212a13c48109ae03642e580bb030e06b4a13887f1106239442c9440af97008c313849b2f93112420e5785854e598a68ed7851a3a13cc69f57c78d864552be2c11d24215f0e2e085eaa4db032493657c18e163c52b41c3590c2a1edcb415763823a256229dc3c70a7541360a487b306fa413229dd1ed1c8e14eaa42c1b3036214ccbb15403a5f6) (q (ReplayFast.packedGroup 6 0x51bc1088021008a00dc7428fa31c4e61b411c824d1d3e642c7e98fad1f0e194c0258071108a3eae44a87369d3f0a2479b8f951f2e3e447bf84492f9605640258e9991aa212c0384e85842209d474297d11d4a3a7c6fe986d047209343188ea31d263a64224865300960564423c071108e212c46688bb083a1b7433f4fa9b2063a6c74a82871d493b6e3ac916e95df3b6c57798ff04ea3ea4aa28e279c4e0a247104fa995de63fc13a86451c563e1601b8fe29e8700e4a274aef95de3b6e7ce82811ef92e3e5c78f73052e3e4a5c7c28505023dda577d8ff04ea641ca078b8f0f7e2bbc1428edb32063ecc3228f43008252fc0ff8fbb042208e412886351f0a3ebc7db4f4395de0a1476d990300ce63fc13a8f3d323e3ea40bc99189db72bbc5c79907281e63fc13a86251db61914c0c8f4330da1f627a1c645101e1c0c30cc6190f413b6e14487bf281e008c03382751f8e3b6c324981930da55447d68fd33216084411c862b1f0e194c025868129be01c276dc2891e86503c7e398fd1fad189613a862495df641ca0798ff04ea2bbc312d4bf21821894322925a95df3eac7c88edb320e503c7ca8b8f0f7e008c03398ff04ea3cdc0bc81591f8a5dcc5778f9a9f8b503c7ca8f99322618c4c369551042208e4c2f4fab9db663fc13a824d07f20c9276dd8ff04ea640cc8f9907281e3e547d58f9b0c6a640c3228b8f0f7e63fc13a8edb008207fc108823904a23dfc7cb8faf8ca61124ad34edb9f523e4c0338f3702f23b6a7d5cf933206019cc7f82751f892e3ec83806731fe09d4aa48fab1f5e3e4c5c78f9b1f8b52fcc8f8f3702f23ea476dc19d02b263da5c7cfab04ea63fcc8395491f5e3e4ca078f950c8a3b6c7c8824d2d2a3cdc0ce8517171d3b6e13a98ff2a923eac76d8f970f8664327d7d40f1f2a3b6c7cb864500ce4304c0c991d1e6e05e47c88f9b0a2e05643e18afc9f5709d4c7f95491db61914c83940f00ce0a14c8a8faf1f663f247e290c130323cfc0bc8fab02b21f0cc8d591f849a54fac8ec645321d3ebe13a98ff2a921914c8390c11f5d569e39b95a70d013ebe7d78f469db71d641288edab23702f45794faf850a191403398fd1f7660640bc8faf32330564c8bc0bd01722a22577c517017a2bbac89c06702f23e6479b8f9b1f223e540ac849b0a2e2bba92dc27530da008c020925b03f6084411c985f05123f4c7e3990b1f0e194c3408927119a02f420e585f9f323e5c7ca8f7f2f961124329985eb20f641cc899549322b192413a990f1f3a0a147de59138c9263fc13a857903fa61b412699118f661f7ac87c80f2cda1c0ac86c0b9017a2e52c84c24d0fb1641ec84990731fd642e7e984491f8d641e13a80bd01fa641c2e997532182192c96a921d2b2235442bd806b15e56426c7f827524b65d4c2e980fd320f5524380875b1fa1496e13a990724b53ede7cb82851f6d3ea67c882851f51496e02090c10c7e19140fd824d24b5641e020827505123e6c860863f03f63e5c12699058f863e4292dcfd724b63f4ac81d9031f320a147dc5903853a0a247c959019faa1f0c7d857738c8a203caa887010e06084439786192cda1e843df869f0a2a5dcc7cb58ffb1f63aac7d3827b1f395dce3158449083e5dcc30058fd8a2e02e45c7c0bd171d63ee13a80c8b1f309d47d180c92fa13e8e7d1829505123e327d1cf9904f63e8ac7bc0bd15115f4674b8ea504fa3a52434c13b0ae60dac33984f300d621a493d571781b2061c05c830f020e214c42a97d110e65c5ab11c3c32c455f8ebf1927aa51f047494758f5862a318ac79c187287d5d2e0c383af0b825d2ac78d11b0a5563be0e49146b1db0f1ca595283910e2604441928101b21c2c94158ebb14e0e7c93158e98afa13dca4a9428b1cf0dd40e68408a8c7160c3d9837b28c5515631b841f28aa07bac72c31d2cba3412c71c05d01cd5476022951cb1c30ef4a6a58df83b207540a29366b1bb14342bc83770aba0d843ef865b0d3e44dac6dc06b09b604129a8d3510ab963661ba87bb06c1635e1e39886b1ab02f436f84a0b1a710cc26d84b0a6ab1c549aa564b8902592a259c7150866120425953118aca1e043d39310b1a3061c91483eb0a8222f445f91ed10e64bcc41054c58b9a0ec4a6258cf8b8202e418798a0b19b047428d58cb8ba649343c995911022010ca2758c9878e4bf2b6cc78126b547e63d793c290f747e4404480590ee21ec4738973101220142ca96d8b18f06542db57598b8e5d62aebc36b22ce575a9a2c8fd0b324d12977d2ef02b563161d783eeb18702ec2e7857510fa21d491e815d0232609cb648e06b18302ec96e885328bd5ba62e785752dd162fe0ec8fbcb17b00cc04198bb801a03129e9ce4727a562e640084a0b16f171c08e81a0b16b072c4a9538d8b9602ec47a4157a71a04640ad815d0f86055ac59c5d30b6d4e4e0c39392b1634ab448e58af8b0217442fb87932b2249340949885265e1f62c56c187078e0ebc0d288711c8e47b4a268541269962ae220841b09ce3a84a0f8fc2a11305e4844846f1cc150363ec97d50cd65032c54c07902fd629e06b972cb14b046464d58a380ce5042c50d7ef0bd95de61f7810906ca5de2c4fc0b92dc750fc88996e29433061c05d84d71431627696e8870aa2b02e4a8a543f878650fab87c06b2e1d626e0678102b133) (ReplayFast.packedGroup 6 0x323a9dbc32b1f4d4cee4008744a4874a5c4114ea3997e4cec75185d1276e490c9efd2711941490e63d93b70ba2490a9e2c36b251d4ede39785d10e022d5498a8b48a6774cec9fb8b50a7471e9cae35383878e3a7a99dd3f724e23272751cea318f94b6e386939ea4bf4edc240870b288a615c4be80f127453a8e92f8b490afa254c1ef8b551d461c04959d31516a149ee36c926ca4bf03242be895307be3a8c755870101763f64a8b8c9ca4b7047495952598192148c7555255823a473e0978f46991f2d1c9388c8ea31b13ec2ff5177a4aa254a8b7c5c70ae24cecc664845908a2d122c7c58f0a86164ca2e5149830e44f6c4e8c9a9f5715fc94384fd0d3a47c42e787d90aae3eaa7f1c57124b13f86219988c9faf0f0c74f4fd387ba437a7e4c0d909b610cc09d93e724f53f1e753937b02f13f1605d8e729f6f546ca5e4fb38ae201ac9ef4fad86d63a7a7d5c4733122191ca454fa9a27a512a3e6c5630836134421987cc9f47047403595b52e0e555a79bc18701ae3cda7cfc18712953e6e00497552d093e5e993915d2bea010c9974f95830e142c8c681ae9f2743ac43e418383060e9a7c8c24b1ba93e3e3d886870fbd3e363d887ad1f053e2642e94f89f071da4a3487669f0300d49e24f7f877261227bacb4708362d227b9d21325b53dc60148fe09e6f0c2405d88dc896301ac21980db09b604248e584b09e1b14cc2f44f0b88362362753c04308513a8e9fb92870b9e14a274fc1870ace5f1274ed5910f26174c71e93829d2b13e4a144e9380de04748e74e8580da170cc344e27aa7e55444094e2183962f4a70fd4032d9538760e591e492a315b4034830109be036c084885310b24bec48a9538929f171cbb141b5830e06d246acb51193a3294468c5cb1431211608e8c828f0f073c8a3462989fa4c9a312c30501b6181621992ec8c030c1438a84ae883f1af43a786fe866b5f5c074402f8c7a4fb2012ce271efa00944258fca804b389c7be802f004a0a2413a833501923a8a19ac02505121b4413a833530da5f4219ac2751f6d0ae62bd921c805f389c7be802f08920cd401282890da209d4c7c985b019237f2017c335004a0a2413e8e27005e107c7ba82b91d2d107e0178335004a235414482750572107c74e83f10649107e16d82e305c23a4c75390071ce500be01282891c4e09d401780210052107c42286011d2250bc16e8f0a8c03107c4228289049e0b74312441f851209f47ba8e23047a1e1c16e8f80805f0094144827d1c4e09d420f86050ca600bc7ba8e971f0200f411d823d297a3e7c3008e22805f107c3298605004a0a247138275108a235412682391f063a4c01e94bd005e3e22300c02f1f49107e1088631004a0a2413e8e2704ea234420f86011eea3a5c3c38f81007a189411d94bd1f3e3e943e186290d023eb479c460191a2107c012828904ea235411c8e930c023c3246ace271ef9234601282891c4e09d416e8e8511a208e40648e9091a303247494845908a387c11c8e1c908b090c1278f708f0f09d47ba8e971e2200dca17441f84220094144827d1c4e0b7420f86251f4e093c7be462584ea38746fe8e0f0c0300f4a17441f883e3eac492441f8c6219fc36e8fe11f56232a19ac025050e3ef2017c7c30c6200a411b802f083a1b7c36e8787129e1802017c8d111a6254449487870db61802012ce270da209d47b98e9f1f2200947d48f93007a0a4c7c6824d03f5009674f8f9111aa3e5431886251c4e3dcc3688275108a00bc129824d04aa38847d18f8d1f2e0094be8841f1f6500be7cd8631088207ec15c81fd008200dc74a863f1e6e388424d8f97005e232c4558f9b1872088c7bf833d066a3e3a74fc8d50c4a389c7b9827506ca3a7c0fd81fd008200dc31f8f371c42539c7cb823702b22ac274fce271ee61b444228e271ee63a7c7c982931f1a09447cb88d5049e18941b286d11f364d1c40087c31026344274fc21111aa3e5431886250882389c7b986d104ea3a14422986d30b608e47cd8f971c423dfc3e1865330be1a043148e95083f249c79b803d083d3a1636898f8805f00bc8a448d59c4e3dcc425c275262d18967138f7304ea189498b8f948c4b1b447138f731d0a212c74f8211049a09447cb862704723dfc3298e21089210647c88275108a3e6c46a87c3008218943408e951f5b249c20fc8cd083d3a7e4258e271ee609d474f986d1f2d3a7e7428e211c4e3dcc13a911b1f2a1124aa68e950936334a46acf371c423e440bc815915a9212e7138f730da209d47d197d1007a07ec13a8e271ee61b447d197d1007a3e34a5e8f9b0c5e3a1471082111096430431f864b1f2e3e54224873b083e234c4948fb3320a180220fc0290892107c28a8133002a45da425ce271ee63a147108f37004a44a47ca4025804a084413a8e271ee61b447d197d1007a3e34a5e8f9b0c5e3eb446988d51252212c7d98f9102b23a7c2248f971f6f18fca374fb3842208ec12a8f7f1f2e194c224873b0cfd3eb601282751c4e3dcc3688fa32fa200f4a5e8f9b0c5e45242248f970c7e080a742ce271ee61b4413a80371f5a3e8c7c697d11f6608f47bf82d11d093ece13a8faf806e07ea7d6ce271ee605ae13a954480ab01540b580809f0f00340614f0f848a497a74fc07100923a16a178f0e9c4f0a0c7ce484584ea5544a5f8649297a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac64c57c58dee1d82bd0c9970f022672bbbca670f0229eabb9ca5b0f0229c2b98c781148d501e2f78f14a5d71c3c78a4f358f024baa795c41300161054009857d2df213f4b9844dd81b23caa226c4dd2902244c464891111ca16ec2b484330902106c226940690bf217c4a949e381b23cd24c3c9e3130d5d8e819905504fa425aba6d89707d95cc60408474a4a31e04518485f8a92217c9284f09823a3c22b83d5d5297e57d2975c80723a64baab7cc413082a15f427e9776adb30f7447681513015278e035806913c5138e2b084e2abdb26740358a46a82f27f430d86170e5e1c2c391850321613fae42f941693af57b47f549d38826002c00e80190026274cac889d6ad9708c410f90169f8b03647e24535827614d2b51c6af2e555a5627e9336ac2f174492bc57f24ad4be6209800b003a006400989b72b22270290ad21525f1583e2e89488abff1ecca8754898fe25222af9c4130016007409595d4aba315e43d9960eab67074c05955a7af6e0e7ca1f555b81ce4afaa44c5e3032a5222aa6c56b2db15526005801d02665652a9cc5cf2be5543e2ee857f2c1d54261bb8f7ea9f7095cbf654e78f66178c0a8960ea9bf0f24ad95475830e543ca2654618b5a169c2ae544ba26e0d8288cc6b10c661b8c88c95a4a88b3ac476182831dc5509ebf785e89c83169472053e1aab64eb26becc2f1ae223446be53df849606029dbc5d324393ece09d8fb2a62b0ee41db87008ddf1bd43774f69a11e3da40ce8ef6a567192447d527b8806102c93bc1bb2d4949be14f8f848e330f3c38c5265805a030292cc09b29f653ca46bc13300063fc2256c43308361204b9588d7095948c6473849e9d3b3a742099590a40b4ee4298934c9d3b15e474e51e7a436492a893c225202d44461b9840aa1d71c2c91f50d3860e490a837c7f1319540d62768f3699570cac76e4acba3da5eda4afd27716ad12ce25991268fd71fac869495d830e32aa422d111222a0202291c06b0ce613cc932895d12be1abc43597e2896f033c86844b39916174442284b71596477481a95530b024bd463d85f709f603a41e287a70a462c5c5a38b491696035c2594523860a03241e2852301ae57fc78f83a90eb657aa291c52317b2036c7415035908a2b02565cacb15813a8e1cf98a695972d1497f9553064e31ec5e983050b021e9c0c396f901ae629c4298871110e5dac4c097b7193912de645884515963224aa98c7b029216042ee960306fa1ecc73098af0fb612dc8ee90cd0eba30cc1938b4928720bfc5a68b47159b106c83144b798f60cac40e83051bc2157425b906f0e1a321a565cacd23b62b2c1ef97af0a512b2e5669603099e476c5408327039e43345658ea3257d218e2798f92908b322c43188449c435d64c6689558c6a5e82431d03502aa2d548ed8c89206a48c41b587a707be174417b832b31324dd4ae38bd8908b322c63d8155108a14a471097af079232243d3961712aa218c875836d18662d141e583b9030e2b14a438c86a1d715cc97c97370f9121168a38155108a473a81ad0351c3a31ea81ac3df078a40d4195830507ae417281ac3c5103a17442ee87f107ae4afc0ca8df10b6e029ca3a83a3206a0ea487582ff058e0b34619901d2146082c26090f90e5943ae1e283df20ba0fac19288bd23da4334644836b307e41f416f8241203943362bf8fdb8f661a7c1bd87de896f12dc3944f93878a60f2751c70d0e5e20747518c7b078a0c1c9db81bb0656428cc4790589d4717440e585fd311e3f6a74bc3c520f9387e0e5914699771edc19c835c996f3e4cbe74ca981765f3c875819e994b0dd4a154ca1b1da479a64fc4e129cd32560c38c8f81765b8a374c7450fce1fa43744be38e1a42a25edd1ed25f61c2c270950896ab0f7c0e748d5819e4afa2fdcea3191e2354aa993f70e0217ec5a492b316a917ee064955327ee2f8c9378ca30bf6608c5eb84f72d462f6a5f1cbe30f6a49625f1d3f72aa616041ba8149192a0604619806717c651845ed4be397c6327464cc4d731812f8e06c870b0632138470f4bdb8e0232646548ca491ab323c751858118f623545ed8be312a64f7c64f897497c72f6c63d8be323ba02cca254be381922d2463d83c716a213b4a228b4b09ee0cac65b4bdba9be2f6c2d28cbe97b716044a98bdb304613dc06493df18f60ebc3f2926f17ae327464c8145037e0c6c38583c124852f6e63d8581260a477427e87050bf216941e28bdb075e4bfc5f14bdb98f62f6c65083eb193f3254b144bdb819232ec64f807f17b5328645f8873117a47b49a793891942369e2cc887c993f31ec64f80bb2c520c9474b4bdb819231ec5ed8c9f01760efc74d4bdb97b611d4b068043029205ea5edc7a70ab2369c0c0811906ca4814ba693e117b52356751858112a6323c0648ea311aa43349fb8eab0e023f6405d8b510db22d52866cca3219a2f5a46acc7b11aa2d2465195d119420ebc0598c9f2e620f04aff48d598f632fc2e893f728c2235265bcea11f4202ec18d8b5091ab1c0446a9315169632a693d8ca891ab2d4446a83af196d4c5626b872f25da1c0498a8b54a5db036418d94270a7e4bb2a73c3c72889537e97f8b16a917135436c87e52f461c2c91f8966a8d3238c251546189ee608aa25d30516a55116385928327db036441353e78db213b4a304ea39d46) (q (ReplayFast.packedGroup 6 0x221c0d892bb078e270a076c0191cfe06a400980ed13fa0f7c0d48f1688eb1fc473f89fd09b2137423a8a69137a17043dd940088eb39fc0d484750c36004c00c80e513fa185c06c92ea89bb11d426e44d988ea136426ec61b0c2e1c8c73f81a913fa006400980e501b2501a26cc85f08eb4aec23a89bd1cfe06a44fe800b0032004c52780c501ca0364c3944758c36185c39184750bde39fc0da89fd1e5a1c2c4e18f6d13fa06d473f85ef08ea186c30b87231e5a1c2c0d487bf1e525ab452484d90ce639fc0d489fd0032004c07284dc9e5b3cb44e181a90f7e3cbc7948f6d94aa133c9764f2f8f7e5ab485b8a489e5b1e9c1e394d312fe46949f644758bde27f430d8617146a4aec51e87230e1611d2794d80b039d11d64d7800b003228bc0628474933315ac0c397c3121e391c96545ef933239fc93e85ef13f93c9e05c81069333186c30b927d0e460ee43f88e7f13323c9c53685d12aa6270c40a95f3133e1de48788a66933329a42e89553102a57cc4cc89bd0ef243c452d4f2793fa1c2c73f81a90032004c07297e28bdf17bca424f158b8203741e191fc9e13036c7914a47933a27045318a53148e57b426b8433083645ba779c00b003a04b44ce89c114e2298c08e97ec9d271e0494649d3a17a274c8544e7faab6272a539c36523e514b6095852c93ef104c005801d02565ac429549eb823a4d6a4f2c5d3291127861e2938093b71c541e2882493b328f45338a7b13864f144cf49d38a2e3db24e8d73114850706c6f81c093731c549cf48318772204a1adc7a706b624723d7c3c525251a8eaa995f28957186c30b87272ca111d605d8f02889b15f4209800b082a004c9fb96f909fa11d40e68080836b12ac4e58a17089a27f44e986a3137228f43d791f910622744a8783c10e0e5a5409b89af036a28a24dcca17236e289c351c44d0956285c4fe861b0032185c009881d137227644ed80e513ca17cc35187230e2a037479746a3942e26e44ec89e506ee1a8c0058013089a073404185cf0be6006406284ab01ca27f44ed85d10b4a168c4f089eb07ee39ac06c8e7a93c3186c30f860f076e0ff438187a10ed24fc4335898f135627ec4fb8a011d2627824f5c61b0032100cbba83a293cb006400984ab01ca20744fe871513fa279430d86170e591a8e22689b90c36285cb4a881d0c2e1c8c4ec84ab13fa002c00c801301ca031435189e50e1626f47e28a4e93cb036478a46a38afe104c0058415002607342f986a293b715fc209800b082a004c2679341039a276c351c4730d4611d24edc4d709b629024dcc9b913b327644fe89d301b2004c255801901ca113450b841313b65a5451495db1e51276650b89d90899276e40e89fd0c36185c51a87230e163cca4ecc5dd2bca57ca4dcc44d095627f400c801328120394af989d901b226e40058019018a61cc52549d99356002c2269409003a57cc09680130956006407289fd01b20314c3980d91e1226524e9c9d3142e11344fe89d90e5e274451349d98bba579495d899f14e65a548668a4913ca0d9c7e449d3942e113425589fd13a6276450785dd2bca5a541ef9617133a294c7f08a4693b3113450b89fd0fca0f1caff813726dd274e64f89fc8a1f177420b850f0ba24ef24e8ca170c36185c3d787271061273e0c381b092d70eacb8b495b89c24a0a255ca17089a15fca73444d889a282223cd7dd2f51113650b89fd2ab6113423c80db12b61c1c4fe84df09561ebc9e183c1288227444ec94d728165f9a255c70713fa137ca4289d113b2276c3f284aa92b7137c4b589d912b614bc53d496b939e25ac4ad89da92d716fc26f895b14aa274c9df91c7149215a44b581ab2ec9274e26f8a3d07864efa4e7c4df0a5e1f9426f89d10e2a12aa4d3c0bd1cfd12ae2de8481095648fc40f890f0a6217a223cc44d0026006407285e513fa104c20a89cf09fe160c34e847900ce036c3fe84df134e27444e985bd0ac226842f480bb13ab246c42e8104934f104cac887fd09be2754a4089a7121e246c4da940310ba1c1c082810901720bdcbe289ea93ab4be464c8a4a934f326426f9481121e246ca01885d0e0e517c08480bd05ee5f144d349cf8826137c99b89cf01b23c9c78984132b2217940ea91b70a5e57624e7c7fd0826002c00c89d113a6273c20d80c51de62682226c9fd09be179420984150a06505c79687fd263603644e889d5139a274c7f5831b089a52044ed89cf122a1c2c2c18473128651ea98dc5e50a06004c00c80e5313a27f2796c5e50a06004c00c80e513fa137c30d860f0df64c6c3d787f701b63cb4b6f89d5149e16f4a0056df89be61a49df948507825b7ac34c9d10db2276298dc60f0c361bec2f285030026006407289fd09be61a4c4c931b1e6203644ea54178bca140c009801901ca27f426f91b7313a03644ea941713b5627626f8f30b13329eca0b8a70b11b0c1425746a38d460202c34ca4f282e2952297c0dd0e2a0f242978826a6bb26843da89aea5970374b9643e1922221cc9ae83e12595617e1d797a2a197186c30f86170c1e432a975c72725d5616e09d818728b9615e05d96c4959f0654567583d876239e2aadc0190026556ac0cc90f06654b2e2e092cab0171614209841508e611d403f96aeafdb27f430d86170e4629ec3858f6cafc7037479944d389a626d2be8c9b91486) (ReplayFast.packedGroup 6 0x34ea1c4c50f03a9059634f868b0d2e1e74523838901c65f5c008848702c90e2600b80a5014e11f436781658eee188a051c66b037637dcb1783f730c20bdc1e080cf06560cb412e825b01460e2c1dd8389039e07542c081650b4217cc2e78133282a05fc262960d026e1c1c214928d0e862d946738bf3192a332a3a1d22d0e86127485247438366220c4a187431e6e2da2946d22b09da48b65ae8ceb198661045f5522b99ce139c66c499196ce26446858ce91e6e2fd26fbc00f002a038a0b2c3f7037607540e78581065a58bcc3085df2de237dc0b285b6a2cb1c948be916492ef33fc20d8cdc82cb12d42fb40a387ee0cb4128825b04ba0cacc3081bb039e07542c080a302fe154402d956301c6026c05280a7058618e4915922c81470fdc0dd81cf03aa1604196825104b60974195962f30c2059404d80a50146029c1618639245637dc916416587ee06ec0e7816503aa1604c3080e300be003c195962f0bbe04cc6fb91050b9e52b43d985f70bbe12d427b8397018a25da941c5ad0a9e167c1fb81bb039e07542c0882b253617da916c1d5039e177c91685f30b9e1314beb941524ef0014aa1522d8b6e1fc489946558caa4542915c63925360e642fb514f80e213c427384f31ad10e662e89592872f0e641cb4ed38f6e453a096c1150259050e0a18ed2a3fb109ca1c9894a3e7101c1ba81d0a39b16fc2b594b1273d45de8f7939ea2df1e04b824f2786263c9a8b6c305061228d289ec09b0976638a86ec16d31764e6285ec75529b925161e38944a16f17049af41e583ca48aa536c30914d9264e018899293d715844f5460d8b921832854c5cd30bd405605292768f9b170c3e65003806251527f9c14931b13fae2b398cc9f9b15d4c1344478c62111a7e2c28d2005138e2de84e283bf0a240ef4fc3839645da7b6c5672eb13cbe24398669e5b17449ba4a47882e291a521c7f9148502ce3fe80b29e533fcc07641978b56065a15dc2bb2ac102ae05596e49e2f0c1417d8c7a9de744dc30991549d0303b49704e7f8ade4dda106c1e904190006206800095871384a024a7b86265b32538c5c92c9929b606d963494d313548e645918f4e164252dc5bd2029294e2bd9450949b13b4a0e4a4b81b6528a0efc6b703bd291ebcd80ec94871edcb994a418ba2535250cc5cf2d9120662e988189403010409549fd8f62197473049e389d65fc24ecc5cb13b2165c2ca972310f927662e580bb09464f44473859912de20224e8c0bb0b9221cc8e9887d033e166408c91a8933f061ca8a499d87565a7a4ccc033285d265e572811d16d51dde3fc877684ab0954b2f4995aaa263c24c9c63729c207ba4c8cce909da342a4b5d45320e122e672b82171ffd217e361916c8c33182c30c47239f9a126c7e146e38c665692306c4d72c9517be31786e311720eca26ccc0317fe1e0460044d38c1a4c32255c5c123f911d61e290dc86a30c3c0dac3ab07d5047e24d908e816b171c05a811f034103b64fe81b51cfe03b44d5818706a211d448c890f1c8e134c2558a3a89a727f40da8e7f13560d4423a8919121e391c95d84d32b2e28f2269c187095703745614475836a39fc07689ab06a2061c23a84ab09a628ec4ce836b09b23f5c53144d9933a15cc20995d50232588a269c35108ea134c4c889fd036a39fc4d5835130b6221c4c09185257628f2269c1b51cfe03b44d5835108ea134c95d89d9233224ac1b597a089a706d473f89ab075e1734076835108ea12ac0c384132baa57d408c8779034624ac43a8907247a575c95d899e895706a4ad98a3288eb28244fe81b51cfe03b44d5835103521efc30f80190c1e004ca9c879901ca11d451d85ef146111d63df95390b0211d41d785cd1432292c3c095e9125633b223ac0d900160064062987314a50d460da92bb06a226ac73f89fd14122664513444d8fca5c921a8c61f01da183c0da87bf06a2104c3cc95d5023254e42e785751cfe26ac4fe844d095617dc26789ab1cfe061c07681b513fa136409d945d2292221c52984d314aa26049cf444d8826575408c844d264e133c26c8573229211d226cc187227a26521a8c4132bea03b473f81a913fa186c00c86170026136422680e506a229c406c92af1de629ec39181cd2f810d464fe81b51cfe26ac26c8351002606a400c80e50bdf1e044f14351889a104cafa818714b61384957954914ce265c941835089b3104cafa8e7f135603b40da89fd2a92104cafa84d9132627448788a4289b3104cafa84d92bf217bc87889948bdf104cafa8a4a8a5f19cc85c44d9882657d491684d91402134420d93e489b313643c08a4689b35f444cb44d3949e1c2c52a4475932a290426d93e881db39fc4fe80ed08ea13644d789bb24fa270c269852e89b339fc0c3847501da06d44fe84d91cfe061c0da89fd24fa17bc2b585c109be17a448797652f620f2452a45ef80160064062927d002639fc0d480e508ea27f430d8617149a29b406c80bb0e5a1c5474044d9946628bc2b5976488eb39fc0d487fd08ea60b425991dd0fe2174407689fd0032004c07284d9135e26d41dc9553246a135c40b95f30ef21b449ab44d9b05a032c3fe84b30172036474140ed88ea1ff473f81a913fa0f7c07684d90a1e133cc16896b0965143e2e885fd276a13762c081ce89b347744da89b10a1e061406c944911ee))) (q (ReplayFast.packedGroup 6 0x8bc85f53c38c1256e27ccc0251d4a3e641408f7aa77f18fc12886a68e471c8c750487b8b2e166443d84a2a77b549c72f53998aea53fa9cbd0551e460b4480d420b84160d829cac005272d4dde8bf8362a6df01acaab532186123d543a383ff2641202e1e9880aa6370ddc98d91a2a6bf14f49ee8912a5074a0c1b1535b8c7a18ec90e480b86ee202a48fd3e10b82247a9abc36b15c544ce899864505794c6e31d87dea61b36040e48c1ca5f315d424652ed8af61232975c7952b094b863ef8e610afe074a965d00721bd4a4615e94c119154a3632294f4a5070de48ab504f917e0faa81bc3c72bde4d32813c63330261b9280fc1bb03a93fb60b880889eb318f4c124f3788c64dea774c1bb039d3b3e11e8dd69147228c1364eb780725d42722c62d0432194c33f4df78ea253726f9c59f0a8a52626a7cb65023a33ea641cc890f02320a393c74f0d7a1c9a6a4c2431ba9274e13c8ee8905720ac4e98ec1050e3b3a4e9c29d0512409a415ced920520a14827482990520a3414a827b1fd920a64148eb704ee3b22414c27d051e3ab2297d1292f92487226cc4e71ab10e2e1a291e312390d5e27388dc868f061c3f298ea83af1824305872482cb13c427a8d4e814761840b284b50972177c0eb83570be617d405185110f6e16dc2ae81532ac5028e0dd83f730c2177c0518165097212d41a387bf03ae0d5c2f984f709f60cb41c5852f09b216dc0e783790f3a37ca26ccdf72c5e558c02e8053039e0de426c452f9bee58bc28685b72ac60174029805b039e44141bc87b709b31364132438b814606ec0b2929b30c212e41fb835709f60cb49ec832b0be6075c25a833b0bbe60a41c5850d148616dc86780112ac50e2e0eb816506ae17cc0dd83f730c213ec19583bb102a60a437c832d0bea0d1c3df8df72c5e073c0a4837902665bc43cf82430f6e1dd41af435783760fdc0ea41d7b0c205940dd83f703ae0d5c19641d783ae078c05181bb02ca4a6cc3084b927b20cec1fb847d03ee0cac1abc4fb03a90cee009801901c5075ec3081650972028c0eb838b067609941aa835728c10e2e0dd816507ee17d40ea41d782ca06ecb1783f730c2014c0eb8173037661841fb962f02ca014c0eb807f02da16b42d183470f7e12e4af187f10716075427d968508521e7429741d783ae13dc041452f87ee0d1c90e8243037658bc02997e9202a059494d84cf01460bdc1e0816d00fe14bc79b89d31eb2407cc37838919da334ca5d8ce68a5f1efc94696110a5e332a26cc581049e44a4b2296f12bea04ca1a3c1bb07ee028c0e7986102ca075427d832d0b0240dc1e08990868b158c948433b868a0d1ca30416587ee06ec0e7833b014606ec1fb986105ee0f040678829194e052441581d50a1e4c9c0b285810bee16e426c8e451a5e34f46a48b7b017615943c081872b1606c408c888302fe21649f94e459c8a2de469681870176629c46e888309ce2164691910bad8e040a722d34f12f225fc34191a5036206cc0c3853316de2dcc8b7878116da146421a939489b32c6c6028c0309b22ffc5fe85d9269e1f94952897923a6123c0cd9190905720ac6a34d41af764322415cc0103aa2ddc0c398a71a56220c05d885911ba040c27380672c5a3482414c33b014606ecb1798610bbe0fdc1e081d50a1e4a0c88393270b020cb42fb9037221610a42d085a3105220ac261985d0aba059cb08879d251a39145bb8c011a8240d4695528d9a2e347c5b6903517f5442e2c2807f23ad353627684f51a990cee19d81bb30c20fdc0e781d5250616042fb85a10b4620a441584c32bc520a62ab8829098940de1c1991096a71e04859497789ce58221a7c4e72dc50cee0dd83f7039e442c0dd83f7014661842ef82f70782329c0a481d50a1e4c9c2c085f70b3e16842d185a516a605fc80a833b086a63a4984834f0e0e1e941d283a907d622f48f6882516d6257e29c8bf886775a9c029962f05ee4dec042824306760c7c3ce83c112be0ea41c383eb06be22f44618557132247b44a184c50e0e60fc6878ced299e13b43a3495f8bbe0f041d2834f1e6e26442618f5913a661bc80f838916ba33ac5f5897519d90e264bb841b075e2d6a19dc5df05ee0f049468387069e130c3ce83891eb2274c4af901f206e0cec6745037893a25dc20d96cf12ea2d6a80fd01f05be40da4afceed30de257a946c3bf074941fe83f8ef7214a12648534b5387ee06ec0ea93271bee58bc099495fb21a322c4af8b5312ea2f8225fc5df0a9a12fc2db507fa0fe42bc24a8f00a0ff124c24d8ef883bf40bc83f908503be3b92885c1bb07ee442c0ea522d814a038a885c1bb07ee05940e74e8589ce399264ac3ed232a208a1c4cc8319fe33f4c438d00867731fc6758beb31ae33b20b2d32703760fdc1a38a47014661842ef8ca702ea0de428785f7064a45343ce859f0b421ddcc2e958f00be130c071875f002e1bba051c3f730c20bdc0dd83c1019e19ac05187590eba1d4c1c481cf03aa441c99398e90b0217dc2d085a30b4a1314beb80a502ca0d9419d825b06fa3a141d283a907ce22fc461868310b23cdc64a8c4119b633a4273900a9e6f33fc5f78b6112ea340264ac56522163cdc68a916f19bd05966fb962f02ca04cc64a4e858cd6096c61a8cc7198658447428cc09e6f442c6764c95b02250523a1cd230836) (q (ReplayFast.packedGroup 6 0xe8c95f815106ee1eccc218a66956b338c65683b918762be4b6080bb1ee60f3495f9487019e2ad418089e2af934afc06797c586125f0605d89e2987732b47b996c119f2492c48d885d19c613ac05d83b9079a4afca4380cf020a01a461d56c19ee6338c67c92bf019e02ec4f1830919f5590eb2185029ee732b467c81d124fa54247b98d00995b2b6c6568cf919fe479495f80cf19c613ac05d97cf12362174082806913c60bdc48883cd07be360429483b72aba30ea86ad38105ae4e7a656d2bb2d8232b26c0d1d310e65c542cc94c4995b2be460c81871b06338c1e590d51b0246dc1bb8d850fca5c9465683b7308d435609d81871b064aec86a57b18b4216c440a47ad8fb21eb43d0512da48e44b49cf4ac5830e2b12bd4c96723da4612bd0c1872663629c1cf91849d473a8c99850d59b0a1e9c3f28ec921a95e6e05c8eaaaf330d7c7c88ca6af1b41541fb908aaeff1734bcf92ad2a2959e62799678aeeb161c1be87dd02fe3e441b0577186fa1eccbea573186be5cc4007820e996b170465a576581720c3cb8f417980fe05e2533cef306c129965338a65003d5d663d39770aeaf47bcbdf547fa8fe629ab23c3bb2c8d512ea0d92bf07ae512ab98c5871f1e506cb985753878a5102ba8c70d18355d2e17f974aae6749246c85731841e375c0019844ae470ebc67f571d899a03b2b8bc0d709ea0c24b82c0b931415be6bdd891890031d2440087c4adcb07648f256dfa5ca1504bb856cf92225f0ab66c3b11dd95b2630488fb0fb15b1e95d8c20ad83340467f94df17dd5ab6723943ea9bf1704a6f569faa2a1664bcf4e698aa24d9a0dac3110369156e2ad8e68ad2b02e40cf5685a4fa2c02b2cc3c9306d594617d8edc90670f6c3fb81950ab2155c2a6883326cd153e3fb854e9f1b1a7c7c6454f832a178c1ed93c70a9e437a29bc39f0a6d59361e28822a227444c9b4564b81560e5aa16c34b06923ea291fc70b0fca172436c8481247e238c4b3942cac6b00149ca9684ac470e44b04c0ab0b6d14bea8d852f2cbe5d4a0bdc581039205140bd44bf80be15342db84bf30f15806a6082bd186557e657183af150557bebab8ad2a88b397c802822f212540b610c901a9fd33fa4816944505023ff2af6c57b2a8157a637995912472010c989944e9f0f000c7c355dbafd6412aa2bc7f1074909ee13d90552f1a3b7213dc27b20660a447655127842a449a118d4571ffe3fdc1188e38a8af515c72b82251ca1515e1159456a94b5964a5296c120a95296a5282791fed412620a8417098a03b2823d04720923b341498ee2a0930a741489048a08f411c76f829520f1576604f92d6abaf1314adcd39128e6131aad9c5c3068955ce3b286570ed155be2e987ed0f1e20528dad56f2ae540c61dc95ea9ee72fbc67e812315b53b160c3813b1d893b261e48d849d8b3dccc5b49d39eda46d4a65427b84f609e4776482b8b62563c46d427d905609f4762827b13a53b1613e903105223b2213ec293052a09f476252b7825e5d5495b55978a1a62ca95bc8db256d564e2c38f8f234e5e64bea556186ea1022aadc00f000604ca757c57b1f6d20a64148eae9f6f174c98b8fb7276d53d601b823d03f548767db921ca33f1ecc8cf8360a2bf02f45ae4fe784ee0a347654ed9a9ea3fda760c6bd0e96457a757ced91d5e0a6c7f34eaf9d5e0a0c760529fa53e36eaaacce47314d55262b580b92869550e05c8c32aa1f1de48f554ff8ba61092a7ad02b05023b72a70c29b1db9535675c8ff704f63fbaa69c23f237152ee8cf9854a9630dcc13454ad85ee040407a8e7aa9470bdcaa5828f051a3c02a4cc313191552267ec83fd20d9521619e839ca1af19746eb90d69fe70f4c7f9548389ea520c86250f589ea5fbc86250d78292435c87a86aca9030e7c904547b84d60bcaa3cc4f50e91064e02980e901ce064caac9566a8c345fc6eb545f832a0e8aa2ac72903ae2132858c70f095d408e81190b087e70f2c1f951418c2a4502a29d5370e1a24f43a25451979e0f2463c535597960f246384c5d89ea13ac62e43f387e60edc202532385461be43cf877507390fce1f9831d23ca4aec81bd037188942a62bb931ca06f0f245e148998ba61caa35ac1472efd18be06d93548a6f0f1c9a687a90f5614dc3f285d90b9a061c4958975206e62b443f91d3107a42a435a862f052a124444c5037830e40da0e1c1c7028a070c99148d7aff6235a9d8d147026540a627686d910f51cfe274873e933b17044ce8351319e061481453399226241c48886830ad2580422487c4a053033c99c4179870605e4a0849d593aa52020bcc179028a07527fac9112f9d3c3642988591c8e245478681ac9db320a47fa902905023b62474c0bb10f223a49d8887ca8830fac45e88c5283b47b490d9204a82f0c141e29415a52e4d3aa09c5cd09da02ec36c887b10f90f9eb8e83e6a81709cca03d473033216da7f4d44505120a6c7f4454f8a9e51e2a02d5fd0389500e1938b4482bf174c0af4f8da7e20c8c7c687dea7e70dfca0987d8a69717349a553edabea48bc8ae53e989f64d029f2d0ef2b694f861fd8fa6a7bb014c25d8e229beb1cc46fa53d98c6200b420e53a58e624e92711c0a501cd383e7078e6b1e2603d47d04e0f9c4603e40808e0e9c47388c07b8f109ad713b427a8d6aa7a312ec28050bf8c5a) (ReplayFast.packedGroup 6 0x764ab98515025e3d1cb9ec11d15c55b565898d9b07c230c2ab9c3df03b24794b6a8515025e3d1c08e957327262b72b6ac3df03b25b3628a812f132e3d1ab60c3c70a6614c40d7839f2f6d5ab64a78ae2aa4b0c1c1e295252e7a0faaa4ed49d0a393886c4187ab0f5223e471056858fca0ebca925613875e3452710c7e91c413d961eb8f64ac0b243c16c853aabc31ecc0a4837d30960d72ab9c51524aa2a727b2c3c51ec9434e38683c50fca434aa92c70d078a434aa64c3bb29914cfe21984d125f64cfaa09d40f211d24ee2b1893aa3970eac1d784b287c7422c1f1907a95ef634c8e59412895f441c57b8fd30e0e0c142578af28deb0c7c37a51bda37a3faaa57c0531c4551a608e8ae0a8cf1eec1ee95e0a6df135c9b7545397da12bc5f5543f80666044062543381ee3c8a9efd44518654aa60b88fbca3ab47549dc51f586fa4134af2976c99ab335443e51cfa95e3ea286bd03519d5363e9ef90d699ab5ab44384caf862a30fa60cc3af17ed2bf61d78d0687c304ec0c392fd07c2492a52fc51503a6473a3c4c4e90e890f6e67e8adb257636141ed878914ba30841e28c1906d60c148fa4a5d86d65b523c4cd8507b6497c95d87888deb1bd434b876890431ff4c1684b28f130dac3c487fd305a12cc1d582f907de22f4723895717dd1e261b5878918424aa46c84789a86633fa1edccd5029e497c6c28afd2dca1e246c783db220e437ca1f8d728f130f143c48d8d305a47746578f171aae02e41a8806b11862164c4d92be8f130f1452e8a5f075e17343f2830507d6490c45e88bf0e221c4c8f691d310422474bd187a90f11335666a8adaa87f1c1cc468ce299ab497c6c28cd5029e5b9266ad2bb287e1ff4c1684b3061e0eac1b583ef1186216466a543f99fe0ebca0b8d00a8670f143f283af3061504e03584db02114f4e38a84d727a54f9e1b3806907de625c0814cd5a3ba3354671806b09ce555a9e9d605273d497e4ae8cfa93c7036cc69495d92ba33f225bc4b7257d25764ae89e31b0a497c97f8beea4bf4aec0c3943f110e2604a198d00a163033c0e049e39b0a42c418d8cf919c602ec4f180cf257e2fba858cd85078640d46714f0d878e60da764c1871d470f24751495d92ba33ea656c1cf197d257656d8cfd1b0a32b44ae930b307634024aecd85257660ec1b5895c9bfb2934b0991749b0f0c248584d85829e331a656c14f195a36146fe8d8d1b0e4f9c6714e09a3da11d26fec14f195a36146fe8aff307636226fec14f195a36141d794169b0b34e469b8d3b0fca1c349ce897d12860c249a48ce2995b32b495d8b011b1636446c7836b06360ebcc6288bf10e6504c6714d83897e15726bfc1a9039e02ca4aec95d184132b60a792bb1a792be624386ce829f053c5b04ab5839a1012458c3b727f1053e0a787b517de338c4588ab509d602ec2e5814f06ea1c7417b8af89877593c06b8f0c95f3035cc504ab591624aec67f94df1a0122c6458814f19f207349fb858107965654c738ca5126f0c8c01a8937010922c60a788b12aa635fc3da8c1924fa338c76490349497549415f4147828e0602458c8b1029e0f2c1ba8ce3080a0edc93848b19162053c3da81cd1afe30646c183471b0922c69578cf88e33486cbe741c3abca070a2a5d7bb2f9d1366a338966889b1e9c27686d90fca172492f414f829e2d820dfc30928a5053e56d8ab51496338c2268195079a072c56781bf27ee152c0a785ff09f602ec38c94f32fca0c8c5758dfc889b2ad45258ce3089a1ff48ee982d0966032405f88b106461362458d82d0ffa12cc05f91dd11620dcc38e48b195d6022417d8e02889b292c55a8ce3089a4fdc05d88b106460c8465648b1889a0f2c38ccce30176292c55a93f7081251a420346959c8e0f24a65444d879611341db8ab514961a5427d87190afa4a1c21a85a129fa131c137962f2d4a583238cca4b156a521c67180bb15d6022427d91070952338c61d8e631cd6139c1e48c068d2b0edca88832119c603b44588af9250e13f42d194fd0d2a4d6413887190eca55cc3964af981d20edca43832115d6022470b8e5105aa398a4ecc4d709ce354a458c0e9076e521c19080bb116213f476e8e8301f23be234ac6f50d2a1da2458c0bb09b32bac458444d99c62ad452583df019214a422689d909f602eca438af915d602247038e090762136257cc4fb250e63a421a95b929f9276667180bb0b960ea45f78187034a4f4c438444d889a03a40648ce301760f7c7418af901ae307a226c3fd0752292c22689d919fd51a61db8373195b03245758cac889b338c1ef852919fe2fbc0c3844c9ee7000cc5d4a4b956a38746718f7314962a9457d9685288f0f2481a536f8176172c24092dd28d1292e67d8ce3156a3dcc3f885d10772205c368927d09da511c61097510612292c3a28c15128e5bac42d936f180d511ea238ce29ee73dcc56d550f89ee17fa7b9cce30176543c6c48c1f09da3dcaa87ccfb19c6172c55a86d9255e511c61097510fca0c249a4893d127e47b48e9939d1006543c60e544789da444e05d8f7381ae444ca234ddf84e2377a656c0891bf930ee6718d771ab613ec273806b1df262f47354af981925b3429449d999c602ec55a83df019214a476e86df1b02276443f84d701f24da4610910718292ad655a8b6094cf0f343f883b9032a)))) (q (q (ReplayFast.packedGroup 6 0x4aec31a83e1010e04c49c998c9078e3d02098c131155a2a641d7890c82630f7c2f281d302620d9c5e14131823a14540978f3a810f4aec17980110c6a0f843d980870afe3eac3ed877902620f1c49589d315c504c62e38131155a2a841c58a9e82633db447e896d123a302c5e793af1821021e3d98087078e04c45838ab705fe25d2098d7db1d3e0d9c637408787be074c28a8c25154e2f2c1d7811d12960d9c79d877902624c7c604808700de38921f0cc0d184e2fe4b6a83e1157e0f0cba54c0d8f6615fc7d58d150fb60ebc3bc8c0d1f3e2b92606caaf17a2304c9d78c0c984f171c6388c271b362c241b38187075e04742b392148c6b004417992bb237a4a5c864890f078a54dc31a5297a19a482e57e853917e146f68de97e515c93d06afc96ac8c6b1454097801107be17940e98a9d0022306486489110d0621cc48791ed05e61a7c108872f0b8e04744f58feb25e63d044e489c517ee18d441186510efe4df28ded0cd184e0f0c6138d9b2fb62c22008c01106fa46f2900c8c7078a4a128dec2f3206a0042421c0bb108540d62c38f8f028a40d28cec2831e0140d63d9944a9fe30a6c74d4e81862a3d9203cc0792a59243617f9752885f0f149054345a52e276a008c2f32faa2434217960309f6133c2bf85d123ba1ff42f185c7305a12ccc8b87b302a24afc00880cf0ef22b5c187810710aa1a0c1a28ad4802303b497187d70d261d5c40885ad11b600447404f6589ce01b4aab490d85e65f542bf85e32576145421787b302a20f5c95f90cd121a13f4943869d0b3e1f5c98e9309226e0d8c47d860b0c821cb43af4767ae7e1d9c7c1900706720d8a486c51523fa2b5c0448ad51562106cb4e4903817662c40cf4843a7ca067a217c2f32faa4aec2178515025e04747b2442f8f66054486692bf023a15fc28a90350ef23db448188431c423eac27e92870d3a0d942cf815b121a4c2403384770c8e3fc42175035a19a3704710cced19be4ebc6224dc1823a15fc2e38fab09fa1a741b287d70aae62442398067083246f40ad4bdb8d3a160c8c7495986f64fc24aac11d1ec124fe182944091af0eac1d78c8a85e7256417988d7127e580c2678bf3030e5b8c05d8ce6927f235c4ac82f325ea5f4428a812f0ba215fc2ee87f1032a1ecc0a892bf097e37042ae48d792b20bcc95d88d71c420f1438689552c06133c2e385152ee2329c3bc866b248e24f449f91ed17b663b434197b717da14c427b925d0a3138865fc899d878640d4676495596aa476a46bc95905e6580c95d830711ae253638683c507ae4afcc4790a291af4bd44cb8515025e17441ef8f55065660a415b8e8f10b702ec67646cf9b064afa179c2f310b61b3c95d8d0f2192243ca9b8bf290b7216c36792bb12b20bcc68783c5028a1ecc1be90c9121e22943f8819507ae4afc1b080cf040a235c1d483a3060a09ac17748d78ac2171c182894c90b70bccbea9750905f0b64c7646cf9a060bce4ac87fd2576171c1ef8e210b0e0bcc18386cf078a1c3441790c91942243c48d89c9138a47b446397b710460fb43d587a90fd20d940a4885b12a920be38683c5060e161c1ef8bf1030e5b0490098ed06ca21c447c893d0f660524417885b823207540be482f8b8e14740d0851b0ef21f743358ce5092a1d1a367cd092192243c72398f317f10bce71089590b8e0f7c3f88195060e1b3c1e2870d105e1584864894d121e246c1d488a523da231cbdb83ed0f4a0d941eb930705e60e8a417c70d078a0c1c0a287b306fa0f5c95f8361019e081417a88a910b6434467246cf860e38840a2858712b24aec68490c9123621741be92bf019e1b3c08c919d02fd1b3e1be87b3260e0cdc19c92bf019e05141eb836123ca178caf2904d219224544a1891b10ba231c48888730fe2161c2e38515125e1de4bba87dd02da235c099866b22c6197402091372f4e121c27a90d1105e26743a386d10e0e1b3c1388ca2a1631eccc2942f384d60e5485882f29c434aecbea8e2115ba2b943868ca115393886bea89590ffa4aec2e3811d2fce388486483e1121e24448f686831fd610341e2870d2f6e208c3d587a90fd227144aa4e21a5765f9c2b385c70e1a281c5018bf102762b14c768e20afcf3424bf2c3e117f15f8e657835eafab0f7cb7257d1823a2b7aba8cadf1a060f845f956958756321a185c30b1299484e9099344aae7061c1e39474a4bb12745f54d8f878e63424acd25d1a1a49744ac8d8f2576345497f8bf721af0f1c86b5475a3965d94259525d92b2363c95d925d1a1e4bfc5f99423860a25d292ed685075e25646c792bb25fe257a657c55d22fe60e24accd8f2576256468692bb1b1e256457192bb1b1e256428a811d1a2a04bc657952518320f1c09d947519d532be3d9857f0bba0f5c95f8151078a1c347b18dbf24b925662bf94232d0a2b7c1d787b30b8e14541ef811d0ace2564a4e8779025e2fcc1eb8151195e0dec3ee8361060a5ecc1e28f4e995f04746579573187d508e6878ae5075e1ecc2bf811d063655cc4a58779188a0dec8ad87dd19be19ac035942319d9252e2e3894aa68b472cb4a84b29297252c9a28f6caae70d9c03492ef3189363e28a83df2ae6161c3d9837d194e363cbb84e099c12259a6c7c63b029223ec983835f03aa363a4aad0c912221a0c2b0892f12aa146aab9d2bb07be) (q (ReplayFast.packedGroup 6 0x2b7cc648d0e8d1b1ecc92681190f26174c2bc95012eaa56442098043272a05344b181130b824aec2868ae514860f1c4a281b515820eec3959457289e560486782a322b61a3498e8ab10fba57246e3496382764bf44b183c12f1d35de5f992bb249a5d54ac8841300864e540a681130f26174c2bc9501023214345fc8a432a4a0ea41d5872b28ae2f4cb9482a3219e48bc98e83071b85356e6818c911ab62fc495d924d023235dc6cdc5790ba61e4c3d9837d0fba4d6c82695910826493452183bb0e5648bc34690ce9ab7340c92697552b22104c0219395029a044c3c985d30af254041ef81d317e24aec6cd924d2b22010c3c985d30af214345218d5a9b37493408c8d779a1232141d583111b1d356e20983bb0e56515ca2790cf0546456c98e96bd1b85324667d8cf917de4aec67185c109d217b44878f0d1a012b6e68098c915b52bae1e291d88d0f01e4008920b0d0e4aec57594c3192205240c385c10f6614e4b0983c72ef633d4b2a947f19b932463e795f90a712bae03c8bf700f2482c95d8c19127e2fe2343d20b07be0754b918ce3195204648d5868693b32bf429c49738af21e5434987d6929b03b42ef95d0905f20bc29d484589a24dfa3e7d8c91a291d9e2858f9510e614ccb674687a5762fbc680939331922bfa100c3af269501e6008807904021a1c0bcd24d25ea57cc0bc468782a217442bf83df0fe21b3c343982d219a338c06483252c5202ec6d74687a616580c680894d19f50806008820100f112de2868844873722fc21743638e0e490a100c7670b9e4a643b385cf096e08049b6928709f61ecc0a892bf220a017cb1a80e6840357cc2e7850d0afe178c1ef87b302a20f5c95f973f0d9e44141b1839b071e017ca80879508fa58748bf80e729e60d84002837b04020cb49484191aff6064221fc5cf26da13ec94387cf0d0e10fc88244b7896e1d9c1d785cf0afe178c0a883d706c625cca804767a5fe12dc4ec8cff0bc605441eb92bf219a1d9c0448aeb18230f147314767a19a57fc3d983af0afe3eac27e92870d3a0d942cf87d7263a1de43b3891d05ee58924ecccff096e5a1467d44b7a75612dc0e497b5019e47840e48d91060a30449f4930519c635dc4ec86051ab530462e683af1922362a25bc4b727562b9225bcc112756366c68a85cf26da13ec94385cd1b7e0464aea8cdf19da33dc20c84b69b7f173c9438e251b7e0d9c8668c449b7f36fc0ad4e2580d201ac8668c589b7f0ebc432923d10e623040cf98c501764334c7a4d9ba75634549d583af11b317346878c2719d912de05d806b0ae2236203cc01100f21fc4bea8587028a12dc28685d30d9f06542f186ce896f5f5467c8ce32f9e246c42e8dbf096e33ea03cc1950bc60f7c6cd850d0af25f540a2904d0f660f5c95f95d106fa0d742ae805f00f124fe1e2893e92e71de448e8973118e10ba710d7cf195232dc60989110232166420c91d32e42201a609c0bb2f9e32dc488859711ca431a367c7b30d9d05e6baa8c0e80f30d8419b917f195e304c3ca847d097e14840bc817f00f23ea26dfc37d2069366e1ef91e507ae57840ec4ca1860a5f02648cce3184f02ec81492c886c71ecc2bc850d06c60d72609c7b306f6461a298c3c5235e477c1f485410a624bc2608d3ab1a01303e92687930ba614342f181950fe241bc40a8811077644c4af4852486c70d8c1bd915698130b748194aa785ba406a420c4d51081285626380ec8f134c5c87646358db21e22256cfa928cd0f866078601182d065e2b184d10959004631a8197078e06a41f080110b8e284450a8aa71a2255ccc168990954f0f1cc56897501e20c6c29b89ce832f30441f08011032e4bd45fa4197954e065400894690a2a04bc60887f107c217443fe86350bba0f1460483d7257e60b46df8d0b0b6e1c340cb8f6298232a9c60892ff07c130460088bf5002251a428a812f0c6a0f7c6888ae1075e252c60583c5060a54941eb963f18823d6c7a7831f077d303608c819e98170d9c03492ef25bd3026259934519220d42583c4e71f452a9e0088bf494bf106c84749d38bae50821f0c01107c2274c31a90c9121e54dc5fa49d387c2004495f80cf121b0c14be08ce88c6b0044213d2bb1a250f860088d0485e7169492040878b0a54d2008c2f3010e004428a83e10263580c65387570ba2413427d80ed06fa564c3f788170eba43343fe982d02620e3425980c920a620a21f0c51507174334c25813080230bcc00880870a2a0c2e1ef87b3283604c419b81d5309d04c61be85871f1e05243d99730810f021c1b282f300224aec2e383df0262585c185838b153a0f1c56e894519424324b0283ec87170474008813107be585c52f430b95ca0d945fc92ab0ef21ecc1bd93131c4104c6043836500224aec0988ae5153a46645714131810e0d9400892bb02624e0c04382f300220c2c1bd8c1917ee252c5f58bc30ef24ebc6e08be88617021c1b280111832485c5f8413186ca3f5c5fc408785e6004495d85c70a2a0f7c04381312c2e074c09787b323e2529c1c583c7299a0f843bc895929920c9c1d58ab106162b721f0cadd15aa138c56b438b87be585c0e987b323e21454097838b0ef21f643498427153a145408e925d1e7d0e2e54e811d125e2fc2098c1310f6647c47108ae482630f7c34f87b325c25b32043c2f30022) (ReplayFast.packedGroup 6 0x441ef81cf07ba4c9c26785b50c0a2c2c6b68da106d602ec95f80cf060a041c1e2974c8c0b16d43024687ac6e0042302cae300220dacc1d85cf0aea584c08b8cec8b6b0ebc008941711b114de1b593a287bb0f7c1ee81ce895f4c5cb8344ad81ae036c60b442781b60d12185c17f2dde5d1208bc0bb09da172c90f88bf118a21cc08b41b5875e17340c383c712561f943bc915d0232462a08bc8e927b6067a03cc127022d004602c80110616359c0da80590616004403c85e507b64c348f28c1c836b06d40088059061636341d78536873712fc88243458e2a0f14182842f068a490c45e853d0b2a5ae2185c30b036a01641cd83af2576368a1cdc30b00f2173c2ee80590736054421384ad1ae1109e02c8079036a0e6c0a8830b0b9e177421384ad1b45109e2e584270736054418580790b9e177402c8c271b3e12b63dd88332209109e1cd830b036a01e402c83dd1b46109c6b843dd82a21eec1ee88ed1fa616d43fa91350389109e03c92ff01760c1421383c102a201e402c84ad10fa067c0c28599038a0f8406788bf10aa040c1f78159095e2c42256c1510aea14342ee8873117e0fbc1b28d130f76441c31484ac884f173403c830501760fac213971e87370c2c02c85390735109e45f859907c10c2e0da830b084d0f862e683e0884f06d402c8427046233a2213c3c500f2016408c915d060a34443bc868d07d50f8643991d3181a46a20dac0790bca016400885d1036a497c1ed91dd0b0217dc4a98d57099e13ec9868ce31ae6035c1828604836b06d4213439ba57630ba0dac1b507360f7c3c38078873706d41cd850d00f217442ee8059078a342c1eb87f1032a4afc3868766846302ec118819e873701e402c91dd2dda33cc18280590c021c5406d8af315ee35420dac427073606d402c83c513210e6e97f8078836b01e42e891dd2dda4a6495d81b50752472c3f88a40836b01646be83c50736061c06b89cf10fe220c439928110fa35440da8d64873701641f0423190e60e6a0dac71513c501e602c823102921a1c2bd850d00f222140c381b50b82247421383c51b4a21dc3f1890d2442035ca3f83a9061612ac66d88191426285c52184cf1e5e188a213c059084d247626f8f148e371c6c1388af8921b177c3de9760910b01645fa92bf019e016448681b490ef0164679447989be1c5423c48458f4a5952349c48110891a1e02c801119f9115e165903280f301e495d8457036a1a1c02c8bf50e1a061c67498ed2d82243ca98468780b2344a22bd2bb04621a1c34980590022497c2f1850d032a4afc1eb84570616174c3f8870d078a1d9eafe90a288af4afc06780590022497c18281450af61d9c27a84568ecf0464a92469380b232d448d885d257e033c8688d708d0f016495d8d99257e0f5c38683c52146623c6b5909e8a17105420b971c88af32d448d88c710ba5de21c3c14925060d72185c059075e3442118d7d500b206d4570970900b22fd20dac0591a0904c63cb872a80f3342c02cc01100f206d42ee857f0616115c098850d0b9e4c9c94384fb069e1ecc7ed814906fa329c8e7835f0a5e44147c7875d087e0d8402c8003001a03141ca8387046258021a7cf97310a1f62098c4570afe177467180bb1fb641341be95e52ee2329c7d58f8f0ef21a4c2858131030e24ac34383a923961d9c1a78d588ecf236c5204687830e338c43e88d110ee2164343960309f631947408d528d0f319c7408d588263142c22b97710ef20df47d5857f1fb6338c5e48c07062a3d9442a91d3123a04c460f450b99c6142cb638537830e3352285c3a923965c8c2e896b51a01115e2bf83df0f0e585c29b87b31fb6115c7d587db0ef21a1c1e3850a8d0f2a9460f8bc9123a0d9c96392de88af115c5f7453787be15fcb0b87870a6e5c8c7ed92bb160231a41e1895705fe0d9c442453787be1e1c5f7450b92562bfc6338d590276532c1b392b488af0d948cc8cfe861706d403c830b08ae142c34387790f2614dc4958d0d0ef224ac3c990d68a6f1e4c29b96130a72115a343c7b3061606d43b3850a88af2fcc3d9857f0d0e05241be910512c65dc43c98c190a6e30c422b952492c71ecc3438149220a0df42bf89630ef225cc22bc1192baa05fc22b8fcc92e70ebc10088bf2a4a0ebc5fc922523f1258e3d986870ecf05242ee837d0b9e14342bf95f50fba4d6c87f93ec8d1b4b1c48e468787be1e1a0c1c47d0306188a285c1b5061601e41ef85cf24ad0c2e0da807900220c2c5f781872c06133cb7180bb19c50c2e0088079036a0c2c28586871b12061c2ee95e506fa4134bb68d912e464922343c011036a01e4a61830b8a16306c60f83af061614de2ee91f48a175c8c285818725760f0c29b97331b1114de343818714b2295c57d8d8b0a6e4b4a343c30712ea610409d8b008a17306c60f83af25760c2e8698c20836b1a1c0da830b0af2174c3c9924d2b22494c971841300861eccbb88973262650c495b430b836a004403c830b17de33e495d8ada836b1a1c03c801119224aec6ad868d12c606d495d924d0232343c1e38d9b2d2a1d9a0dac7930af21ecc1be87dd0b824934ac8804307be366c28583c7128a06d49e583268a1717049268119191a0eac2858873122217b42748cec92c72fcc346924d257604645fc8d9b17a60eaca92468d87be4aec0e98d770d1a))) (q (ReplayFast.packedGroup 6 0x14e41d78d7509ae5b8a272c48d030e045ca218d90891b4aec08b805907b64bfc610414b8b02045c02c8ce324be477497a93b5180e133c27d86251829045e008848d0f4e052c08b81872b4d045e0a5831b091a045c272801117d613b436687eb06d22f0c03f80110e1a0f14a29969122551fae0a580112c6e1232366c14b09ca00442468beb09da3e4c5f4448da576052c4ce92bb09ca2fe20a5c7eb022e052c36691dd029215d42ee850d263a290c95d85cf0ffa343c5078a0d19ce172cab983bb219e1cac3bc818700220c1406b9537091a21a6429887106d25dac61f47eb82961b348ee87ea8d9b1b34434818719ce48ac64748698d9a1fae2728bf28d9b052c3f881170ffa15d42e7850d0bba5bb4c168a530966472c7db95ed017216d63f88eed1d72203c78082832c463b2a272d8ef022d080618397b70e1a4b3a08bc3df0b9e139465684e52be616d410080113076173c0a5854f0fe20654008836b25aa15d428685dd144633b408b83a9239605441eb8a43263a122e99483a28403004424585cf0296153c68787a70a1a17743f881950b6e139450685b525aa57cc3fe857502a20f5c95f8a43263a029c31194d10d821b341d183bb09663edca5182008b6b2b5c2e585cf09ca262c2458adf02964b54af987fd0aea14342ee81950fe216dc23f815107ae4afc521931d019e188c53d86cd21ca12ca272c0110fd613941b596370b6a1fac00884e5029615d41ef81cf23422fe44348cde8b6b1fac272848b00220dacb1b85cf0a9e00441b58ced19be533c2da88c110ae250418383ed2d6e0bb49b947eb8916139466c8ce7154a2bccc2b44e58022122c56f8ad50ce62b5c272814b0b9e016455280bb0fd63e4c57247eb8fd63bf2300c6230f7a360a245c01109160dac1ef814b0f0e4c2cb7697912f26180456c448b87be052c3c385cf250e57cc7cd8aa509152bde1e28ef089170544b7685750b9e4a1c3fe850d0bba06543f8982d257e0f5c52185b72a7612cc7db80a7030602ac24586130d823fa41a0943d0ab92bce7c08fcc95b701ac0368abe954b15d42e794f7018a4e5450c4a5989ae452252bc03321b9278e2e4948a933f085c8a84995b0ea2fd24c8c6271be925d61fc93e092e71ecc98d4963ae862652225c2230895258626b92dc92bf009c85f485f89364f62154c2a910bd255e158991e92574f14008491d8b8e3faa223c029088d240e3168fc491db053c5b948e989f23cba462c919002101663df805882af15bc0ab48858f66637243bd51130d510462cb8410900b1724402485b8a2a62aa419c4f31cfd1fd6052927a8fa71f4cc1047c78c82643a0f5c06703d51dc632893a48d1b136c7d946618b9a267a0a5c14b228d14c62e78575058a0afc04f94d0897b17345548c2715410f9e3de8604829712f41f3853100221a3433083e52e1a061c0a5857501ae54dc3b3c85310e25dac675468d87ce048429846618a7214c625e814b03922fda25ec16f07cd12361e19197060a14ccb7f43e7a576584c1f3814b039214e461843e7875e052c0e492bb12bd0f7604e94d086b715cc483923d28da5cdc563420180220dac8e583ef117e23044398907268a5cdcbec41b590e654520b7c3af282e00420a5c0112576052c9ab816f036a34545fb80110ae6061cb1383c70ef261f4908416f8022052c9ab85cf0aea4aec0b782010ef2457408c939529a206d468a8531239633ac05d8c0b060a0f1462183d7063e3b420dac14b257606d2100c14b257600449ab81b50ae63454a36920112c106d6008935715ea57e458985cb01761e9c18283c52c420f9a0a5c01125760ebc0a581b504021de48ae8119097a08c61e1896917f1080695d8011029606d424682010ae60d6c1e18bf88403004495d814b036a12341d783c312d22aba0a5c011075e4aec330811902965e4411897928297173c1009399029615d4a8095f50cc204640ca80110f7e062c4fb92bb0bba14341ee87670782108c34647678b9e19842ba939529a24aec0b783d7257e1d9c7c08011075e064427d896919da5e0466f476780220ebc95d896915c90f7600883af07d20f7445e887323da067c9a7885a8d1b1ddc0c142018cc2046400883af25761de4100979112065e4a100c7790cc2046410083af117e0c141f743dd92f222fc1ee4661832a173c2ba80110f7e062c4fb92bb02de1774aea915d25f21de4a1d966d0c8e1fe43ba877124c21a3433083c1074e5bb40554661875e19841f4468d86ca4c1a330c011075e173445e88bf23da21cc8e9934f100e369c67641b580220dacbc881b5153918162ab87b7275112f61d785cd00220fa445e88bf23da21cc9a781a3030e2fe2246c3af00220fa445e88c11c8e47b4483934f22ce51345fc4191a72a0644a3b80e68307060c3de937687bb0fa49a7979087b303c470b43879e460b4482a416f870e34340b7838707ba07241d78539075e0044a0b8c2a870f0f740e4816f070e2fdc2e783d92dd6345464f8cf487b30f740e4816f00220e1c5fb9327099e0f64b098f9319b90f6618d80111a2a0f1c6c783eb02322304aea915d08321de4a128cdc870f0f740e4816f075e434c4af416f80221efc1ee87f72a72173c2ba85dd0a1a5bd41ec87bb2bc60524330973f070e0ce4246812902de0d8403191430b6e43e425e45b5920e51c4b9b87c687bb) (q (ReplayFast.packedGroup 6 0x2fc202cd2bb00220164100804f06d60ab40d340598402045c02c8d0319ca2fc4a238d0880b30c1409f83bb0dee045c027815507be08040e9801106d6016411887790e56174c1ed812f023a3cec1c28f38846308c402780110ae60dac88482ad87860f145fc42318022045c3d38d0882eb178ca02413fa57605d409f804f0f9e2fdc100c11707be013c0aa96e482eb04fc027815500220dac1d791f7022e0f7cb728230827f045c57e804f00220dac68392bb12d23422028c1f70589013e02884e52576013c02888c5121e47b40088bf90f4e04fcbdb8bf2827f013c5fc80110f4e013c4e589c702ea1fc402888c51236231c48791ed027e0f1496889db06a24e245e18bed17a616541dd86f70e3608045f5813f06f2052402888c512222394027811707be0754c4080bb093a431a0bad2bb009e2fdc028801113c22fe2068c6430a55014609f8011022e05d40a4836501a21fac02883c7009e0f7c0ea988119ae0ab4b3c8d02855b05d408b805101a2013c1ef81d50a720eac64283a9063e24ca100c1490fe214342bd8a431032243431141758fd6048402840d180a21fac0278011022e0ab41ef81d502ea08041d483ab187a281c5019403062a0344b9d96fd19f2340c3bc8624855b0da461e420187be0c147d3974f064905d608b89d880a3045c5f8804f90c605d4182820107ae4afc067819500220da4462891b118e243c8f688a50ad61e9c1e283512f6e10bc6509381307e4e241d487110e261f8c1d1826b05de0ab461c804f03ba225c48486e718fe339c18f86f720b5013e028804f0b210ab6b868c8b10d23432100c3c5034f231448d88c7250905d6431817505f20f141d5801107d622f48f693890b32162cbb2417590c604fc00887a7022e05d41b48c85140a282461e83c5060a065495f83d7019e0ab43f883bb07460e84135827106720cdc1008d03063e37741938cf919ca02ec76881a72a525bbcb549056864f05142f18600855b045c0088afd282e341a0bac17506f20f5c74b417587be05d41938195257e1fc41dd83d7019e0e8c1d082710672045c18280110f4e0f14ae3963707da230c42c8cef187a340c50487f12b9a339405d8f650206335c03385850d2105d608b80110bc62bf444c91e507ae0c141e292a120fa422c82e8df118de05c40ba82ad1cc6455c80482172039226600888d7282e322a434c31f20b9218e3f592bb257e033c6508cec8c0315ec2e988190c011fae95d81171a111e0e182905c8d231a2465e4351878a0d4228ec7e52f3d056e565890e827f056c28e88c5121e04fc343d5371539189637b88988a3b045cbea413f827e056c272c8c5121e391cc79415b822e2b720a5d2bb15c904fe08b83df03b24aec8f28aae822f052c0ad80110f4e061cad384e5239604fcc16814b02b6045c02c925f19ce0f1c3f58adf0b0200440c3830501ae54dc43481208a1f13ec28744e58a72052a0adc15b257626740a5415ba576343c09f814b030e06a43fe83df305a143c25984cf313d052e343801106d218942c084e50e5e016408b895d0b8e15940a5815b0f4e04fc2e889cb138e2f0c1e297b710c61e0c4bc8be907761a0c03f96ef0232147428d877908321cac3bb86f1219e1a44c00468789ca1a1c0a546258296056c272801130762a72272c14b02b62fcc0a5815b027e045c8ee925d0ece2faa0adc13f25ea065409f87f102b6045c02c83db0b8e00443d383d7257e033c1e282012c8e1e0a0adc11700b20f6c46084e50ef2065409f87f1022e01641ed811d02b617441eb812f060a282c31283c50752472c7a7872b05460e8a460c15b15bd1e0e09f87fd09660044a3a83510b3259f445e415b82b604fc8ee811700b20f6c3fe8ad513ea60b425991cb061e18923bed0a5283e3be20adc13f022e01641ed815b08361d9e8ee85d10ffa1fc4c1684b3019202fc77b94390ecd056e08b805907b604fc3fe801115ae5e4c035811d305a484c0ad417ba6f63a9c0bd4767ade62042272c5c711820042246c3bb30525444867414b860a4aec49592bb029612348e58ae514421892246c13f07764aec0a585c70fe217440088ae5132e5e4496284e482df0324776414b827e045c02c814b07b504fe182848d02de00440c39423027e4d5cb8680d72a6e16043b3413f891a04840b740d1878e061c008961b2dfa58ac1f6813f02821df43c188bd117e47b4a59961510e64e2432880d1016a1fa499a498b8aca1e04a4e416f931605bc97f8bf6931705bc4c5848d00222b8cc1d8d0c93cf5edc8ca8aea931705bc4c58bf723960c1424683c5022e01641ed801107be0f5c9ab8ae3025e04747ab8f4f070b0c7c1c2498b891a0f1408b805907b6004421788bd117e47b443993892e7a4bca0b7c16f09191fae7d68010862f0c5c3f5492ba5fe2fe2246d2bb1a2a530c24648f389e64de2460c11d06d61392246d2bb09191fae1b492e92dcd1b3627e932c891b584c24644e5a37e150494a448d89ca123497f8c30891b1394366848c8f931e941b487c88d9b00442e387810d9a2fe23e4d2e90f911b3667680bb23120f04182971f13ce0faa272c48d09ca29e458983050c4b00441b5811d0b8e159447983ef0a8204e409e88bf11824a544398683247a325c3c1819f123a056c224800089cb24ac572448d891a061c08b805924be13948838ce30176) (ReplayFast.packedGroup 6 0x62c10581d3064e04fc0278230864f1354330420b809e2b7209fc20b009f074c0c58275064e013caa983b915ae02fc0b7404f809e0de409f43858e02339c36f926c86f30734373413f830e2b8c3f2972515ad013e09f9553153a0ee4027413f827e16040e687b9071609d41bc872f0e02545c3ce87b5132a1d9c5f54379839a09d41bc83810f6a2fcc5f593f7017e12740648fc71ded0de63da879d04ea26545f580bf01923c1209fc275027e0e1425e870106f23f642da8b0b0dbe2bc225ecae3153a2b5c3f281cb159e53149fb93e9019e259c56a933f15b10e160a782750f3a0e1425e870115c62b8456b8adf2a2e1e043b3c0bf01923bfa2dac6db0dba2bd225ec14f27ee2b8c5708ad715aa29c48f1916e870b072c54e4379839612f4556413fb22e451c99381cb099e2ab455085cd0dbe0bbc09f432783a6062c1bc8805070a09d405c80c9064e0c4c6554327830e0044193438583520e148ee80110a1e16d43c38767198516d60088ce311a234c21c2c275095e032405c85b486a30d443304379831600441c28379100a1e348ed480584ea0efc3fcc2750fd703243e7c0b91dd90e160c5838506f11e1e661841b1981189668f841b1a510e161c2878704ea00441df96110f3a18947dd478d83922f9a3c3c625228d1cae75994c12e524492312c1c9032116d62ba87f101d614342e885dd23ba5bb42da93ec83a7074c68483af0c4a2b9237bc6df1e011b9e13a8691817254aa312c1cd2aa616043488d1485df1b7c40241d380222b9466887b517f1062e0c581d30c4a323464282ef0dce3222177c1870966004463d91eb0ef20bbc4b8887910fa31fa373c187190a4c94259462583161b9c37b83b70c491a563bc82ef0d2a259a37bc18b03a6061c06b936910fe21cc43e8cec8dcf062c0e98011075e332400886e7198e0f244a746e782aa06a43c3462587961caa0e9c1d30c4a3212343c68720f51896312818b03a60f2c3c68d088d0f595c84546258416074e0c581d30ffa12cc31283bd2aa60f2c84583c915c918961d787fd09660044c168ccb288e330a193c6251a51074e0c581d30dce1a1c2c081cd064e47841c54327839a1ee40a785c7064e322c2fd8c830ac6527408c95948d0f074c37b8ae30afe06a48d1877905de1a1c4b3478d876e1cae1e4908a8def2b84bd08ae28dcf062c0e98ae5064e3232348cced11b223448c68cf687170e040a487b3194a612cbcc4327839a0edc7de41d380222b4c66886910022333c0e9838b068e332a0e9c01102921ecc8828cc303a62344193843d19891a460088cd1199e061c9988ccc83a71ecc0a491050b9e14342e6837d209a1774af2857f030e074c34896552c3a10f437387790f2a1e34177847d0c4625c424388790b6e068c8a181192ded1b9e2e7857f27da4d6c3ee46918b9a00446998c271a4d074e0c3801111a2074c694462590fa1356a9b887087bb0eac3db86890846463a1a8d2ad05dd074e4ad870b28ba2b0c2a0928112fa4eea0c5c1d303160d441ee8bf1190a0ef434883d1077a055426a907b08065ebcc72459185963c8a1eec7fd0bba174425983bd09aa15d4c5a8de90fe22fac05d83dd1dd913560aa862486a3062c0e9801118f633245f3801102aa0d440978cc7023a0eec7b0435182aa0eecaf9857502a217442ee87f1032a290c1eb92bf2b9a0d420c5c1d3031613545f88c850b220edc348c373187a47941ff830120a916466428a05141234240a883d10b221a449fc8d0306121b9c18e81170e1a41440ca843f03ae122a373c3d127f2340c0a887b306c24afc803870d21311a461e8955f0d21122e23e848a8d2334140aa965d20f516461db8c848a7341ec272c3ff1f79135627284d517ee17342c8815517d614e498292871f56173c1fd8625829e04bc4aa453982aa2fa40358539029e04744214605876e527a26ac1550396478426a44e589ca2fd45fb8bf90b9a18040a7811d131518062e685cf0c024a1c2c8460182aa2fa403585388b232fcc6138bea8a732fac5798aa522f113960e581551c3e135692a814e8317074c0c5820b0022333c2e68cc3184e332c26a8cc7023a252c42187791b82330226ac011198602ec0aa85cf250e33045798aa52d890e6e26a923e8317074c0088191031633220c8c01117cd062e0088c7b02aa062c1ed96111296333a0c5c011075e333c2e6818b1996309c661418b8022333466785cf0aea05540c589f702a2065495f83d7019e0e6c97c81190322587466186ef13a202ec432885512f22b1c9cf934f186a1c1c16b831f020e1d8427386a119810e6e2e785dd0f6e1fe41cd443f8f6e0ce498343af802233421d5c4f90c0a59521c2c01125ea2f9a1bcc01115a50d4625f83a30742441413895010f7a4bda0e9c01103a631ec1a88ac90f6a2f721a8c1d306a10d7600887b918f50d460088c7b06a21ed45e94351802231ec70e8a9a869f15ec0a492ed244e1edc3ba835c864f05241a7843f194d0bbe2e6919083a7074c17741c386ea0f440f485e303850bbe56e820b04631ed45f8420b80223322100d1371e3d074e00881d325fe2f9c1e58375076e2ad20e9c01115a6387454e41a7a9f6397a02cc1cd1f79013e0e58fbc802301640088a5d009d04fe43d9714822f1ef41054059a576045c462891b118e01641008bf906a22f4a08bc1170402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b45c4408d966a01b45be405980b2022203ec2750422023415182b7056240cc7769005012602542a785a30b4a17442e794fd074a59c403e812d0c860e64c7483d7043504b684796d703de1c9c4449099113a1aec136407d8882084403f825d048601f475b812d2126406c8478f610c5a194c0f790030a2e224c84d88bb2cb61efc3404095a06608446f48ded1032025472f8097211e513cb798003228e03bc2e78f2312ab028cab183a30fe259ca04bc02b012607bc4448891113a214413680ef01821aec7918495213212ec8484095805640cc049821104ba090c849901b0c5a566c44882dd10a23c8c060988b09764c9c3fc9090811b025c5038ab50a9e168c2d285d10b9e0e94046824d04a2503c959907b246661bc5b3408d956a397c8199097042209d480282c30dc6222444e9815011a02540628f23000600fcb6b94f28a9f5bac10d854f0e52255484c8b9f0e2a2eea503c0970882425c1088275053e0a848028eed30b2224444988d31176217c8478a071cbe03bc7918ac90afa1104b7585f70436388c230854f00ba09944aa88d8940f110412e824308c6424c80d90910e72391204bd0971032281c04b85cf14e20b0c4a5941f17262e1452f8ba694e3173c5039005042209d41508eed00566164448889310a2234c41f8a711cbe2b2607e90910be63ef2538c25d26f6424c847849b10be111406089912122023c84c93dd1e45025e84b8a07200a206418e821104ea29c48198ab51cbe252c3718b75156e222494c889d164e605404b9220940f0abc8948eed211e281c24d8b7c92972ad472f9033212e0c741088275200a0b0c371894b1112224484c889d11a660540468095018a3c8c01f84bb1587423c2239090956b40cc12782430586406ca938aa185ba3c8a538c31d042209d414f826f05424014776802b30b222444288aa12532160494e85f714e2397c0778f232536587c051909920362ab6174908a94e305b4b5297451e464dec0478a71211d2a861089859112622ec44888d31112225431988191542397c556908f01de3c8c55a8ab7970a01ac5484ab5842261644478861005603f48488ab50976424c3989098956b096c9978f5920f6010c28a8f6102b20492556c49b10be01ac5444aa18422096412e824320f6424c80d865315422ab2557c2e71e452ab65ba8a9106d619f2550c7390e62424484c93dd1e4601341034a79a122124c8474a718936030252ec09b1e45290e894908e941b2a9c7914a07849e09444ae4a05a22e3a52120c21104b2093412d82411cbe4014849901b0096009c4af8891109201c48a7844110a9280e8488eed0ff3126424a87f893ef568c79149f5897643f24edc5590aae32bc80d49d99cbe036c07780f71dda424415784fb0eba511459b49d1950e01b453f49cb818a027c22b492b9256022472f893380d224ca4e3c0332ccd24ae0448ab71256397a4cec2d32035265ebad8b7a92d30bac84c495db006424a4adc57d2a1d25563949099129f1c34387494b856e425c39890932f66622246cc21104b6096412682412126397c802901b0c5a5694a758e449087140c84888431ad2135c6bc48438a064244276884291af0b34819476781fe03e408087668437236446b41a7843a084c10d9093034e4012499c06b18ad24ae0368aec91b303a406b8f2291af2c840748f08918b2c7c58e841b164523060518f2291330b94791470f97761c3c5d2487d9732106c5c5487985023bb2434d5b12035218e5a78b91019202f477648558a0e4242421c5031ac21384848483d8e021cac84b48199a961404848480596de2de45ba88ed16da1b6420d87f9a12e5bcc847476d8b925e8a25ec48109791d9e79193bd1dd91cae3958b5117261b7c5dc472b8dce12cc36e8b968dcf1b6ca2d46cfa0f64014c38822b2b62397a34acbb32e222e42300c2cd2131176e3d387e51e6916d600885cb0b9a34b226ac76d17f912f62ed883d10fe23bc81043e1828a4c02095c12b022659d2177cfb91fe23dda0d1c2750655062e76f8ffb053641e20c1c04f0ff2062a027c04f02aa062c00881a3077233240c1812f198e047417781cf1e8d0bbe13a8011257e0bbc8ee80b919823a3c03589991c35060e1dc9147039e09d41dc87f10aea03ac2578a430a1a17442ee801113e227cc1eb8151032a060caa0838d2a0202e475c8ecb101e4672177c011199609d405c83130656032474341a3809e05540c58275077e0bbc0a7812f0ace171c08e81a31a12341c4c5949d1a0a1de41e58377233e1f64a5d94d3071a3d247a5828304ee3dac7aa87590e01068e13a83bf029e04742e385671c3a068c8f587791f3e0f820d1c14f023a171c2b38155025e1e747b78995030e04ec0d18f4710e221d41fe8e47247a3d549b480f502b90f865fb949d17f10bbe0c58275077e013c1778d091a0e0f845f884bd0af21a548d144bd9a0e1f945f88187027612721f0c275077e47941fe80b904ea0324b2842ef84ea0efc70e84bd02760bbc13a83bf228e0ff499380b907c233ac06488d11dba33d4a4c84fb1a190f8605c81870fca5c94bbf83e110fe517467384fb19c10bbe68a866101720bbc67644bd8c022fda24ed3031a090de610d8fe4864f15fc118c1510d9d082e8f48966827f09d4395404f809e04fc0c580b904ea0ee40b741d3af1a3ef2027c04f1a0e) (q (ReplayFast.packedGroup 6 0x425c711874d04371804819407d80b2415404180f11e463ef407d8e5f1722025c3b3909110c601f43a6909911ae027680a82d72115025e041805920aa0c245d74083813a0324776809700b241543b380f121223ef479185f50be6014c22f84fd09f6020c94c821a8107032404193d7006e445484795711eea2d3222fc83d0ffa12cc18980bd1725027604b805920aa1d9c848809d09fa13ec22f8eed2a4e00ccc5e8f23018a5ed41378fbd2da2295c8478a19118a03645c68b9b08362dfa22fc05920aa1d9c848809d09f6025c05680f11e46014c711903305821d34300409d80b241543b390910a9e016482a87672122025c6f48ded08be3bb401998bd018a09bc7de96d10be6295c0e6908f013a28643f8880506362e4c5c2841b174d117e02c90550ece424440c80f11e4612d404b80531f7a17cc0568de91bda558c2db87f108be0724b52826f22660b0222fc0f11e46014c7de845f01050b2e07d8eec812f397c04b82cb1dd9153e7de85f30a9d0b2e02c905503e2156c27d86951e46016482a8de91bda0b2c16a8fbd2066422c2f9964a8d2b156c02c905503e213ec92c455b80b2415407a8fbd1e46026c062845fac5e072c182830916e907c63b39090812f397c02c809581f6415203ec0ad212e0b1424d8a4280b301f404a886301923bb404b805903e24a1c2d285a30b424fdc19281cd03960fdcab3821b140a0e8a0f8c4410e5e0844350824f0486424c802901b00563914493888b03e1016604b807d012a0324776886308be13ec3aa90990eb6425c2ad80590649156e127821b200a156c14d8b4b0e2a2d5a22fc0c91dda4c9c848937b0ff2423c5be80f3088a3c8c7de909322c60974ade8089166a05c4c38434d81fa424204bce5f012a0324776886300fa03f484884fb0eaa426410d819501de3ef479180a32116025c120c2e32065025ea398de91bda03bc7de8f230be645543fd85b6812b01f404a8b91012e09041a68eed2a4e00cc79180c501b602849f18b9c869b0c7c6f48ded068a425c3ad874f0546424484c9033311612541718dd7211e422c1aa846726390d1624c849b2122118c847424180fa02545c8831f16762e0c49584e721221d748498679194e2ec204bc31f1676397c0368b8304823bb407e809721221d6c84b42419cbe0a841579033200a511411582170ea641ec80d9099068602c204bce5f0642126407790911f7a3c8c3aa8097203e426408fd03301630b8c845409580fa0c7c13a872f1bd237b404a80b1088215f494384fd0b9e047c3a78759056e0ac475b9099212611cc77690052b3a08644ed411f80fa02c427e909127ee0254190831f212e21441508eed09322dbc0798f2300a6028c711908b220e0f145cc40b1812a01f418f943f1dda047c393875b056202c208fc09500fa0c7c044829f016213ec10d94af2f6902c6a1f8eed01121604c0893272122608cc3185f70ff205c4b52821b0b422cd436784c8812b01f472f8095250e4fdc27e9091016202de07e8eec8163397c15094fd014650ca04ace5f00fa0c7c04680950eb60adc9938a02812b01f418f8e5f011a425c04a8eed055e02c4a22875d005e29e2058c31f1cbe023459989d909ce3c8c84895290eba257204ace5f00fa0c8418f872701fa0a7c84884fb0eaa1d7410d94451fa62cc45a18b3701de0d1203ec07d175e2e4443184ed04ea424428380951676047c231846f211e424c12082a3056e0ac48198eed200a02c405b8219203656c484c86bb04da227c44696c284832ebc59d8b91212e1a5424d873110263bb484c96b32b6240b4802411f96762e445d784ed2122397c08f82b705623bb4802812da88a03bc10b8f2322c6406a08fce5f16762e446f48ded212e1a543f888131c8260a42e98097074a047c77682af200a511411587d320f5047e84b80ad0936504c1614097853e0a84a228eed08c2047a04ac07d17222ebc27690910a0e218c18e809500fe62fa04ac07d10c60c741088275108637a46f68e5f012a0a8c15b82b120663bb480280ef012e3ef4791908f03aa407c07094fd12a9025603e8863063a2e445d784ed212209d442190970d2a204c04a8eed05420abc4a540958a0e126c7de908f03aa076422f87e1028a0554120817e80fb01f441e80c90ffa17443f888151dda12cc40b864126c640cc140900512ae52fc7c2907b1ec2397c0ac991728120caa03ec12d012a0a8c03e8a070a9e04b604a82b100fa0d344508e5f156e04b45384ab79cbe4014a2282170c723c3c80d4a7194fe01ac599434d85620a8c2d185a529fa0e941a68a5f865a45341fb987107e52286044812da8120cb204ac07d025a02544508a07a9fa0cb41fb83cd12b6086a450c54f0129214622088512a4e00cc87380c52ace5ed410d4851a066425c13a8eed0586024cc0a889f223a217c847940f2b324c9a04ac12d00fa1c9c77682af287e401472f808d212e0cb404a94fd229a0fdc83d822b07e51c9e819909704ea02b404982c3302a44a4450908f10a2126c932412da12e01f413a829f05420cb48028eed025a1c9c72f80fd212213dc70e821a8e4f1c9c84784632b06424484984990e722e4a393c441005618cc42f81f391a622440f9412d85423bb403e832d053e425c02c8e5f01fa4244046849b211e02542e785f31eb251141f94095a81240c455b86d91682) (ReplayFast.packedGroup 6 0x19ec3bd9464823f0224042805720360884445404580b2179404a80231032424c03e8eed212e0a6c0228441068a118c047908e808b179440c9093099e141c397875521320114108822d11160222022c6510d620a6c0ed862700ce6164ace94ab2ff222244498569211e20fc45d953300724d0c485867d1226426c464877b089e103c303402380fa3bb472f8767025a397c04a80590bca42f484c81692126008c11b822320f6406c1a19123023d008e04a80590bca42f484c81692126194484b8627004611040968e5f00fa3bb422a8925124e2254466885f211e192c022818f04ea07fc11c87372035063e0118169012a01642f290bd213204b484990970c4e110422a8925113a02540c78c3304723ef480d80a31559063e04a807d1dda425c14f98172065008e04a807d1dda425c02c85e50046141a0b4c12d1cbe025403e8eed212e01646f48ded04a21d748b1845f2036118422c846b211e126c59a8069043e3ef4544907b30ba05a43e8975e825b01f47768e5f012a425c02c812d0046117a096c09500fa3bb484b84410e4e04b4847410d85a23c8a04ad05503e2025472f905500fa3bb484b80590bca04341629599211e12440c78506821b025472f807d1dda425c82a829500b217945a480f109360d14791908f0a0e13fcac19520812b01f404a8eec81430174711407d821a425c02c85e501920a841579033200a00bca938033156a0314a1f80a1009242440f781f321260864434807c83e7424402c958308ba423c263849309be2e320f7c4eb1669012641e81ee805f03241579005054240cc13a82f70bca397c017802721221b943718891109207cc791804905c20b9484c87550a0e110403881551f7a5e340ec41f3819209d415790050dc6224c45d8633054240cca9490bd211e42640f982df0a0e406c220916308aa424a086c10d2a4e3c8c01989cb20a9043682a810d2afa00f41f190328c03164480384478c0241521f1c8630189043672f909720aa401414782270dc6224c45d889111a601642f280c9057e027c062803b007e3d8484784472122043484c83e321261cecc018e4501ea406c89e8f2287c737dc07a8f22821b397c14782270dc6224c45d888f1166218431982d305b2406c791810d2126600c22a410d844e009c62a824920f605641b7810d07c60e54839407d80fa3c8a445d2a920f50aae163901a818f415401982ab22e6031c819886381361642155c5e5055640cc16690990e9a53742c84855aaea54c2428c74d27f5153e82a85e501ea3c8c2a7909910870b349ac9032907b08440198de91bda2064849822d043241ec80d8055291e015c0bb808508b611920f7c033220240cc14186331032424c41e844108c6423c2a181ef2132224c45d8454907b00cc88090330a0e20f4b0580851e46015c553483d806644048198243063e406c06382dd14b920663ae846f0a0d1f5682a80332df640cc3ea8590900b00ccadb47f98926264a0b2c4eb02c91f86304820e8fab415401e809b018e0a9481982c7203644f430046e5a00a397c6f48ded0422511410b822b0eba406c83d85030a0e1f541a4843508cb0d2c2ae44558e6256b20f9c72f0eba1d548499099089256b2017d0051cbe37b426781f3211e00fc3729445042e08ac017846508aa406c83d960d06920d2c87d46e5807e18cc72f86e3112620fc27584f52202024604886e483e740143198e5f004e07cc22340c189d603023b3c0ef1e451cce10c8e4529d66162393ce5f012a401414d8e5f088201642f2871721221184849944501de3c8c85e90990e62567238bc0fd1cbd043e819810f1e46153c300410f85a20b3480d810f21311b8682a8eed01fe4242248c441068a18c442f829511a603fc20e80f1126a42440498f23092240ca35dc64505623e12047c85f11a624d431880590bca10744c8808f213242f479145f58bea09d41448f852066182c8aa869581e63c8a2fac85f11a624d4318841d0e66024c047909920663c8c2f9c29f2721156e4818229112622ec07895af1e4642642a7c74d29b90d566f48ded05be406c1718243226e422c1aa917e8a8742f4ad88a0c883b00b488f841c892311bc9ee909313224262058c0590bca03bc79190bd2b463ef484c9033014602c2096d0051cbe126c14d812d1325110e776905500b2179407f8854831f415402c85e509fe063c0788f22831f00dc029952104ae0212087c23d29d9024635b903280471cbc72f80590bca03f4848875d0eaa426401184a909fd008e35890930ca2189c72f80591bce37ac011908f22524014a22829b0dc652ac88c959d1112224444985bd0922544c2b4844311c222ec48789130e2e19f48f687a70fca46142a1859b021e02440c740238d621944313802309361124be58a3f1196234ca3288e1126a24a438b86e10cfe19ec3d385bf046e1dec8cd44b58126023c4fb903288bf1794283834c824b0b6484c40e78932125484b8f43211d025e3ac9092810753ec162407d85ca426202cc05920aa020c431807d1dda025ca9380331e4603141378456812f01f4776809700b2415404187672122218c13a8b911cbe03d4791809b2a5203148478003004200ec01e8f61200a089c0f7888f10c204945c184f901cd0496035841b024901f604b805920aa020c3b39091172203ec0788e5f1e46014c03e834509f2))) (q (ReplayFast.packedGroup 6 0x69c61983711cbe020c82a8217ac16043204bd055212e085c84987690ec208742fa862d0faa3bb414a8c33012e0b02316d055043a425c802828f1866025c15f45f58e5e085c849865320aa08742228e5f059613fe01e905505a23c8c1a6942e888b397c84b862720aa4014147895f1866224c16280f511763c8c33f840faa52600a10bd055042e0dc472f840f05a23c8c84b9055043e1d4484886573012423ca7d8c33212e401416287f90882582a207d09720aa087c619876508de0b4479180b72c1600dc162437185a642643a8802c869b0a9402a421f84ea0a541478eed2b8a401210bc1a720a9076e0b881d0821f00dcb2f409180da348a03ec091042e076c776901b00460d34048807d0f7e085c011801103b63bb484b900505366164619888f11660cb41f983ff06e241ea048c72f00fa1efc10b81db1dda406c84b821f200a103c31b90930ca6189c33e8927121223343138023017202ec0878090843f1cbc3df802300220a6c22e8c3321260c843ae869d189642442788c4680fb085c0ed807d043e3bb480d8023069b0bdcaa1829f20660cb42fa83f2843f406c10b81db1dda425c802829b18660b0cc2c8889112a2244469807d043e397c52f908b05d242641738f2327ba424424c8c5d18b5087e61990050c66406c0258a5f21160ba484c899f040e0b9c32790931e461a9c4fa863d158501f684b81db1dda085c10f900500460d34207863700fa00dc83d965f30dd103e7768e5f004602e407e8c3321220a7c3aa988a869b004462783212a85087e0118011053630cc1908c34842f406c10b834d09fe111410f8e5f05ee103c14f90331f7a0cb42fac2db2f1913fe80d834d043e397c03e9870843f087c83d84459f7a0ffc1964217869a406c10b8e5f065a13fc2229093044214e2222c63f088a18b227fc4ff0659085e6f68de9042e088c10f9005212641ec9df865b0cb23ef41ff985d03b10d360ed8eed0bea406c1a68e5f0c6e424c110807d20f518de3a9863f0c5b49bcc45434d8446424c3ae834c8beb406c8029871042e397c03ecfbd07fe01f2207cf852b7a19243ec41db881e076c15083288ab734fc0088bae83b7103c80d903306520abc52f81da8a9f01f47de440f881e150e15080c8881f103c157803d285e0b3480d440fb1161d4c3aa9097203640cc802909321220a0c10c840f05ba423ca948f2289ff1394c3844b580c245a224ac7df0b060222248c4910cc6401c10783d30f76018c41685b10d8a55aa248c6570e521c940eb86c7270a44ea235c44322c1119e2798d4c88c7118c8008e31046e3fea231c463045608b472c4463a0ee08bc729445d8ca618b433e94eb2b35116e2ba852e82e705cc0b3855c88b30c545bc4455860a0c0459844458c7e44e2221c5e326a1108601b95ca883b107470380f11c25107607a80fb1cf1103e22287f887c718ccacf86e286ab0f4420142eb8d7a1d3c151940b0fe21fdc0eb86fc85bf0b740f78f22825b3bb40968f22859b302479142c785c2422a155c29f065107ce3aa929b13ea623c32f93c683e3063c8198aa1031e40cc0f7cfbd0146076e16d908a831f1b24073416985d63c8cad1988a825b03bc72f411f81ee4242087c24f24de0a7c324864b2136423c21097431ec1039e1509490819b458c44c40c785da422a060c2a5230102de02980848163198c04ec6c925761c9204bd3dd0219025602b824b1009023e16990992722043202cc6630d9212ec95d872c80ab0b1c819402d82024242015c2ab2065008e011802d011e1aec0478023008a3bb48028095212200ac14090332b461a52015c02b012a424402c84eb169100ae04a9091012e11048028023005a023c0228eed005612d402c8de91bda09d415180c12066213c446809d211e560c01c8467212618b4acd8211043208b480d907b2b6242641728f23226e01548bf409d8c6e125420e4097804600b404780451dda01647a180e7211e2df42778445012e2e4a04ac08f00461d6c80280950e0200b402c85e50a0e118c84780451dda027414080bd20664d8c32092d52136338c7de85171ec205b4097409d812a00b402c85e5011e008c3ad850708da116c28184cf05ee1b445a88b49013a1c1c3a28719128d02763809099013a1334bfe85a10b62033437f409dab460d548194095805a01642f2808f00461d6c283846d054640cc2a1909906aa2262047d05503e200b404780370046191482a809d10a207fc04a9098813b00b4047802320aa01642f282a7021d025611e899c811f41540f8900520aa00b401180590bca031c776808f088211bc849862d0ab5023e02c802d0046031c776905508861d3484c80f11e460b34819809d1f7901f60b881d8805b397c03e9091016e00b4022802280fb397c0168023008a02c47764045856e0322016ce5f20aa0b2c82a802300b207c42a78e5e8047425c03e8eed0046424424c8095005a0114127805909e217d4491908e808b01f484b8eed0046424424c900505362d24016809500b2179407984f51e463ef45c980a3063e0c8484581ef16de07641e2817117321b3cb7a402d80fa3bb401187172121008e04a807d1dda425c02c85e5004620648498627008a401412780372b32423c016849b13662cd408f844110be023c4698275051224a47c290330c92448c84d881320362e5c32986e70daa) (q (ReplayFast.packedGroup 6 0x102c201834d1e4607c4165421f805e012484b90330d6e00ac8028283006e087ca588247293d087e01190330422425c14186b70492092c20584031cbe0d341f18f23017607c4776421d84961d440168e5e806f08440118243063a397c90383e2805f00bc819802b0c024152017c02f005600dc33195b1200e083c72f8f23000607ec157806181de3bb2026c27505123e1c77640378056425c8198049005e013484c8061043a13946f68de920f6020c84982371cbe00dc6eb40838c7e02da030d099212e40cc13a82891dda00f4a178898809b1adc190911b28b2020c026908f2126397c77697cb0c620a2424d88ce805f425c819802b200a0a0c0179055057e30cc11382291cbe3e44849402fa066425c8028283009237b46f4802b043e426433195b1200e083c0308257005e1b3ca22837706966074248402f809240cc84b90050506087c84c802b2b62095c6198c6b005e0b0a12bc75306424f7a10fd097050600ac0f9821d85ee30cc1f9821b85c65e320f9c53900fb08ac1168062809340cc01180110056012403e8239047a4154bb18e5f18f60d341608f23088e44f4016407d8092425c8198023002200ac802828318f60b0c15f8243063e00bc69f4049a06600ac024905500fa401c2c8407d8092086c82a4063a126375472f4049809240cc01581f30cc656c4803820f1e46018c030807d20f6047e1a182c680fb397c01180111bda37a408f8c4d00fa087208fce5f0eaa047a0f9c1f32065087611b909283e742647de82e305ca23048454049a12e40cc0118011005640141418c7b0586085c01180112066425c802828318f60afc161802b009207cc83d404980920cb210bc6631ee6083a0f9c343290901260118011212e00ac7b98dcf21261d7c1168049005e312a0f8c05d03765a2a0f7d1f30805074e0dd97b8816f19746e780630969025e304860b2b82083a01bc03700ae1084c0d8084810708e47c286091bad01f631f9168809b025cae1800d0fc100ce1228f871b9d00ae03e901b0066013482a802b01063bb41688f2303a602dc19541d3a0aa0b1412b4083a0aa406c04182d11e460b4c82a901b042e098a086c27504e5020e82a82d11e46020c72f825f0fe900ae026802b20a90136019901b212e01f417b804d2126023c819810d0e621ce484c909103e63c8c17381d2821b084418e80c91dda0c8c17b810d200a07bc2f9909905d2074a0f7cf2305ce069e1e5908a821b008c14d98590e6632c4449844109e202ec41f90911f7a2644282978d213212ec557408fa0360bdc02ac2db03a50136019807d063a406c84b821104a209748028e5f0c660b7c81980c91dda0a6c0778f232722195484c40338046004480d909703de424c01990550e760134776829505a231ec79182c10656023c665404d8066415480d804d034e015415289990219069e02681ef006601f42a78260811f1da49ee8760809b07bc0199055203601f41318055054a023a019d09703de424c80d86530046004403e821100663bb40d3824f04b2401483d829b30b231ec444831f058622540f887310e72426484893dd1e4601340ee41f1b0b2224c41f829b0c4e11742ad87c3017652ac37586b32359069e0198eed2036397c0d38023002207c4819829f017231ea0f8c2dd1e460b6c10e41a780663bb40f790930046004480d909700fa0844802829b30b231ec44982c3107e22ec077844b1e4642440f9909901762642019c1ef0046004484b807d034e093c0199101200a40cc1418ab518f5069e80d81f1055e00f4a1781a683e3424c80d900504ca07c43988739213242440c790bd059907c60f8821f05060b7446c840f1e450d3622b9054868b008c0088cca85a70a9412bd39106e107be0118011212e01f40f7905505a63bb414a8c7b058a095c195c0fb1cbd0b4e0f7901b09fe0b4a02ac05520a90b4e84b901b20aa0b447918023002240141478c7b057e4ef4041c2d3213204048488751010507be80d80230022425c03e825104ba401472f81ef1dda0a6c63d831f058603bc79180fd2122020c84c82e9043b422c80f8fbc83df087439781ef043f40cc150832a83df406c0f781a7834e3c8a10ec07d04ba425c0f8802f0ab507c618f80c8834f07c44b440b784a61fd204bc2af2951020e32b89f480e307640aa80710882141a03ec07d0046004484b901b20aa020c04b90930e76087462681a7043e00dc2228c33069a3bb416086e105a23c8c9ee80b7213211041a28770869b4154849821d1866020c0118011212e1cec62681a7069a087a222c07d2036020c04b9093034e415410e80230022425c39d8c4d043e00dc13a9763052a07fc9998eec843f415410e9097200a0a3c61982c5042f0b3c168908b1e460f34b5341a7a0aa08743298e5f034e085c165821d0be9085e82a909704ea5d8c14a8eed2666570a0d3d09720aa1cec222409780fa406c04b8e5f29f6025c72f909720aa087c0d38c33200a0b1410b909108de50fa10bc21f042e110423487f9211d025e0419055212e025c165821f034e17d61a68c32812f425c82a821f034e025c619437185a6426204bd055057e0b4c07a909902023c8c32b89f52121020e82a90970e5e025c3df808321261da43b086530c4e0874168867d1e46249444a837127ba01521b8d055043a194c39b8e5e8107415484b869d043e) (ReplayFast.packedGroup 6 0xf1c09d922923b2163491b41e5872658220e9c6d90ed9069e18883c700220fac45e88bf23da23949c4858b0b2a45d45ae418f80222daa0bbc01116c905be21183aa82d3170c785412da0b23b4407e8e4a824b3f3c7d281011c51047e2e48ce281cf00441d480cd810a2caa063c0f901fe37ea060c0fd1ced02c61b680b91d8902768e1808e8137004454a8d7f14f902561ed88ec811f1714b5d4085aa6e22f421740559a42139c695404595b63162018c5c50f021594afd402d8aca176a011ce5f0046015401680310eb60c8c1909091008a30cca1995a3013a40cc802828102dd0116016802300621d6419083232a7e5112018c02d05ee015401180312b4640cc022909904363ef2022c023010a02549604031805a397c0118f2301de0114776402da0aa397c011802d213203ec4218eec805b00c482a802d1cbd00c682a80551cbe008c01890930136023c803909901f60404776909105760324283900504ea11040f6409b811e415472f803101f63bb404d80c5007a52c2047d0551e46049482a8f2300aa008c35e866305aa031c392403180aa19740478031226e0154124949e806342640188f22811f37b46f48023011e092420183cf1d81023e31c80b680ab008c80d8055011e1d3c060408fa03641541b88e5f00aa4154016c0230e9a00b202ad01b011e015405840c182d2426202ac2f700460304ad18055206503060118f2305ba40cc15183288163406c82a837120360e1c72f9055005a0b3c063988e811f02c406080232b46023c81940c19cbe4154060802c818f0f3c84540c180464a3482a80b120360304a8f826706ca0dc401186bd097603b4c47928b0fee20b41e086868183415401183710d7a12ec9f740b19e46406c4b4901b272e0c740588023063a107c322837304c902c6791802312d218e420f40a781d2587c05384c4813b08e4158953e812b1af433183d30e49021635e916a80af375c33280571b9e0ddc653849481070d24232407daa0616da01cc0892cce160c01c847280c7105420b8a14806f1b0c01b4059801a1fca026cdcd1bb60a346d840378fe2502a019c69f0d3a0212017ce891dce145c775402b8c825a82013cb8f1d35008e0158027005e448c82a8023047a397c01980c1059500ce017802b0046009c891905504764264019840b08060b640e98f22806700bc0158023047e424c84b802722461d8482a873b0689008e0158027005e448c0118033200e0f2c95f81ee806700ac01780270046448c01b905480630b6482a4023a24641540118663200e3b3c060841c8047448c82a80230022425c6f68de921321cd40188c4d0106424c16b823321160d0c83d4031a246415484c876118aa0b64791402f804e00ac017803100660134331943722fa0f3caae404d805e41540198037a1320b5c0d340338062401484b802f20aa0a3c0138023002200ac63d82c5006602c482a821d0ed2016479194db006d00ce01780230022401484b9055051e31ec162802b21320b5c16c908b1e4607c47de4031a00a425c0179055051e00ac0269099006600c461982c505ae0b648458f2303e20d0c20540318066425c8029055051e013484c86b10e6a0894113822920f6397c84983750cba0ddcc04908f006201848488493204d018623780888067401484b9055051e0134011801118f600cc162404d8cc6401c7918dd7006d00ce84b90550046004484c8735006631343b0876518aa0254791803781ea397a019d055044e08a4031402fa00a009c015802f006e198c0198323013900ce84b8027006e00ac3318033013900de01582452126425c84c86b10e62013401b831d00c1013601582452126425c84c87310486397c1088027004600440198d3f0a863bb414d959d0882117a019c02300220c7c064807118f500be0158027005e56c4803818f025900be0139005212e008c84c86b1005e047c01990930e62150c0264061819201c2019c02b004e425c6f68de922c635247918e5f006602dc30580e700c100ce1908033186601c614d8eec805f426401390050046004401780710e1a4aec6294071a12e426435880230022012463d82a1009b3bb405d94aa809309d4192402f8056401403e907b213237b46f4802f288a375c3328349195e05dc196875f08da0222017d1630686031c7914027a12e37b46f4802b005e1cbc013804920aa1cec849823f01050126013802f0e5e40cc84b8ded1bd200ac17b82390092426433195b1200e397c041820f1e46424c038804d019a30cc1f982e12f19033611b853880e308e4196404984721cbc6f68de90e62020c8494027805e1cbc81980230022425c01590050506009c82a82bf0e7a1cec39a8c7b2122424c84c80490492100c1a68f2307a6623a024c023002231ec6198225044e41ec72f83772d1d009e017872f212e00ac02482450486424c72f87310e7242648488027063a032477680ef1e4612ec0f24027a00a00ac02482431cbe40cc84b8283048a424c4af8891109200bc39890990e72424401382110e5e008c0088c7b058644f479180d500e23ef2024c2f72066425c8028283005603340248c3307e60b0cbc68241042e426208fd00503e600aa066c02f0e5e0cb2024d0330056012484c90070d9e047c7914049a066425c017802b0e620334849402f80560124017821f047208f411d90551cbe)))) (q (q (ReplayFast.packedGroup 6 0x39e027857f0bba0ea4073986323125ed40a29299078212e42cf855d0f4a4d344bc91d303a62d92073c3a9150a089454840cd96f22a540668bb930c65ed494c84f727a2173cb8d817b17c5027611d8b5d013a2f0412f8bba813b08ec0458b5d009e0ea404e832701ce2dd41658b711636074cc32896681cf0ea45ae808b0476013c04e8315064e039c1958249173d0cae4f18b64864f013c5ae808b047602741d492ff062b2a2c4f18a90813b2de45dc8a951746027418d870b2f6a033c534866b194d0b1e65397710cd61de43e6423b96b2022c5ae804f047613ec99382c7152e2eb418b8b8b10fa139c8529439281e46ec9bd9419201a42b4735822f16850b1e11d808b07520c54163431789f64fa42bf8fab0d3a05c48eb431589f6618c541423b84762daa173cb8b289223dc42e900b219a2d0a11dc3a904760b96042842716410b1e0428b188477022c16383a905ca13f426781a904760b361d482cc85cb618c166c42715150b1e045804f17822a541d480cd039247fa15dc8eb09410ace1ec8e0c854b02f41878ed91d723b2c3ad919c83db02f437b408b96d62d640aa804f0752022c0e7828904c207b40bb428982aa4fdc8668089165e01a4715408b96ba013c04583a9257e033c1528289165d0a963d9857f06f64c1c3ef87db071e1a6447d97cd0b9e0c9a144c31506ce01a49f383ef117e230c8e98859021213b424b84992f462ee2045c3bf16ba013c0ca81550afe539c0a892bf07ae4334045808918220a0e0aa806914e1022e3d9973f0afe177494384fd0d3a167c2d185cf0fae4c7404593091c460e9c19c88fb2f4a3e0c32382b320fd0876008811d15a5013e15f8b67009e0edc10e424196421134596421d809e09048a380c916ba099c1dc81cb0b9e15d499387b9043a13f427d82830dbe02f478097290f8e4fb2141ca81162e2d2c1688b46843b032410e80bd1689099e1dc8b6884830afc5b3804f07720afc5b5804f029e01fc1d485c304ce2da43f287810481099e0278b690f02531c0e58b18843b1c043958f0080ff0afc5ae404f8bca0ea403f804f00fe0d120f8c433289249a4940854112fa4d320d3c16d2e8901fe163818f065601fc0d3821d0ffa451c0e485cf0a1a16042ee83a90fe20eec52995411f6e12cc40781f1017a3ae478082830dba3b2c16683912dda079210ec7fd228e07242e793270b0217741d484fd09ee0a943f883bb2a8212cc05e82cd0dba3c0440798852bea3c1477284611071069e195807f034e451c0e4932700220ea410e81f103e65b844bc897d04364a045ad8b6528920d0a10ed14703920ea404282d8834f451c0e4932709fa13dc04e80110752039c1e38b6506365052073c011043a2c9a04ec01105ca0b6203fc01116d601fc1958581013a4bd49da87fd07521fc41dd80c90966039c042824681cf0c3c2e8801103e202f476e80e710221d6c16681a71631039e00894391dee106c5ad409d86564bfc14483a90f5e039a03fc011065602746768bad0b8601fc3fe85d125ea4774b758b2d17762e9424080d914f6099a03fc011065602745d68bc10f0233b41d4807f1776586418b897116862404b5596ee80ff004404e832b178233b415d8b2d01662eb43c085650b0217741d4928709fa167c17390e7086a58bcb06830500fe05cc3e48b4285cf00445968ced174a135c16dc0d92f590aee00898632f6a13f427b80cf177621045d2409d80220cac04e85d125ea4774b7582bb05ce091a15dc2a50b861ff400883a9077612cc16682bb16bd0b36008821e854b004458f8b93193e2e3204ec01107520274a0b8baa813b0ea419583870f4e170c04e89e70022160416d8781131600c48e2811906ca0f84593409d87520cac1c3801109fa618c3ce809d054a135c166409d802263a4383809c854b004416e82a516410e1e0088581172e338c08f8781131600c48e2811906ca0f8458f434d883601ac63d80bd069a4e2ca0f8e6686e3274c471938c869b01ac20d8e0d26f63bda1a5cb7505762dc21a4c06b2da5013e0278b7686570b1c195834580222d9a195c01107520caca0b8b6a868713ec5af432b80222da41dd818f002203242598b5d017a3aac0e783d715ed0c96008974885d300441e28b6a85cf2e6c64f8ba685cb2e8c64f82da85c30f6c5d442df977a00446a242dd9746004469a42db9a8600445dc42d99806004459542d599ba0b4467a42d39f92480c346409d96d22dac3f2809d273d0b4621984db0bae15cc09d80d91f921a3447887c10b1d0b365a98b688597265c5ba42c796b20afe2f283a90305047e2e2811e857712043858dfc855f177428684af03ca20a2152c3c725250a260088b608503159c08e815c84cf0eec259426180222da210bc011152a085c544421d8022055410e8b9904bf29b45d2421d84be087423a821b12f1097e0088b1f13c62c8212bc31b241d092618d8011171a2e9410d83c7209d08ee5ad8b5f16322dac21991890fca08ea123cbff00222c8a122cbfb00222c72120d7a9100d08f65778ea484770f0431742338b0250aa113d4812391026e00883df01362a4a10dd1d30435089670481d2843f0214593421d80224bfc544421b8022074c5b5421780222a5c0e983c72c6107b60f886d903da07ce0088b1883db00440f68b6a83e300445ae41ef8f02338a0f6c7e50636) (q (ReplayFast.packedGroup 6 0xd8402e82050ac20bc42138779044a0ea41d893f91581109e1bb842192b2373c3ec42f1a19224544a1890f23da22942b08ae50fca26344c492bf019e170456f84f501ca1c34184881f284e1d1417887a90f5602bc36b86d3114510760a883d10bc615e41bb87b31fb6104610f8360881f491c38683090cde19b4374939c842f13ac10b43ef9dfa3b943e18f0487c761bc83d43e18022053c294811d033f02e41d8819e87b30ec4a868913120e24448e9856b0b8217543c0954d10061f140cd848f13210f5648d885d122648f40349273158d0f4e1ea946725965b621e7c4e520a9074e2df81d2834f15ec0d343ab8b8625920bdc4d702f50e6eb408f368733173c22d43938ff61c6a123c14f048d0e461be90b0871f013c520438b809e5f4a1c4cc33064631ea1c3c04f31850d9e28a8388869b1624208434b93ca303a1a1c0db27a50cae2a984be864f5ffc26242e789ea0c241734315923e0006000810285cf1d1c3a2866b0da209a4ae782c485cb27ac0a742d38e2a12c2144c3c705110b3618783c52e310b2e4dd801114650b1e5968011180906d60c381b4857f390c71c82151cad0ad6aa594a329c25222157ced91fce5352152c967283a25c2144c8bd128a391c8f6858d0b1657c2133d24b21d2147212fcf5120c2145c83542578ac2346a112c5bf23a9087e2868579195d02fe36d80bf09d24f3a10dc6db05fa1d0210bc5bd017a509a0f2c4f109d6345a0efcd811fe903962e680e4836b1734a8681b51221074ebbe950c82f300947ec40e7aa1a360448840d989e601ac48388c9247a0362072ccb5122221cc8e9969e81b3055c41940cd8022330a045c0111999013e95d804e80ff3f2c24d8fd8809f0afc5b582bf00fe013c045857f075203949a0914723b6133c0a780cd01b2039c0bc81df08362a0c1c0940d0ef256cc47f88fd11ce25b4c6a81d3076e2d420efc38b150d05e607380d9019a022c02780e5228e476c03f8a952e360e047e383b701921c04259872b042d039e066804f011603948a391db0afe0e2c54440d9819a022c02780e5228e053c9a084cf03be4fa40bc821f044a036420d80e7070250343bc95b311f223fc97d88e72892635410d40e781ce2a2a06cc04f0116077c03f80e5019a4d042678179043e08949f48b7f01b2095c38a81e4844b47fc53e421fa3b647fc54a4179a3fe2a22066c179009e022c07280cc82f3013c14480e5811607340728a8281cf512447788e50c1a0edc54040e5844a039c5ae84ed0db206fc07240e796ca089404583fb039a01fc027857f16ba039410f8179264e2bcc55284fb16fe01ac073821b876e2d2a0bcc57f029e05e45ad806b09ce106c5af89a9135613ec7c6821a843f04ec2e487e50bb20ea426b80d90a6a087c2c982570ae20b4c21987a5271d095e1db8b46843f02f436f85c90fca135c43d85348437022473240e583be2c6203fc2bf00fe013c045857f0752087c3fe87e516ba095c9a0914712b6133c07281d312ce43ac1c58a8a81cb022c027914712b64d0410d81df15222c9c5cf83813066422406c927701ca086c0458441076e4c54064872b134e17ea12bcb5d043e1f9403f821b01160ea40e68a9109da074c36c896721d62a2c27b9315215d087e03f821b03be013c045825704be4d0488191db12b6133c2dc8b2b17722e8c24080d90e16535c47788e522ea087a12fc08b039a0ee454a42579512554c5cb407f857e01fa124c4cf04774c9c0a7407f8116013c10d807f019b476c1db9315019901fe027821b01160fec11d96eb31d2095c27b822500fe0924276931884af00ac1cc424984362d9211dc2250fca01fc2e4808b07fa086c11d824907360edc98a80c92cfe2d2a124c5cf0436022c0ef8b27173e14d41db9315030a03241578b508477089403f808b0772055410d83df076e032438081ed0a510896133808a843f0edc645421b8116013c9fb83fb1f55085e05e8ef4841723fc2cb923083cb183471a94d683bf022c0e5804f220616948fd4179a87246ec3ec408b857e022a0b4d1bb2de61da2066c72b1fb102762b1816881172dac066809d009e022cb0187fd16ba05e4c5783bb11da170c5ba80c9096602f436e834b1e0213dcb79870916d905e604e80cd009e022c8ed8b5d150a073c4d689af2c061ff41dd8179181e12cc27b88ed0b860d2a066c08b013a2d743fe83bb019212cc05e830f19550276027808b2c062d7427d81df16f62e940668a9725ea027459641df819a013c045960309f647745ae81df150a2db45b898af058e23b20bdc0d9267a214c0bd41df809e022c06681df25ea580c27d83a905c9077eb0184fb059905ee05e9788819b013c04591db02aa073c8ee8b5d019a05e65b68155077605e41a688ec819b013c04591db02aa073c0668b5c81cf02f470640cd82aa580c27d91dd0e5e17443fe85dd0fe20eec0bc8195025e032425980bd061e36dc76e8e8f03ca1d6c15295452252414c1268e0d02b2077a04ec4d701b20b9c1be8faa811708ec0458b5d075202740668b7b17822a5c5dd831b01ce2cb410d88bf04ad039e5e08bbb0db2618c94c84f70b9e2e2c5d6817b0836429c83182b50e01033604e823b01162d7402783a9019a1f940738217043e2dd458d820b03a5087e1d4821f09da0c6c0e986d912de250c9fe8ca6842f2a1453e82171521) (ReplayFast.packedGroup 6 0x51409e85e30b82004410f80cd0a1a15ec0f285ed1222239404587f113ca174cacb847f090e12240e080bb0462127c3cb878f0832149c08c8127025232a41d495cd0c46007ca97843b22fe06f40d380648383004409e8cc2811720740668011027a00842bd808b147228b41aa83a907ae5442066d2bf002204f40f281c10e5e10243fe85c104ae17ac48888e5019e0f742108275019a331c05d801109c6106c8638a5b1826120c2f743dd802204f466043838706564a0e0d2bf0bca141c008813d1a3a10243fe80cf08420eec21381c124be5a5c852840d083618946958a2b081d070609e8021019e109c2e0801104ae17ac48d885d0bca347448a8943028a111c222877903824d4c1ee94f90232628c61a41c18b0e34a40e09246888f004469b97c519c5111600884e31985109e0088d1f2f8a345a204c13d00222074010808b1472413420444218b82004463d8f172e0908c62bd9289276e046420c93b2838319ac1be91b0811704f40088cd1027a00446678231027a1794045938107820704067950d121e47b400890d52f82330a204c5c10bca04f400882570bd6246c42e8913120e24448e9890f23da17543f2808b0f4e4e049cf83c10382033c204876f2a9a023c3c083d9033a066c3e28931091e44747b890d50205102667190d52f81022e09e808a86ab1704710421f827a1704008824b198903862c381450bc64afc1be87b307ae01e407080df06c2007c10f8129315101ee2c3869d197a01ec03a801f01be12249f1424b81b611e2118c011004204f42c387bf028a178c1aa837d0f665dc465383d706c218ecaf0821f049627f4be6941108fa148411843e182365cd21eec3011ec90d56af28a3685e301b422942e594960b120efc5e709de19dcb9c418992ea0f3a0aed72f1e8d04f63da802082730c8c204402180421794b724021a5860f4401082f1027206541dc87f1257e0e8c052815d299260ac3bc85d305c904e61e88021077206543f883a106720e8c95f80a5019e54441788139249624443418151027a0dcc08b917d02ba0c741388131029e04bc08e89eb123a1de420c81df03120c56be28cec83bf283c67390cf0c464d4c0fb864d0d3633620c4c11d0e1a0c247a9413193ca174c86781310c45057617881390bc651cc0b182732b2e5394409413da496244c91e87fd0b8204f40ae8c3f06020f820aec0991882277c4ee840e827b343c68996df188904e60a883d106ee1eccbd78361029e0ee44f583550ef2524c40987d9234600ac2c18f0e820b017489b8dcf2d91039e0fb8622813301a418c94828043008468a802101320f340ca82f12496246c42e8913247a244434185c1143e286c0c48d1102a24afc067847919ea037c073814f025e1e7408e891d0eee2b1c20c8c4306e6045c08283b709161bbc34b9606820b0c8c64580b905f6050cb8792d72952337435094b081cf492c48d885d19d602ec27597c1020a0c04033806b1886599466e40998042343418492bf019e5f04675402180420bc404c81891a2633b40738c8d06420edc27580bb1446289c1e681952496246c42e8151257e033cbe081050602019c0358c4519be0dcc3508117296210fc222409980420f34178924b122648f42e08d0f01ca32341db80991a265b7cabc8c448133288c51382f1027202640a7413989ea492c48d885d13d61de418492bf06ee1ecc06793730212337c03491591889008601081df05e2492c48d885d121e47b42f185c102a24afc06784790272053c286813d21aa5f0448f89fb13f2338466985772caa23a498e83dc827b143450b8a1319e633a405d84eb020a38fc2108577263a05ba09cc5c108f21f94925891b10ba244c91e89110d06243c8f6856d023a4a8c4f5891d142233cc3c28419084205742a08139027a499c40f82d70629108603380691c7e3104350834d89f211da0efc02105e2492c48791ed0b8205448f292bf019e11e40ef834d1a1643541f0d7c119cd0d3648d885d121e47b43869373273e4eec66d884519e5077e9258915128624443418873029e04bc1f0811d254627ac1db8d0b1ec213d4386830926750086178802103130f342f1815108424afa010c2f1249624544a18021079a05444a6837703d202640c48ce703be321a0c4c0e50e1a0c249a48c7e81330edc2bc850d079a06542f1815106ee1ecc1b0843f043e45fc213402185e2492c4888683029e247420c840d13d61dfc3c28779023a04bc3f283cd122a250c489923d10e6243c8f6856d0b8205448f292bf06ee61543d980cf03d20cdc1b0847900ba111c5078a0b19e2037c00f80210896150409c813d24ce207c17187130e2221bc99a834d031202bc04c444b82ba3f8c033806919b24d1c61f444789ea1c34990442186ee1ecc4428361029e017421089ea884f4bac24544218ef21082178d2bb15ca4afc067842705e20f34570898d13120ee43fe840f15be2b5ca4397c106022ac2207c919122a250c48d885d121e47b427a83091e4e5f04207444583ee122a213c2f1257e033c5708ae315ca246448791ed21aa109a178c2f1079a0ee495f8377019e100c17b8427af822b5a178c7b3079a05441bb836103d210fc95f80cf032a178c4c78ae305e2053c286857922fe2b5c0ef97c115820edc24593f90f2a2b7cac2831915610bc657287e5257e1ecc1e6815106ee))) (q (ReplayFast.packedGroup 6 0x3fda1d7cb6916ce4c445b542d7823a2b1a0c9cbc3068e30fa091c377075e0b5c1db8123079a1ed41b991e5257e05441ff8d0715ba0d9461e8d05251e0c04034814f1ca202240c99667006a59542128341254d0ebe5b182d786ee048c1b982d701161ed48f283ff16d2022c1b285bf150615b49dc890f122647b44838b2f16ce219cbac87a7273e1f2c4dc8b5b16ca1c1c33594b716bd0b5e09192bb01162daa087c10f1fed07068bb891882474aec1ba812303820ddc1d741c196c6048e1bb812306ea4aec1b982d706ea4aec1db81c087ab34545fb936b15c5048e1bb92bb06ea048c1e7cb1906aa2daa1d7cd0917e22b7409d8d07030e1f9424e42d7988224648f782d682472ef45e0812316550d56c288b6685af2f0c16b8c792c762af216bd4df1889070616b8d0506ca0d545fa81c11b464dac5874355977a2ca41aa8a9285af0b5c5b182f197e2341c0c393311a110b5e1b283af05e22fdc48c890f23da2fe43d3938127762a7416b82ed07aa0f3a178c919121e0bc41ecd5371a290bc648c8913247a58f417843af96320ebc5e0812382462a521d7c5bf2a1a243c8f69185059f0b3c54b439398da022c59f40e79a0a015c5b3401580ae2edc5948a9301ae0262006c019001a001400a80e686df16ecaa343558b7e0b3e03480d4846f3f541ff906883cb3d147dd819d1d5106f61db8057046e15ec286808b029201e418a8331057206f420283510f36191c31d82cf069e05b42f293ff03c90b3e2bd85e50b461484167817e86a30c540a4951102ba1ecc3ca85a906c227f424542b986763ca20dec057076e08dc2f2835106aa15ec0a48319062a0bdc03c81bd04de09c4151836f0572489c021820d084618f40f2436f876e372c20280570af6052418c850d06620c5403c95110b8217942d0836f025205b428f820d003e008c0eb864d0cd61ab421c98070f4a133cb2185ed019e244c48a90b7120e250c29994df1a262004687436f8b4615ec2f2852b02fe560c167c87703cb059428382cf215906f602b83b7046e17941a883550a1a15ec19881490632101418a82f700f254442e094fd0572489c021811902da06f405682c30c8645c41b781990856452c23d84cf0a0617b4488891511ca250ca6f8d0f03ca33b21b7d5110746122c2d387bd22fe0d820ded4352b5615ac43881bd1a150d56491829f29fa0ae21a8c3b708050cc60a485e10f7632bc7f94319862a05743d9859d0b4e16a43ee836107464d6c6ef431586725a0a178d4df15c90b3e7168c411a1619dc66d4257aa220b04162826f04e207d4311814d022d08de2f2808b03a20edcc24419b853e579a0aec7b30821052e1d88350828b0744203411b82ba3ef2073d5112cc103562b6813b10da53ba069c4e90e7e55d4bdf40b58ef20ea41124057829e15842e085eb0002034c02b818704ae039c05a8ced15ca13ac05d8c3b191a0f2c1ba9842816b053c2b085c10bd6035402bc14f0ac217042f5891b10ba244c46489070002034c02b808b07720f2ca43811b17d62f0c27580bb12720c0405a8119023a042c5f48a9d00ce05241ba90f681a7034c073d27d0001034e0a785610b8217ac487808b01a6066c5f940d3829e00043fe814501a6039c06b831481cf053c2b085c10bd600043fe814501a603560c39559121d034e2b085c10bd6244434184f5122a250c439890f23da022c4e489c517f2103c3d3870d0612491c06a80d3103e4ae433685990fd21f9c0734145829e015c2b085c10bd6243c0de80570237022c5fa40b58ac213c440d867905e1015e08d8001077202d41c085871f1e022c93e814f0b82015c49c8ced17d627e44fd83c9030e56a4a3f92d9234e33844748cd280af046c05a81190702161c1e587b302923f6c1b0805702fd046e05a80af000102d600085e501160744a8440af87020f2c9e487b30292329c1b082311965023eb9c85ea8003053c2b085c10bd6243c045800117ee54dc95d8d1480034aec0a7808f028a61342b085c10bd624444398187016a246c42e8913120e0554008814b1442289468980d72a9a1e043b793610232046c8b3854102821f140008c4506de5bbc4578cdf106a13c499c80af13a9023e045808f25762fe2047c08b138a27240a785610b8217ac48989071222474c48781450fca61340478bf4833754dc68740e78e8a1d1c313860707c2232c28d885f0341023e073954d0336023a0efc4f5063201b433b81df2b1a11420f2c4f50b8202ec36c86352f82128c383964880030c043388679046e00020a5c5610b825eec2f54145829e15840a290c904ae243c48882cf15c2244c483818703ca052a167d1b72a6e2b9212bc913247a2444439890f1c8e061c08e813b26d261fcc5b41458bca022c0a78a9d023a0512118c3810b0e0f2c3d993c90292329c4b99843063a0d8432e8dcf0d52556c35a421f879655820f2c98d15c6262407341c1a9be344a0ded6591a25051609781d11e8d039e3d391d323da158428485c10baa1e04aa6939f0ede1f948c887c502361944315859b07b21ae449688ab0c0e0cc424240cd8dde0e4c073408ba5760086010813d075d0086045821f086a00840e080cd09f2021c05d84eb004216140a285e3257e0f5c067980d2f8236cc777931d059e44dc75e40cd827a00440668cca824f63ec76e40cdaf920702045c1950042) (q (ReplayFast.packedGroup 6 0x9040e38015257e3424b2e8d030f4e2b746f286750a4601a42b989e92106335c72b870d19de11c4a7d89c7210e24348b2410f804200541e940218042003c0ef83212576043c95d802105e2003a010c24103a2003c02b81af03be0bdc190802117ea0f2c00a81bd1b463674100c0d709ea0bca010c20117f2070461486750e1a00820e0c1c10e1a2fca100c919121e0f2c00a81bd07b1077e1e58015080506be2bd850d0661043e6cc8c231b260d1c6cb40218b8215ac010400f802a003c190949e811f4e7c1d7835b12f5003e120800f002a023c18181cd0bba0fdc6f0904b035e1ecc2bf91eb0fbe25cc05b96cb224e043c72841af867e2a0a047c01504824aec00781cd0bba023c3d9857f23d6100c3ef89732f9a02dc1ac87750f42066c2e784b7150601a415f408f839607345418069011e58bcb33833f1cad023e0e68a8316ce01a40e581cd06da3c8472b808921ce035c0d74033af7e4ee427a856d1521003e0198241001e00540e883d127f2023a099ca830ada4ee448d885d00d20c0408484eb16b9023e0e8808f02470f440a887b306c2178c0ae9855020a4afa047c123152a2ecc5dc8bbd06da023a091c133151e2ebc2068bb102460db433a939f0f4e52d2099d2bf019e046c029d50d121e47b49cf870d16c900ce120800f03a20f4495d8015152e2f045da856d0b7e4ee448988c9247a4fe454b856d02a2178c5dd841101325b7c0678bbf038a1ecc2d785b306c2077c65785831715003e1208015038e014c00783210266161c3d993f9238e39841e08f8f0cd600cc5928b2b163a15a403684f12a264d7c93340338602035c1008032826709040e38b1902662ecc2a58b9682670d545b1400f802a090495d81c700a6052415c949f07ee08dc2c387b3194e5dc44b983611e1e373c001800f0d6a0d44099423787e62c945938b2909ea08da1f9c40f07e62ee45de870d2cb213d449e913e881f2ebc2068bb1079219d4851958921410fce1e495372702243c5db84f52f7d014e95d8b6a80670c0406b904b202e3c7cb6582212c5e3944834805300650f768079083045639b21bccadf068e2a721b7c0691a260db4210424187960edc1204341a38e5a6219fc36d16cd0cae0c380d706da103a179c3c909550a86681834717e1090600a8404846f2c9c5958b2d0cea08a6386912c842704dc9cd41db9e423c6c10a8f18835f2c9c58f8241165505d637890cf24725ef20a9c13b25ca43640d7414d8046076c7de41238ada15cc5d8408f8f4e023a08dca9301322eda047c56b0cea46ccbc3402189ea023a00ac123076e0f2c1bb802107fe10ac00a85d1228e4c8cc14401580420c8409183ff079610ac1f982f7076e1fc41bb837506e60d9400a850d0ba61e5cc14936305620e741d1833d0b521f4c041cf8b046e08647be4015879610ac8f283f306421fc493e83b72646205ca7e82a1025e046c00a4021876e048c3f883cb001a54441bb837524fa0dcc1b282f30ef2020c01085e50bba17447e1982d30520ae4b44814d0a1a15d4993956f096e534424684270aba04dc0a9833f01c60e840c28161030605d40ce821318e631dc5e6944718bd06760ce90371de1084ea8592b110ca1e9c4398c9b18c505d655c83092e05058658a8b3f14fe2d0c93f8b3c829b1de40a78ab1165e4aac5e1402181060f2c1db840706ea0744091837324fa0082041c3cb076e048c3f8800d2a220dd493e837302ea17742e88fc3305a60a415c968902c214342ba93272ade12dc24684270aba020c0a6951b03c3084c1ee980506f1058609183b7079605d42e89829305a49f47e186f90bca0bcc3bc837706ea1ff41b9827507be1e7c3b5833909a60e74153816103060ecc45b88ad03c23fe4822822920e905d61e583b7080e048c179951106ee0dd43f8837303a2540c2f192bf02a20e8c1d082710eea0d0419e836f0a1a174c09898e102ea0cac3e9866886df1dd46aa879f29361be411a89c70589058658c8b67150605845b242f386ea0f2c09187f124fa0dcc1db840705e648d440983a3074217442e982a7067a07440a7836f00432cbc0108c3c86df204c097830106dd0c0e1818b6486df0f7475b896a859f2c5459a8b430a962cea00acb6516c6053c00a97f706de1e9c1678b2c88570edc91a95771025109e21b843b0a01104654b8ba50e1e2542206c70d175d0ebe0a782ed075e2daa176c5651d25048e1768e1d02450ebe9478d1285db048c1b98375255e0ddc17683af08122f0c621818718824cc4622440996862c545a092e7167d0ebe53f8abb157e2a64bd08abc85db10341d7840917ee10341d7840900d20ddc09192af06ca2fe45fa8301251e053c993835b099e215c4bd8109269e0bb49cf440980d20ddc0918365030e10242088d108813061c0348377255e0d94210818706ee0d941a393310792342c74f83210812053a210cd130823035c207c57321b50ebe206837702464abc58c8365075e053c99384cf027601a418080d70212214c42b8e47247a48249728bbe875f0ebc1e48b6a881b048c9578375079610341ff8ae52e4e2a72206c12307960dd4957840c88130dd42ee83730a1a15d42e79327250e13ec044942d08111036180905d15ca0f2454e440986e60edc2e793270a5e14c43ab823487c339c473385171c35084e1ee8e390426390a1eece51300a) (ReplayFast.packedGroup 6 0x532a028c06d15a9011e06b80db1641008627d8a47105500562e887a3197e1402007cb6b01163422006c021001e4f241e5842b0f220ef43f8800d063a0c843d991b72f5e090400a8231025e01442e8857f26da072c81887df00c20ae437882a305620adc02340518042003c9e483cb08561e4400a831d062a0c843d987f1236e09041de80512a06054495f83a306c2028413882a322c658e4ad0866720621f7c2d0832680bb0cec28540479eb20e7402384a680a3008400797af048208c40e8402180a2003c1de8015004209040e585d12aa649f43f883cb305a0034818871d08560ae437c86f105464c8c1ce9327094e133cb17805d17ea066c5df8d9f222635c202ecaab03362c42028c00f077a0054010824103961744aa985dd0bca49f43f883cb2a2260b400690310e3a10ac15c86f90de20a8c15882b72d120c743bc932307460e7418a8575264e061425390cf096e58bc2139105026e0d4c028805d02c2060c0ce8c450f4e4ac45e18ac52c8101761b688b902a501460e58a8300a22aa40cd8b0c80a3014454c8ab3288e2afa028c67503b60f7435696eb15450086120802100a2003c0e381a903be341400a83d1308649f41de813d176e2efc4df90c51236245442e89430fe24afc0ca94e9001a033c1d1811b04e20e4c02e831d03e9023e46d950480a30084028801507a2003cc218d03001e1fc401083d1077a06541d18271002a10fc0d7805103d2610c0a88241038e49f409a831d022e1c94098814f025e2d8c08e8d09011e577209ac00f0fe200841e883bd032a0e8c1388015087e06bc02881e9308609040e3965d032607dc0a7812f026a2d8a0fbc1510bc607da0d7c02100a209040e38adc80a300840078241002a0f44c21813d16ca0ef493e81c7002a0f44c218051257e033c09e8099035e0c7459741af877a49f400a83d13086014486289151286246c42e92bf019e06bc04c87f1032a0e8c138800d29d204f459789ab00ba07d20d7c13d049101462b5813d07a200541138985035e13d438683092f0e5464487891b122a1b448f6885d12864e7489f87e314fe065421f831d00a2538c0fa41f78a1a42a409841f58e1a0b9a02ec1f703ea129a010c24103a20524007927d077a00543f883cb3086003415c823704ae008402b8c231b32364c0cd8ec901c60174bc540218796003c1de95110fe2052400a802084af2ca45d88bbf0a962e5211bc015001e09040e883cb24fa610c15c825705020a845f8800f002a610c11b8d0285430f2c00783bd2a221fc40a4801500ae008628685d30af6008418e88172d120a8c1b083a30b5232ba140c257001e09040e8927d1a12003c93e80150796610c15c82a11856035c14082f72f8235ba150c919122a250c02b80790af6174c2e0801502920f2c65d83bd0fe2003493e828105ee0c7407588170da21bc4a3c924f041a19d4ba08c5884af003c00a83cb30861fc41de82570f4e0a845928baf081a0f2406b8ea3061220940c2897d07464b34a3d42a184ae003c00a83cb30860a84593854b17250a8600783cb04ae15ac3d3927d2f0e244c4838021063a10ac16787790cea1f12140c0150e39095e0078249a4fa2daa0efcb0503be2aaa113cb09027a2a5a0efc13d152506be581813d152105960b281ae837b5c4cbcb41af88ce35742738d688337035c1e48f2483271efc356808912665974abf8e5481f713d43f2975724c503d6b8182b301ea03ec7414153a032390c1158fe4828f124cafb41238d1e5eaa087c7ad0fbd02de039814680a3014412b408f8612340a007c00f063a0082007c241001e023c5a0810f03962f3c05b8c75255e31e4a238c60821f003c0478b4104820054637805701160f2c0e881af18f222c45a08c6f01162f3c1008c74811f023c05bc015079622c2047c08f0482003c0e580b72586064c62240b78482023c0e581cd001e268c4d28b3d14fe2c5409d80b71016089c5a140b78482023c0e5800f039a29fc9578408811f02dc047813d001e30f205bc08f001e09040e88149016e46dc1e5810f0b9a005402b81bd02ba2f442ef824b178d02de047800f257602dc087cbcb18d60d1c63840b7879600540de8bcd03822f42047c00f165d008600a8604801f0edc1208021039a177400a83cb03be0924034800f0afe47ac3d987df12e6100c0cd83150f425f342e784b7016e0afa007c08f049201a401083cb03be4abc12081cb001e0054140810f185a30a4386836d0245043e120800f0042072c9578249011e0a041e581df00d2061c0a9810f1b39054e1e48152850301a4618832b1b45023e140824900420f2c0ef92af0482072c00782a117ea2fcc1b6870d011d0a860c39331068e342a140c24900424abc12081cb001e2fe40c3836e849300841e581df255e09040e581cd001e2b941bc8ae2846f061c3d38ea283bf00549fc41238396073472b90870112559cb5290e70e51043e09d80d726d22204441923d10b20a04124947c804300540108123004209040e8800f021e46dc3d98149002a0f2c9fc83611a120c0410282a1184a36540c383c901ae1c3445398a6821f008412081d10b0e003c00a805702920f2c18c894d06a100860078021021e04f4682410f801e00841208015021e0c8409e81c7257e597456e80690602395c4e38ecd01763392087c10f00420544007813d0602))))) (q (q (q (ReplayFast.packedGroup 6 0x7c03c80b505ee011408b82b901d640c431186d10d7e1af43608199228601cc89782090aae019413280cf066a19ac26785ed122a250c3a497c1193902d61ba871c80f315ec09b401f80ae00f42e9800d0fe20ee41e58375029232ec0f4857b0116007c022811701d640c415c862327f61afc360830b033206140f481490b82022c08c812902da450c89782090aae019419a84cf0bda244443980b90341011600683b907960ca40224053801a1faa022c3750805007e02b803d0ba600343f883b907960dd40f480790af60524286808b080250acb198045016e090c15c914306c2007c1d18555280d01161ba83cb02a6100201ec00d000e00ce64585c101163434b8b8bf6800f001c01e8033001a0f7c8f287b50a5100ce95d80450bca1ff401e87b5000e053c2b080010b7e4afc06790c91222244c48d91d3120e21745b587e500a600cc497978310060a7414980e71506040c0ac946c80a70f44003814f0ac20ddc0299487016a4fc2029c15106ee0f443d9836130aa4afc00387fd020901163fe8007029e0004864891512862dac5b284f506261c34ae9403d800e053c3fe8001258643244878b192a6e2daa019c78116cd001e0038033001a04f45a24033800e00345a28007001a4b0c05f400780a600cc3fe800d079600f409e87b5257e011498b80d106e60c8c07d80e501ea03542af8577224255f49c88007277253d43b190471222133c5ae86df017a53c47058efb0f8638fa07dc05306460dcc00683cb258600cc2df87fd0bca0ea408a855f0aee44849dc823f1222474c09586d12a4503460069317257e1ed48f283cb12c607ec0fe953f2372000c304820f22420fec1ff876127220352022c3cb00a60114a438045007a4afc8f2813d001a03441ff9571294a266477981e1165d034601e92bf019e04f43da80d105ee5fcc07d4131814a51cc36585b681f704cc59a40d1807a04f41e592c3006603ea022c03d23ca1ed41e58033001a0fec1fe843f03261ff4a8380d1008904aebd18b6a81a30e3436181632cde1c0c9ca80d080df2dac58c854b16b900f62f2803d03a201ba07ad31702c2168c09540e5a62e534c34b9121218205f206ac39d29fa0cdc0bc4007801a4c5c1e59663000a001c0b1839d29fa05e201ec053007a0c8c1b983cb00661ff400681490af632ec03780d5262e591429580c902da5a3486086970ed21d8494d80f481ab01bc1e5803d06e6014c1918033001a04c40a48cbb0af61ff4a8380c9055e1b0c38197c70c8604d407a406f879600f41b9813900a500f696180330bca03941ba803d03a22cbc541800d01aa258c7d785771c5601bc5ad40d58b7e0d945978a830ada4ee448989071efa15b45b38b6b16321e9c06a822f0f9500f62f281d1076206242df800d0296258c0fd855f007a4ee448891d31b0233b4bd182951d55052e1d8818905ee00347be8277051e0a347ce814b1d56576450e417d8a4e14ac2d2863b0ee5052e2df8c450fca5e8c0e9897123ce2aea07dc00d019246d400680c901f61b445b38b6b0fca074a072c0e5258600cc1e740e5801a179406480e503a25e6a072c00d01920ec4019805301ca052c1fe87ce829700342bd8963079603243fe840301f60abc1c686c306b2025c38140e5801a15ec4b183cb029232ec03c80c903d21ff40be942b0252087c072983302963aac0698fdd321a1d64c8040e587961a141ac84051d560e345774053a586039409e80330bca003c0298b6683270f44006813082f359a4a8e852c82574a9cb34852b0f1204aa08ad31702c2168c2d281790a564e5450090c3022a27fa0bcd66d2cd252f4a3583a682c34c5c90e4153801a0ca2013cb8f2a9e009a072d2c3006600340728b45001a064c5f081c117c9039600681530066039468581b517e5054e3fe8701019207b45ae414bad62541c00f8179013e034a09ac16d0a5504c606480fb856a100a069cf7d1fb20a6c755404581920aba019c033083a01143d983770066461c00685791fb655442f280d3238e0ddc0e88fb11efa0d041158a7081a71ecc1bb85791f1e3f6c0a483cb06c2057489b8b1901ae36ea022c00d2586011405fc19317a501163d983770066461c3bc800d0af23f6caa892c30bca0ec405f80d3238e0ddc0e88fb11efa0d04115804481a70ec48e387e52f0625c490d924b044a15a40a58a9e817f0ddc1e587b3230e00342bc8fdb2aa23e3c0a4839106c205741078ded1ba63e1c1c68dd8806702fc09e8b65017e04f48db85790f660ddc00680fb16ae1c3401987dd0cd6034c5a44033801a02fc09e91b701f62d5c3f2945b006503ee05f91b70bca1b6c09a80330fca003a019c0bf038604f42df8779100625c490d8032817f46dc00680fb02a605840c98131236e03ec0b080bf02a746dc07d800d02c2066c0a994df1971054e3d994df02a624444398660833703940068193a9be32320b0d1b701f62fcc00680e517a5054e0a497c32f7e15a46af96551af504de09496f6826304c492589111b02339a098c187236e2c343f2972515e102fe1d88187017e46dc676826715ad03ee58c8b650b7e003407d877916d6136409840fb81f615e43d983770fba19ac5b591c90e1a25f44a1821a81f7003407d8b56826b15e48d140a181422daa098cb6516d62d1436d93648237022c1ea40a1a48a2a0a030c18727ea) (q (ReplayFast.packedGroup 6 0x7400c8013138226fc3c089b682670b2c000c001000e26ea094c05701025dcc537411b8c3e020430780570f3261ec85d40c380ae2702000c0570002282202bc081025204d400880c314d6015c51b40c3826a004409481332576030c16589cd2df228f2061c13325760034005861b0032030c08d82b8826b04a409992bb0016007400c8013138626dc4d08d41137504a695d812902660ae2094c129026704d400680190c360ee43f88132826b04d4b0782ca826b022c4d5411b84e6046a099c27302570f34a2f412981da13ec523411b81da105c20a811a822f003415a806e81f728f44d78a3b0116537c4e64081810203ae07d89aa81030034005860f0406020430d800d003209cc30786ff001a002c00c80c300de03ac08b4081801a002c00c80c301da105c30d841504e6020408dca470676046c26640818c36003400c82730016030c037860f079a020408b832303fe03ae08283fd1f310206040875b0e9e4122040c61b001a006413991b701d6002c307820301020dfc34f9463207d020607580ed0016185c0098081041e0b2409584f90eae04a2095c0130c2e083c00580eb0102412499b8ec1025308d44c3411b8e9a1d5408bc00d00de002c30782031051045602b8182820b186c00c827301b103ee00889f281eb09f4160806e81430284bb1902b050e41b2075c0ed0bbe5792073d16d001a0bec03740e580220f0c58c40d98586275c03740bf85120f1c1f4406f81b232145a2801118f64b0c0728419168a004463d80bf019201bc8f081cb264e1ee42e784b30b9a15fc5608bd318fe323405d81870fca36d41b88c8112e65bac1cd96c518f903965a2801118f601bc05f91e103961ee42e784b30b9a575408c8c7f15822f4c09d80bb14b2061c0d08c8110ea5bac91e8fe318f902fe5a28011017e49c463f406f968a004463d80d901ca039c64592bb190a3224646806f0a2a1e741e58c8500de004428a80bf0f020f247df40e781b21ff42598c8481cb03645a2801118f6321470e8bd281b32d14008800718f5034618097f4817f5f7c63d40b7af3a0e7c41340b589be0f14125858b0b1218bc29e93ea815f0f143f2862e80df02bc03780b7162e0d7405a40b7b1de02d603785cf0966143405a85fb016e31ec00880d115022d1c1b580bf18f6004425987fd009e4a1c5a887010e560c6c842906d065e096c12c962d221d02fe95080be81a302dc05a81cf0bf502de05a85fb00de173c0e58bd5250e2f7c58b84b30ffa1c04064883a816b4aec03780b517ca387c05b40b580de02d40688bdf00de15d42e784b30bee2f5c27d834317b1034603780d10966387c63d80d586d64a82068ca9b01a2387c63d40d180222a0205ac4b30ce613cc05a822915a102d603784b30b9e02d406c897b25b602fe5f281cb016f31ec0088b56816b12cc05a80c90e5e1ff43808b5723a2328a05ac4f30ce608a4259406f80de31ec9578c8d016a061c99884b2816b01bc63d84b316ae1f943d387b92d0e2a02057c14f18f600445a640a1aec609e41499040813360bc04c9011050e3fba04cc27f05324102041c9f1002226a203cc1eb1cd501ce5bd83c9163501be0088b4480cb019414c82971d490196748829d1ef5014e00680c8808b3ab4761822d1d8d00f6142902e80670a5c1428fee803f0a748364007a5860f2c00685e5003e001c1dc80330192521c713803d008a014c1ff91e5029a3aac7e08f7d052e2d5c1e48b1680a70f2c1dc94871efe07445338052808b0ee40068e27019255c45a2403d803e1ed40374033807a00cc17b804506e6001c00f8b65150602848628b1912364afc029885d019e518c9d68b5a80a71fc41dc83cb001a178c0ca92bf087e0e8c8aa95a328e6182c40995970f3d01163da8007003e17945b58b65163213d402282572a6e6062022d7af015d00ce01e8373006500f601e801f001a179402281d1257e033c0298b51150202646194053800e00341dc83291c4e003400387f107720f2c2f2803d008a540c1d181d1257e3bcc067801f2ae202b47c3930f03c22cf453f831321e901160068329000e0f2c935403d801a0ca41ba80338e3a001e00f800716d1007e1e58007001a0f7c2f280570116143400f803303a200f464583b90fe2174c40b8f7f080e3714a4387592a7e00dc17b8389073a0cf4041403d8116179401981d1003e015c28683cb001a00f41dc87f10ba6205c0648dc5290e54fc01b8026807b00cc003811a8067007c02b850d01160f2c003800d06ea05242bd81e9197600cc64583b90fe2174c40b871d0eb61d3c82486ed0f7a24341b080e9253e45fa019c3cb06ea052465d81e900ae15ec00f850d001a00cc1dc87f11d5e174c40b80c90e3a1d6c3a7805320921bb43de83612b7e45fa019c3cb003e00cca43800701160f2c1ba814900ae15ec00f850d001a258c022803d069e05fc2ce80c90172518475c8ee51de23afc10a9450807b022c08c803c808b15ec0a4837507961ecc7c7815d06c244dc6dd80d717ed00f65fb95491a2100ce00f80330646003406480b92ca100ce003800d00660ff406480b918860c3476e4033801a1a4200fc033003e0f2c006803d06e60ca404585e5028900f61e580330116179400f98468067003400383b90065007e02b85c101160f2c0068375029215ec0f48cbb007a0ee43f88eaf0ba6) (ReplayFast.packedGroup 6 0x52e137806e8087173c2ba804f249a1e4cac8956f02ee006c40980430fde513c0a58524800300040374177809e38f43cb95f482eb0bec1e48ed082df0034037852b029905b6006806f077202b40b0c1532ae105767b48e8f0a2e3c120a6c14f005f00bc0a6829105263bd477f85171d19054e00683b91c4d053612f829d028504ae3f8812a805f3d3401782951eba423428b9094811f1b2407640018002023a0a5c00102e9033600080cc81c300040704149800254ba03dc00100f5051e0008382828b00040b7413f800211aa09ec001088504e600083e6826f0004ac9413580024fca094c0011da5046e00086ee822f0004376411580021a22085c0012ed101de0008076820b000446d40fb8002469a076c0010c4503ae5c393111711039e2e296dc81a70ec40c140cb9bfe085470040c9845a086475d40c5801a01bc1d8811481870034ab8806e81070a6414e8eb081032ff40088b1e80ff374c6dc828d1bc5004e1f8800d002601ba038c07104fe21e2038d005050a3ae2031c063200a3ae414e901080c7018c038909680c70a640314065801a01740374063852e3c0202ec06505dd015e006806f00324c5417e800d0772545ca444035800e4d5200ec027003a135c26f8d68804f138427684f51ac100766bc84eb1ac5006e027920c802f00d4bae40098106000430e801b003a009c1fc8009002e184431083f10419009e0068fdf03c6003403781e7055d00761e59510803300640138bf3003a340c0e591471f860074681802717e6072c006806f1a1a015c56f801d1a06013c5b2812f1a9e0ec479e4057804e2fcc5b280110f6a332a013c019001a01bc00e8d0316ca02e402b85cf0aea05840138cd92dd633c467380c911a24dbc14c8eb8804f015c00e8d0300ba04648ae95d50c8e10645b29327099e15d42e7800d02c201bc0c3802715be02e409d804f088215c40358ce701920e6c1c3813f1bfe0bdc14c82bb021501765b28187004e2b7c02e8c9b19cd017609d801d1a0621c443a8e47247a06b4a2e8fe3019e33c48738cd880af2d94006806f004e2b7c05c92bb1a1e33ec6a785c707920182013c00d00de00746819553039a0e14686401d82ee001c665401982ee332a009c3f7004d002e0008813005617442bf9834800303ac003800b01d60004504400b80ae002c03f8a3a8017018c076970b00ae004c165801d00ba002c0d4808b02724d72005c01300ae002c00c80c503aa3aac0408a2f017626ba040c01d002202cc4d0405d8102004c02b82cb00c603b420b84150676291c07d84cd0e9a0172040c01300ae5b92009c01300c501fe00889c080c7018c00889aa80c7015c0058019018a183c30d86fb147628bc51a93c1135d017600880570826002c00c80c503b226d403f8eaa80af0034065800d0016186c307870304060034082800d00de045c1fe80d2803b020486540018d460002009c0012dda03b2000c01300c6004430f80810c1e015c3cc8617026a26fc00086a52af642e2000c06300ae004c0088081026a000430f860f0f3203b4209800b082e5b5c27b90e1109a602c073966704ba41c2009c063002226d402e80ed000213ec8248707220e030c03180110102002c00e8019002626fc4d889b5138604f44db40c38186018e02b8063147600340378001009e03b400584170c361054307811b09f6575c38180cb01ea275c19181fe8237018c02b8a3b001a186c30786fd13de046a031c063028a04dc006806f02521b6c30d860f00ae1bf408d414580c602049288a36826f018c000813701da13ec0408a4730c63cac09a80950f0228dc522899b001a01bc17d8b0680c7018c000804f0c3e020430780570f32186c00c8a2f001a01bc13987032136410c14390ba80c7183c02b861b00c61bec000861f01021e640768413028e28d40a286d92dae21348b696af04ba41aa0a3c60f00ae186c37d861f01021e6400689ed217505160408a37146228a448b8a34827b4e7c099d1c122dd018e02e80ed000213ec30f80810c1e015c3cc84130c3642ac859849321761c0c006987680bb03b400084fb2092018c209860f2dae2134a93874b20fd000602b808101da105c000813300ba28ec51b8a31145e1e042718a29027a248407d413d80ae000402e8a3b010228dc5188781145e187c30787990c361bec91d8a34826f02040f78a5080bb004402b89c1027a017409981370ad603b49dc890f23da051cb858a54826f04f4099805d0ad604dc0768417028a412474a84cf0bd2243c8f681472dea04cc02b800b003a00640098a652eee138c5244147878a4d3a0a2c13d01da1c8402b80810e0e01740088133026e187c3078799082604d44e190ab239a0f140a3413d826601742b58011027a1c1c06189b5137a0c1c42a863481870044061413d8022015c4e0808100ae0004099813700ba183c30d86fb0022187c3cc800b003a0064009916d136e142c19d856b2092133c2f4890f23da104c3c090ab217604f452784751fa6295209ec50b019e4124267849b31410176099808100ae298453a8a510ac204f45379531060e243c48a91ed128611d431a8a770e0e3f4c02e413d82660204530856114a2015c53a80ed082e4ee448791ed027a3a54522987b09c504f604080ed0e0e1c8453b87e52c9904e64f089c2826f015c2dd85bf14c504d602b80810016))) (q (ReplayFast.packedGroup 6 0x16e27d83df038a07a403c816901ee13ec0e280a501c6017c9d3810d00b65ee4b1796a5031e441c156804f03ce1684beb8753048618fc0478101072a04e43bb825506bd01e60b480f7038a0294b1796a5031e441c15683df2c5a01e42e7842901024fa465381ce8103173cb1683df0a1e004427d9107014602045ca80eb170d020600883df01660b1c595808116460914099934e816700440598b89172e03ae2738722814713eca9080a301f901e607b80a5038a5a94b16816909f6038c02f93a7021a0f7c287962f031e441c156804f0bba09ac0f3936d00f2090c3b1871f098203ac0378511072e0406182812c81d71d8c38382ad00220f7c1cc84550202070407586792fc22e520e0c2ad00222d0c58a8275167d01e627d936d01ee02940e296a52c5a038c02f93a7021a5ee41ef850f2c5e441c1568011033607040e1842900f22d0459a8b1516662ce459f84e7083602cc051909c80f30f7c0088261055a01e407584e701022e541b4812081d700445c38b8106d203aa130cb8b19da2d0c273807883870bdc1568705014609e40088e33165d05a607b80a509f60714071805f274e0434bdc83df2d4a06d40e18169046b0cd4114c5a103d317dc26e85fc82d300441ef84fb220e3b04b168263046a4c9c0b48455166a2ccc5668b38831f03dc0e2956c81ef07a40088b6904d607140f480f709f607ec264818f220e0ab438387e5075a0be4921418fa20e0ab4383801107be0b1c5e082f9075a0fac14088bc81ef441c0c79107038a0ab4130843503d200441ef84fb04d603dc99382670e0e60fc4bc897d0d064b34bca8b2b01022c8c8b7824481ef441c0e282ad01ee0d12079c0f31c2103de27d82670e0e098421a80f727d2155c2a381e9038a0f7c88381cf264e00441ef941b08aa0a240b4801104522e5c5c4971b09ce417a144c2c717322e2c06b84e71e3903de13085590a8e155c2ee854d03360bdc21a81e9038a0f7c27d910704fa1d4c2ff81cf19261c1c1358289055a03da144ccaf06ca0d841ca97e281ef0f7c1f680f7117a0b1c140c8a52f2909f627d826684f3063c07bc3df01ee00441f688bd1c8e47b49a6934f0a824824594426189f6131c2d082610bed09d6c1f897d259a5e52130c58109f6131c2d081c516aa4dd2113c06b09ce106c9d08e6a83d313ec9da82670a8e089c41041c589f607140dbd3b51e5a15142a381b7098e16c40fd81f6836f17442ee81b7019a20820e2d10704ea4fa40e48261038a06ec0f482e90022013c84583ad04f2066c3c14279811209e44e88e6284f302241418e62838b098427d827526da16842d293270afe441c26490e1098e1c1c2ac8557038a0f040088b6b04531f9441189790d0600441828c9506ca1f6c3bc8b6116b656cc5ae41e989f64db42d093271d2a1a7421a884d2c5a07a4114803884eb4bfc13a4277a62229cc9524275868a098488383252542063a0d5c56f0f4e1f942ec85c90a1245bc47c91ed0b3624140d5934e81ef004416c82df17822d0422c9701171103ae0758b8a818303dc060427384ea09dc1398e2e84ef0a3c1498e3084eb393c71b828b1cb509ce14c8e4884e3013cc7d8eb284df1b0c31c819281fb427c73180fd1de1099e26584c90a8e525212bc4fb264e04ba063c0c7295a39aa063d4ad018d023e32b808e83e7134485241d39f6a3a8414b8f788203419476b80fd1c9903ce07c80f31c0503de07b8256818339ec08080c081e33e8475080f11e25067e0088b86801f013c00783a916c605e695d818281cb04747b690ef033d003e003800f01ca001c0078b59000e003c1d48187196e330a072c24903e502fea008cc4801f013c05f80e500222d9c0bc93ab001e2da41d4893e82f302fc0d480e500222d9c004834b02f102fe0f980e500222d9c1d492bb16d60f1c14480bf07d60d94133801905f220bc17f81d3121e259c5978b6927725e0c34f855f0ef246c2133c01125762dac1d481f305120f1c1f5831103a62da42df87e5054a2024911873531d9097e90d90c916c10396072801104be09968bd8b6a84bf0ea416680110752074ca0b8b6881cb00441d480e525762dacb8c82f900224e040e98b6882f307cc0458b6103e6022c02783a92192246c4638179001a2d6495d825e82f307cc0458179000e2d620bcc1f32192246c463804f07520f7c0bc919304bf10bc00741f384be07cc5f3425f809e001c5f8425d876a00441d9425b8c4e194c111867e84af52b473d80ef1da9092e31f820303fa03d2124c08b16b104c613a9144819b09d4098406f819a01ba121c2e500dd0036006806e812f09d404b403784ea00da120c2752b7508fe13a9218846f09d4860423184ea12ba117c53100dd058e13a816284531bd4037422784ea56e2112c2752bad087e13a93c28237046c037421b84ea5d0a10cc2752f8d085613a8eda841b09d49fd420984ea107a101c27530d907fe13a955083fb09d4a3741fb84ea51ca0fcc275297907de1c7806e83eb09d4b3141ef84ea525a0f5c2752b7907a613a939083c709d488b41e184ea545a0edc275297d075613a820283a70eec03741c3854e01ba0e0c29f00dd06d6151806e835f09c403741ad84ea07f20d0c27503fd067613a832883370c7c037419984ea1c020c9c2750e050626162806e830b07e4037417d857a01ba0bcc275077d) (q (ReplayFast.packedGroup 6 0x4a1c2dc85a109fa207400883df016e00b4a148087055a11541b1402d80222e6c5d08b21006200b43e191c4816f1a7465340a5811e4fdc27e80a503921f9440e8011055a12a402380e91e62135c05b8b1e814b13f41ef93f7039e0f141eb8011213e135c5ae408fa7ee13f48ee8011172e02945d184d701d6023c1e2909e811f0f7c0dd808f1e6103ae0088ba307be0b6c16c40a5a7ee47741ef80e5039e0b640438317014a0482072d2870b42438402d85a50b464fdc02781bb0745038e7ed828281a323fc07196a2818f158c20d857f09ce013c2ee85d1276a5a5c8ed80d109f61de43c587912b66031c47f86130f623e3c35780e52e56113c545843102e236a4c2e40e580da038c5458147166d038e47f88e711f24bec20d85c311ea03bc34940dd883607ca05bc0dd0e2a02da068c57f009e006c40992e30fda045a064c04f03ee205c187875b20c5031e08b80c1820a205a059ceb3031102c627381bc814b00441ef82df06d22d02051c01101b6023c5d08a8b01aa2e92048cd1900222dfa047c0db05b9023600883b1199d01e60cf8d2080eb1e040724055811201cc1d88055023a2b845588ad50f0201b472e40559c3201547af407397ee310c57180b11a2101563c08e3e807700ec03a80552dda016c27d807327d215fc0e480790aae10d48fe8081825e2d646638cc319821e1c10e84e71ecd01e601d807500e64fa427d936d0b42167c2bf85dd098e06e43d9855c80eb13ec0db407380760154b76805b09f6618c039405589f600340e581fb00aa4632039c12f012a01863ce961116b208747b740558a8e089201dc05b220e0164287807300aa020402d805916b2016c02c8be700b2143c2da910700b60154030803b19a2035c05d81870f4e54dcc5393310792214c43888e3110e326c4c0811927122094aea85950e0e1064252849f0da2139c3b08d2305ee442a030cbfd16de01e4696405580e6016402d84fb00c2015469590f319c501865bb90f311d9015601d805900be0184039807500b6441c65385811a8e300402a8d390176061c06b83c911ba173c0d398a7060221fc6278873314a5bc203ac58100b613ec0f3962d062e463c0b38d39084604e4b2a407380c2017c2c080590076016c28a8073011a58b44268087062e463c0b894db00ea1824627820f180234ac5bb940f245a02ec06b8e75019239f2046c07300be016401d805b011a329c695408d80b2016c8838cd100e6017c02c803b00b602346538c00811b1454039808d023e017c02c803b00b6023c6538b76811f0f2406b805b030e02ec4e7887f10e6239434181a51982139c20d98b92b65023602f80590a1e00ec02d8ca71a8901ce02c850f00b6333c02f858100b200ec02d910719a22f9c3f287a70f02145408f85652a6e4cc49cd88f90b2e061c29f851916de06ac20c918f16d9018627d870500b2143c02d910700c201cc040c8ed17fe34f4bd08d3a80e70164287805b199e018402c805b220e01cc5fe8b6f00f35e84697407380c213ec02f85810bf216849f4805900b6441c5f387810aca01e45bd80730f4e1f94109827680f3061c05d958b10b6046404895df245a4f8a030c4fb00be16042fc85a10e0a4fa402c850f0076016c88382df1a8e34e46008d2b16ee1f940c380bb2e4a216c690814b2c5a5a949f1405f80b2143c02d84fb220e073c9f48705012a017c16f8d47180234ac5bb8ae9023e0f2405d811d00c1017e02f805b00b2073c9f484fb0e0a143c01d910700f202040f485ff0b425d1a040c1cf0e0a0254052962f22a65a94b168429011e1e0404081b5011a2ff45b790f115cd0236051872281031e740924079833601e405296a50f3a584409240799c1e536c07880791ce603fc788407981f2603a02fc4fb00b2073c0fd82250a8e17fa02cc03b09f6013c00681fb31f64c9c112814f0a8e10f421a918d276a17dc91681cd09921b240f180052aca0164214805f07ee0c8c3a792a700de4acc03c907f011a0f8203cc0b902b901bec7d806280bf63ec3b48193007f1914ab8403b89f6013c01d800d03f663ec99382250a8e10f421a918d276a48b48dd81cd00f213240f18753000a559403781f902dd00ee27d803b0ea6099c0f480a50b420cd201dc50f09f6441c027805f00de00ec052962f04863b0411a403b89f600ec11484c68077143c02f806f009e01e412180050312536401d84fb0a8e10d421d85ff039e00fc34b869f010100fe287805f00de013c03c8243000a0624a6c84fb086a00fc117805b220e03040598d2f1a4a34f462980d7083601b470a40b389f6016c02f804f0a1e01bc03c822f0312090c01f843504fa1c1c060826b016623b40688c4881832ff45fd84d5178a139c180905e8167016c02f804f0a1e01bc03c822f086a09f438384fb0a8e17fc0e78559048600140c494d9007605fc01f808f06ca0bb402d837d199902465b680911a41028e02a84e716da0914048d7a11a49023e6918d2d0e8631440488e8481035bc4355407989f6441c760826680df09bc138405f89f655f402f81fb03d6089421e922d00dd017e02f94fb2afa13ec037c0c11cd6031c079405faafa143c02d84fb03ce0294071805f274e01e4345869f00de023c0408b58811f1444071805f2c5e18fc2ee8129027d020602785750b021e74aad9611039e079203cd62f2ced) (ReplayFast.packedGroup 6 0x2fac05e830d024d0206007943700710186350834d109609a201dc007007300b46618039005a33245ac808b17ce4aec01680391992152c668403980c200b4007857f0122331427d803b26da4c9c9da85a30b4a00e4c2583a4807300b4661800f00c2024466280391982139c27d9327198e2d6405d8257043a0204a0f8e8a807313ec993857f21ce0c5c34e843523ae3eac5ed980d00720964a078eb7016502460168cc316b202ec03084a909ae036c04984fd23ba4c149938ccf198e14240488be7039204bc10e8f0724b23a2a049c0db005a330c5ac80bb19821a4c47788f711ca21749c684190f0e331c8a395d50232636c52c878d15a501860168b59005a027c5f38061198a036c0498cc91986135c05d896114b2326442988e30232019c083938d0602106461a95d5198e1b343c3409f805a018466280db012633246618b59013e477497a8cc115a61a4c0358f8911ed027e0168061198a330c6668ccf068645ec66840618142027c0a8806081434afc04f4061805a024c66484fb001e027c01d806107ae1524a7e85f680c3027c1eb8060813f00b45f380931992441c668809f1999018601680931992441c6688ccd00c22f9c04fcb590a1e061c9988cce80c300b40498cc90076027c2619105198e003c0ca92ff074604bc3f88060813f00b40498cc900762d6406f910709f6330c0078009032a4bfca7e839d07462b4c19c83370b621fc43fd81491d2a563c667810b1982139c03580d31cd6046c0c294d901b1024e016809304922f9a049c02d198600b42a585bd19a21eec3fb970b017d02462e5818726de23443ff8090810f02846fc827a810b52940fe827a80f70e0409b405b813e0432018cae317ee0b54688402da576016c018802d003200445b58b192cd60f1c9954031802200b400c8b6b00b62c640188b6916ba1b6427681be806300445b18031005a0064008805b16322daca9b870d127a29345ae4031805a0064008831b00b62c643fe8b6b078e021409080d70e1a097445b88b5106e22740189263307e16643f48b672ece09b4b018093099e5b8a018d537127a1c3406b897d12fe4b348d2976f05ea06cc0d88141031a09b4c0a86030e8208840ee402d8022016c58c8b6b078e0f7c03d8b6316ba00b4287882102f62d7a016c011005a2d6c5ae84e700b62c641e3800f16d207c45af803b09f64c9c8488b6106ce00c203dc01116d6016c58c80d700b6004458c83c70012003c29d890f219201ec5b08b691d3a2d9ca9e858d0b165b6cb96407ba7724814299937080b7004402d801922f62dac03d8b670f4e021c54192ff16c613d40ad8332810f004403d8b6700b600648bd983b16d501ee02d8019002245ec5b592bf23ca0f5c0a885e307be1ecc03d81d90afe1c341e28087015e13b45ae40afa146623c2618def0ab9021e5b580190e1a1ca4851407b82a20f5c3d9837d06c2081400892ff16c645ec5b592bf019e016c00c831b00121c3405a83c516be0bd4070825f1151016e008826507ae004403d8b63005a2d6c8c48a8300b62bcc0358c1080f7004403d80b516bd01ee1eb8011010e2dac057807b16c502be8c480ae810f1fdc39093d480f70f1403d83d7060a23540088b5b2b0e246c42e84f10ad2402c597905d0336085c5ae407b8bca0544004801107be0f1405b8b612192246c46391e503b2021c1828b2f257a2d9c3d998930a2601ea05bc8e90a1a15dcb2a890d0f6e051408a918e805b18a401640af89f64c9c02d40ab8442081a052c10d0019026e2e782468123135c25e408f929e006203cd6f3281e507c059405b805a004403c805b011e2a345448983150e2a2c27380c7086602bc54a408f80b601e42bf802d011e0c1400883df0136024426b871501b65f7442980e30211026e008806b05a62e6c20d87b31fb647f40448e66811f016c0168011171a0c1400882d316f9016e0088b5d002200b45ad804f002200b427d805b013601e49f483df00d6139c0528e6b212244341f298bd26f63ba4833907f0e9e099a03cc02d0022013c04784fb00b601e404dca8d15122a1c20d84e700631df485280ad2de600c203cc08f09f600b4008804f013601e45ae836b00b613ec0168011009e2d6c052c06b09ce39ac8408089317a096412980a384f605f203cc01107be0b7c1708b9500f25a5c4bb409b811e13ec01683df01360354170822700f1026e00880aa811f00b4008808f0136029405180ab81aa2e52051c01101460d0c5c340a38ffa20741ef806b06860b840518196814b2a345448a871526106c2b180d122dd026e047801107be02940e780ab01362a2405b8a7c815700b400880ab16fa2c7c1688b94815700b400883df01562e2412280b790420f1c0bd40ab89ae3f44008969b1fc23cdc4628fca814b00440ca80ab17522eac546857306d60292055c08f005a004402780b70a6e2a2454380ab152902de016801107be013c16f8b9500f202ae2e896970fe2106c06480dc814b1e9c02785dd0ba220843f898fb061e205c40a877922120f041d183a1015635542db8df32ae100b601680a5011d00b61ef93f7005a03940e7408f80222d7a016c0a500222d7c047802d075a4fdc0e492870b42167c2be84fd009e177402d90e111d210d4ac793872c5e6034b0681730f6e045408d918f0063503c06c402da7ee0724052808f0fca)))) (q (q (ReplayFast.packedGroup 6 0x191431c800f007e0ffc191948d07de0e4c0b1809703be01a4ab380cb1c0900fe01f800c803b0ee401883cd003a100c029800d06e6058200ec015077200d4bd8927d005600c40e58053001a006cad1821f003900d601883cd0bc61b0c00686410326203401a95a31cd200da01ac6c3001a19040c982a900620f34201803506e6054a01ac2a900e900ae361800d006a064c322801500a600ac1ff806080571b0c00680350326190431c8645002a014c015990d00da0ff40104035802a00c43618053001a0ee401a990d008e5604c0f86390c82030c1ff806c808f0054018800d006a64341dc83cd00a6011c1ff948702d9011e1dc83cd038e072c2f1800d080607ec10c87f106461d649b381530aa201b4406807c806b0ee41e68035290e05b4ad192be806b1b0c0f3806f001900c636181e7002a00340188047006a643400d819900df07bc10f981f01f600ac09a83ff02d9017605e80b9172d00d601880350ba200342ee80531b6e00da023c0130036560201ac047001900c6361801500a6003401883b907fa064c3228020806300d40188054806b01bc00a81d10d86079c029800d00ea0ffc3a783232b461d643ad83f703f6058c86f84c90152017403d87f100f23bf47788eb91dca08b401a4079b21a01b44068079052e37a46f685b680f337446e985b680bb00540e88053001a064c320805d00da12b4c868e8280eb014c06140739b5e0a2c6d6406f802a0744029958101861b0c006819924fa607c32086392b02087c00a805307fe568c039805d00da643400ed17d2c86007477c406d87c60fbc14b8fff20261f0c807406187f655c202ec381005500560068015008f006c0cc401580ba006c02b806d008e0054888404780ba003400d958100ae014cab8801b00ae0034039805d24fa560402995a3008e0182036c05d0036015cac0805300d90056ad18057001a01cc2ee87a312a617c400a85450a8e0bac266406d801a06740614061803a590c0e9405d801a014c5778eaa808f075c106403388923dc40148e98803b133c00e90e302c9004e029803300260034027804700c20ffc02e406180da062a023c00d008e013cab44047801a006c0cc85d100665a4c91a4033801a013c029957080270034c7d8013001a013cab8401380361efc006804f00de066410f8013039649f401996bf047e0854c7486c301d263ec02f80b9011e011c7994033801a01bcc7d801b009e0184b49803280c30034aaa8061001900ce006801b00de06641b298fb0ba2013c2ee83e307de20542d6800d006e00ca039c1990d8201d2009c00d06ca01bcc7d801b0332013c2028953002a01cc2a38013099a5ff403ad7b10c82607a009d5a3002501ce0cc820d0c820e2c0eb406f801a013c0374071809e1744af5406787c6019c14e8285207501b60418ee3052e3ff2033cecb050e3c02030c03300bf01c476540338066003202cc02d16b1015636180a480a3021ca524045801e018a01cc16300630014bc24021801e55c200fd055003e3b7200dc039001a003c00d85e307a2001c9618e1d16c602e40c183b11a0e1ed49e6812b032a4afc56e8c3d14ce033c18680691a0a040c42b923d05ae053c28685d30199006e01c800f00c2006c0e687b906ea565411993f7126e102a00dc01b01ae01840108039001a0114961803100a22d745b38b6b16d213f41e486df01ce08ea018c039001a63ec17d800f017200c494384fd0afa173c11d879d025e0154074962f00b210d4b0696670646050c42580a280ab00e400680b9001e39dc73c8323076201ca018c039001a02e4c7d82fb001e015499384fb01d260f401840558072003405c98fb001e1e740a7812f00aa0c8c03c8142808b018400d803924fa4774022805181ae00e400682fb15062d745b58b5b079201b2022c01b01ae018401c800d017263ec0228f2d01d239ca022c06100720034c7d801b0172061c8ee85d124fa035c17d85dd001e014438e832307ee054c0448067008a017c07490311b5600da022c0d90eb61d3c3ac93b5008a118c2a3912104fe029c73a406781ae40dc61c8357186d014601c800d06e60ffc7f683f502ea311401c800d061a380c034805080c300e40068007001e2d8c961818307960ec46839487187a0c340a998fb003602e40c38d090042035c03083c92e5a0dd47708eb5110608acb29406181ae00e400682fb19ca2b746848d05017a04ec9048881110648f442c92e52c9e0d240818c3d09ae335c033832306e6018467740218042006a036c06b0161008600780390042035c00682fb238e001c9618cd716c634240c380b90792237401dc4e719c900863d98377001a43342bf91eb31f625cc3ef81ff00424c9c9da87a111f60f2cb4140218eba1d5c059401b807200340078081178600ec5f88beb0122006c8e387b30afe47ac5f487df0ef207fc273806d0cd60eac0a7823b0f722bcc3ae875704e5006e01c803b17e200345fa801b250e4fdc8ee809b163207345fb80751539006e5fa809100762fc45f5803901022f0c0068be900361ee454e8089163263ec1b69278803702045e1806d17ea19e401d8bf117d6139c01c800d017a003c0048bef075602743bc899517da006c40986f30041024601d8bf1007202041ba8a9d007200345f58bc3061a02441ff914727ee2fbc5f48b07163102465e18039001a) (q (ReplayFast.packedGroup 6 0x17a002c007002a00dc00298fb001d005601b8040800f012c002c0150ba6001ca078005099e1744c7d801d004a00bc024824f04a211da00ec4f1007500560038645000a17442d080150072133c00d82090032009ca148466802b37e4003d8fb006e0082002c05b015a0074022801d00b617442e9940f004605ac014829d0066012400a80bd04a208e40aa90b5204a001c0028e6e8067016c014829d003a3f62011c05b003a02b4017401d809e016c056880d0066008c35d864503d6017412080832b024fc400e800c804700843ad80228067016c0148297015a00f401080331c72568c0778f18807b016c02780ad007a00fc101805c807b016c05680390c8a016c406804f015a1d6c9b18049049a00f2027c05b015a019c028829100d2013c83386452246568c104902280cf016c014829d215d016ec7d80372ca100f6043803d0019015e00f801100ad01066fc80398072017201bc01b004500a600d802305f60102007c05b00fe003c01b4003800600a2005c003001500ae001802a80cb000c0c8406380060872024c00300910186001832c80bf000c66140598006331202bc003199d014e0018cc8809b000c5f340478006334200ec3ef003a017a01ec3ef00be0a1401e804d008d0036001800d00a5005e00b842480ab10d427b857d21c2438c8c185ab090e1c9432f8657027a515400b94fe80a7000c666404b8fe20152016c06b09e619cc1848747128e250443588df120e23cc41980950b9e055a012c02d004900c60bb93ec804b000c66040238006068a00fc00300b1005600181d88027000c03a400d80220162002c04b0061000e0018005001a63ec02240058026014c002400780ae0a748534005800a00340b580231096001c0128152800f0034002816b0046001c00f400f801e005201ac00f0069017e00783e280bb003c13d405b801e028a02bc00f211d0156007881680a3003c848401f9a0e0ec45b14005801e003400f81f5000a0154028401f801e007c006404fa0720a1477c404d8f86410a019c00f2ad100c61118032805300c402c4025801a08441288239049a000c02f802500520a7473790a7216a409402580bd006500a677b8f011dfa383475f8631089200a40258653108d00960068025053a3bdc77e8e0d1d7e012c02b80aa804b39bc012815903b63daa023d03d050a3bf2011c00f004501060079054805f003c00f40259cde429c85a8f01204a011c0264001809e0dec012949b000100961bd80608027013c02d8013001a63ec00180648027016c009800323b615fc8a38025001a013c11b81ad005e0dcc125810e8027004c00180411061004e02d9147004a4b0c006804f00f20f2c2028373035a004a020c05b228e0094004879d0f3e1854020405b801a0174118805a80bb073401292c3001a013c0978063035a07f4017807d00320214101806d010e01c4033800300ba38ea038d27500db00940068063035a0734097802f009e021410181fd00fa0dcc036879d0afe043a017c025001a06b40ea800503fa212c0a7804f00e60c8c001802f00e20222039c025001a06b4039806d0113009400681d5000a18640524073a5860064012800d035a075400281fd1096053c027802f0406078c0b18073010e0172017c00d00aa00ba036c5d106e600940068009009e000c409804100da15fc091407d809e0c8c00180f480cf4b0c012800d035a0dcc0fe804f026203d412591410f42021c033807880c7003402dd8fb001a013c00180628083013c2e880c0804b003402d8231004a01040e6812e8083003402d8231004a086c1b98041009e4ec4205811102d604bc2c08180804b006c044804f00b61924322863f001a023cc7d807d011a0dcc155802480bb204c00698fb029e078403c878100ba3c02047c00d31f6003402d8231029e022402786490c8a18fc425802f07fe0236409808d1a2207b4674408d87de0f8c02e83b122bd022602d864923d5016e001805a80f334440628b6680b7182c006804f00f2016c04c4079801a013c031401f80f2007a043c2513211020e129824080fb4574a07807c81031e3c3cb80ec80fb0534006404d8c56013203dc01b003101e603c82950522003c84b40799e020a4c0078eec80eb023402c40739c760062026c4490ca60134340406f8176172c49d95b50836082a005c0112bdd00062e8857f009e048c005878b000101b6a72879f303e52e2034d00d052e3be2030c7b30afe1f7a01ec03d07dd017e842829d1dc90096012823c80af226c45d8897119a11247b886dd04b5013649388cd017a3dc2023d0bb0f8642d200ac015009a0a4414b8dc8807f1d5cac040358b5e16b41eb83a2806300440458cc8805700b4569401d8522576a00ac0730099000e001801522be003200ac00301720032001c01d00a60034018803500061d3c35e8193077209ea001c00f001a014c00e827b001a014c00e802b006a00541fe83ff07ee0c8c0188153032606840018005007e1b043ac875b073a59a41f786bf032a558cbeb84ad1d0500feaf3948c806b003402b801d002a014c01a83f704f500d60068031041a00740298ecb1e060b8c778402b803a0054029800d0056014c00e82af001900c6322801d00a60034157800d0c8a007400a805300570ff402f401d802a014c00686c3006206a40e581c7005600d400e81990326) (ReplayFast.packedGroup 3 0x57d404084870fde631a003c42d00610016001801d001e006c95d80190612004c00083db025e018c002802509e60f6c031806f000d001600d8019001215f421a84f700aa603400380bb09da3a2a000c0050012010c000800b025e01847aa40138006007400792bb00360064184802102a2004402b804700264afc386802b019e037c011857f0f66009c012937300be21744a49348804f006c0048011261259542898511006a361409781af00c636f403b80608047006c00c870d00ae0044006802d24b60094b7483da8043022c0bc400f8022003c02c401da5fe000a000c009000100560088046801f01ec6c380078022))) (q (ReplayFast.packedGroup 2 0x1403d805700220d1c95d8046800b0194001c00302a2178c004800f00261744002850d0aea5874003915d02be02040828487318d001e0a88003001e0014b0e85750a1a004c2e8801d0012178c003843509ee595496a80170f6e03b408281132cf5001e0a88003001e0014b0e850d0026174400485e3000e) (q (ReplayFast.packedGroup 1 0x44001804d00020044029800525760052002c20100f5000695d8011008e0014003801b00320c24a9b8ec9127a1e9c00680012c06329c26794a0800f) (ReplayFast.packedGroup 0 0x3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39090 : (runProg 6 (evenMask 217) (s39090,get4 s39090 0) p39090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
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
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h26 h27 h64 h72 h78 h87 h90 h91 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39090 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3176,Z7456,(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R (R Z4448 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1672,Z5274,Z1672,Z1672⟩,⟨(R u49 Z2490 49),Z6717,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3463,(R (R Z7758 u64 64) u128 128),(R Z188 u72 72)⟩,⟨Z1101,(R Z4906 u78 78),Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R (R Z5436 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2652,Z6898,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z372 8),Z3713,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5046,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5642 u26 26) u90 90),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R Z2784 u102 102),(R (R Z7033 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,⟨Z1458,(R Z5159 u78 78),Z1458,Z1458⟩,⟨(R u107 Z2275 107),Z5854,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2958,(R Z7308 u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨Z35,(R Z3234 u64 64),Z7552,Z35⟩,⟨Z998,(R (R Z4465 u26 26) u90 90),Z998,Z998⟩,⟨Z1756,Z5302,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z6766 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R (R Z7811 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1124,(R Z4929 u102 102),Z1124,Z1124⟩,⟨Z1966,(R Z5486 u102 102),Z1966,Z1966⟩,⟨Z2673,(R Z6926 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R Z480 u26 26),Z3773,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1242,(R Z5066 u78 78),Z1242,Z1242⟩,⟨Z2200,Z5758,Z2200,Z2200⟩,⟨Z2821,(R (R Z7136 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z693 u16 16),(R Z4124 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1515 93),(R Z5175 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2315 109),Z5871,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2997 u90 90),(R Z7337 u16 16),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R (R Z7629 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1020,(R Z4592 u102 102),Z1020,Z1020⟩,⟨Z1837,(R (R Z5349 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z272,Z3616,Z272,Z272⟩,⟨Z1145,(R (R Z4953 u26 26) u90 90),Z1145,Z1145⟩,⟨Z2038,(R (R Z5608 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6959,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3828,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1390 91),(R Z5086 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2224 43),Z5783,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2862 u64 64),(R Z7183 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z774,(R Z4184 u78 78),Z774,Z774⟩,⟨Z1572,(R Z5192 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2333 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,Z7669,(R u65 Z128 65)⟩,⟨Z1037,Z4684,Z1037,Z1037⟩,⟨Z1875,(R Z5395 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6858,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3668,Z344,Z344⟩,⟨(R u23 Z1162 23),(R (R Z4988 u26 26) u90 90),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2059 8),(R (R (R Z5625 u26 26) u90 90) u102 102),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2755,Z6993,Z2755,Z2755⟩⟩,⟨⟨(R Z590 u16 16),Z3864,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1411 91),(R (R (R Z5121 u26 26) u78 78) u90 90),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2243 43),(R Z5818 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2888 u128 128),(R (R Z7264 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4264 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1626,Z5219,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3104 u128 128),Z7405,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3182 u64 64),(R (R Z7467 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R (R Z4452 u26 26) u90 90),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1676 u128 128),Z5280,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3488,(R (R Z7768 u64 64) u128 128),(R Z192 u72 72)⟩,⟨Z1105,(R (R Z4913 u78 78) u102 102),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R (R Z5440 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,Z6908,Z2660,Z2660⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3733,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5050,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5646 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2789,(R (R Z7052 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4069 u26 26) u90 90),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1495 93),(R Z5163 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z5858,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2970 u26 26),(R Z7318 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3255,Z7574,(R u1 Z39 1)⟩,⟨Z1002,Z4556,Z1002,Z1002⟩,⟨(R Z1779 u102 102),Z5308,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6777 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3542,(R (R Z7831 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1130,Z4933,Z1130,Z1130⟩,⟨Z1996,Z5492,Z1996,Z1996⟩,⟨Z2677,(R Z6930 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z500,Z3799,Z500,Z500⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5070 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2204,(R Z5764 u102 102),Z2204,Z2204⟩,⟨(R Z2837 u87 87),(R (R Z7157 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z724,(R (R (R Z4138 u26 26) u78 78) u90 90),Z724,Z724⟩,⟨Z1519,(R Z5180 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2321 109),Z6002,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3011 43),(R Z7353 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,Z7648,(R u1 Z89 1)⟩,⟨Z1024,Z4620,Z1024,Z1024⟩,⟨Z1853,Z5376,Z1853,Z1853⟩,⟨(R u113 Z2557 113),Z6820,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3620,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1150 23),Z4961,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2046,(R (R Z5612 u26 26) u90 90),Z2046,Z2046⟩,⟨(R u113 Z2720 113),Z6967,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3832,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1394 91),(R (R Z5094 u78 78) u102 102),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2229 107),Z5788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2866 u64 64),(R (R Z7201 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z810,(R (R Z4203 u26 26) u90 90),Z810,Z810⟩,⟨(R u23 Z1592 23),Z5202,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2337 45),Z6302,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),(R Z7381 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3436,(R (R Z7681 u64 64) u128 128),(R u8 Z158 8)⟩,⟨Z1041,Z4696,Z1041,Z1041⟩,⟨Z1879,Z5407,Z1879,Z1879⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3677,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u23 Z1166 23),Z5018,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2063,(R (R (R Z5629 u26 26) u90 90) u102 102),Z2063,Z2063⟩,⟨Z2759,Z7005,Z2759,Z2759⟩⟩,⟨⟨Z597,Z3874,Z597,Z597⟩,⟨Z1431,(R (R (R Z5125 u26 26) u78 78) u90 90),Z1431,Z1431⟩,⟨(R u43 Z2247 43),(R Z5828 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2892 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4318 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5238 u26 26) u90 90),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6598 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u45 Z3119 45),Z7413,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3205 u128 128),(R (R Z7485 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z989,(R (R Z4457 u26 26) u90 90),Z989,Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5290 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),Z6736,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3495,(R (R Z7786 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1109,(R Z4917 u78 78),Z1109,Z1109⟩,⟨Z1953,Z5474,Z1953,Z1953⟩,⟨Z2664,(R Z6917 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1216,Z5055,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5650 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u23 Z2802 23),(R Z7056 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u109 Z657 109),Z4084,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1500 93),(R (R Z5167 u78 78) u102 102),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2307 45),Z5862,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2983,(R Z7322 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3262 u128 128),Z7601,(R u1 Z45 1)⟩,⟨Z1006,Z4568,Z1006,Z1006⟩,⟨Z1784,Z5312,Z1784,Z1784⟩,⟨(R u49 Z2528 49),Z6784,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3582,(R (R Z7841 u64 64) u128 128),(R u8 Z251 8)⟩,⟨Z1134,(R (R Z4939 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2021,Z5499,Z2021,Z2021⟩,⟨(R u49 Z2682 49),Z6936,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3813,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5078 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2213 43),Z5768,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2841,(R (R Z7162 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),(R Z4156 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1539,(R Z5184 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2325 109),Z6066,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,Z7657,(R u1 Z104 1)⟩,⟨Z1028,(R Z4640 u102 102),Z1028,Z1028⟩,⟨Z1862,Z5380,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3637,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u23 Z1154 23),Z4965,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2050,(R (R Z5616 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2734,Z6974,Z2734,Z2734⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z3847,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1399 91),(R Z5098 u78 78),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u107 Z2234 107),(R Z5793 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2872,Z7234,Z2872,Z2872⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4224 u102 102),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u91 Z1604 91),Z5207,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2358 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3087,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z165,Z3451,(R (R Z7687 u64 64) u128 128),Z165⟩,⟨(R u93 Z1077 93),Z4716,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1883,Z5411,Z1883,Z1883⟩,⟨Z2643,(R (R Z6883 u64 64) u128 128),Z2643,Z2643⟩⟩,⟨⟨(R u8 Z356 8),Z3683,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u23 Z1171 23),(R Z5032 u102 102),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u8 Z2067 8),(R (R Z5634 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2769,(R (R Z7015 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z608,Z3878,Z608,Z608⟩,⟨(R (R Z1435 u26 26) u27 27),(R Z5150 u78 78),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨(R u43 Z2251 43),(R Z5836 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2921 113),(R Z7293 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4430 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1653,(R (R Z5242 u26 26) u90 90),Z1653,Z1653⟩,⟨Z2472,(R (R Z6626 u64 64) u128 128),Z2472,Z2472⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7425,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3209,(R (R Z7530 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z993,(R (R Z4461 u26 26) u90 90),Z993,Z993⟩,⟨Z1731,Z5298,Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6755,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z218,Z3501,(R (R Z7795 u64 64) u128 128),Z218⟩,⟨Z1113,Z4921,Z1113,Z1113⟩,⟨Z1959,(R Z5481 u102 102),Z1959,Z1959⟩,⟨Z2669,(R Z6922 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u8 Z1220 8),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨Z2815,(R (R Z7081 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4108,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1507 93),(R (R Z5171 u78 78) u102 102),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2311 45),Z5867,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2993,(R Z7328 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3323,(R (R Z7622 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1016,Z4582,Z1016,Z1016⟩,⟨(R u107 Z1819 107),(R (R (R Z5344 u26 26) u90 90) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3602,(R (R Z7848 u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1138,Z4948,Z1138,Z1138⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨(R u49 Z2693 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3818,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5082 u78 78),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R u43 Z2218 43),Z5776,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2852,(R Z7176 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z755,(R Z4168 u78 78),Z755,Z755⟩,⟨(R u93 Z1549 93),(R Z5188 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨Z2329,(R (R Z6100 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u107 Z3042 107),(R Z7366 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z7661,(R u65 Z118 65)⟩,⟨Z1032,Z4679,Z1032,Z1032⟩,⟨Z1869,Z5389,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z6851,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3653,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u23 Z1158 23),(R (R Z4984 u26 26) u90 90),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2055,(R (R Z5621 u26 26) u90 90),Z2055,Z2055⟩,⟨Z2748,Z6978,Z2748,Z2748⟩⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨(R u91 Z1407 91),(R (R (R Z5117 u26 26) u78 78) u90 90),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2239 107),Z5805,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2879,(R (R Z7256 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4248,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u93 (R u91 Z1611 91) 93),Z5215,(R u93 (R u91 Z1611 91) 93),(R u93 (R u91 Z1611 91) 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6448 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3100 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z181,Z3456,Z7737,Z181⟩,⟨Z1097,Z4729,Z1097,Z1097⟩,⟨Z1887,Z5417,Z1887,Z1887⟩,⟨Z2648,Z6892,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z363 8),Z3707,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u23 Z1203 23),Z5042,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2081,(R (R Z5638 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2778,(R (R Z7026 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,⟨(R u91 Z1447 91),(R Z5155 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2271 107),Z5843,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2946,(R Z7301 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z928,(R (R (R Z4438 u26 26) u90 90) u102 102),Z928,Z928⟩,⟨Z1662,(R (R Z5246 u26 26) u90 90),Z1662,Z1662⟩,⟨Z2483,(R (R Z6712 u64 64) u128 128),Z2483,Z2483⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7443 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3179 u64 64),Z7457,(R u65 Z19 65)⟩,⟨(R Z934 u90 90),(R (R Z4449 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z1673 u128 128),Z5275,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2495 49),Z6719,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3464,(R (R Z7762 u64 64) u128 128),(R Z189 u72 72)⟩,⟨Z1102,(R (R (R Z4908 u26 26) u78 78) u90 90),Z1102,Z1102⟩,⟨(R u45 Z1898 45),(R (R Z5437 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2653,(R (R Z6900 u64 64) u128 128),Z2653,Z2653⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3715,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u23 Z1208 23),Z5047,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5643 u26 26) u90 90),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨(R Z2785 u102 102),(R (R Z7035 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z617,(R Z4050 u78 78),Z617,Z617⟩,⟨Z1459,(R Z5160 u78 78),Z1459,Z1459⟩,⟨(R u107 Z2276 107),Z5855,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2960,(R Z7310 u16 16),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3235 u64 64),(R (R Z7556 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z999,(R (R Z4466 u26 26) u90 90),Z999,Z999⟩,⟨Z1771,Z5304,Z1771,Z1771⟩,⟨(R u113 Z2521 113),(R Z6767 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3525,(R (R Z7816 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1125,Z4930,Z1125,Z1125⟩,⟨Z1967,(R Z5487 u102 102),Z1967,Z1967⟩,⟨Z2674,(R Z6927 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z484 u26 26),Z3774,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1245,(R Z5067 u78 78),Z1245,Z1245⟩,⟨Z2201,Z5759,Z2201,Z2201⟩,⟨Z2834,(R (R Z7144 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R Z694 u16 16),(R Z4126 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1516 93),(R Z5176 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2316 109),Z5872,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2998 u90 90),(R Z7339 u16 16),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R (R Z7632 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1847,(R (R Z5350 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u113 Z2554 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3617,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1146,Z4957,Z1146,Z1146⟩,⟨Z2041,(R (R (R Z5609 u26 26) u90 90) u102 102),Z2041,Z2041⟩,⟨(R u113 Z2714 113),Z6961,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3829,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1391 91),(R Z5087 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2225 43),Z5784,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2863,(R Z7184 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z775,(R Z4188 u78 78),Z775,Z775⟩,⟨(R u23 Z1580 23),(R (R Z5195 u26 26) u90 90),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2334 45),(R Z6248 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R Z7377 u16 16),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3432,(R (R Z7672 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1038,Z4688,Z1038,Z1038⟩,⟨Z1876,(R Z5396 u102 102),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3671,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u23 Z1163 23),(R (R Z4989 u26 26) u90 90),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2060,(R (R (R Z5626 u26 26) u90 90) u102 102),Z2060,Z2060⟩,⟨Z2756,Z6997,Z2756,Z2756⟩⟩,⟨⟨(R Z591 u16 16),Z3866,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1412 91),(R (R (R Z5122 u26 26) u78 78) u90 90),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2244 43),(R Z5819 u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2889,Z7269,Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4280,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,Z5220,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3105,Z7406,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3184 u64 64),Z7474,(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R (R Z4453 u26 26) u90 90),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1677 u128 128),Z5283,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2507 113),Z6727,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3489,(R (R Z7775 u64 64) u128 128),(R Z193 u72 72)⟩,⟨Z1106,(R Z4914 u78 78),Z1106,Z1106⟩,⟨(R Z1939 u102 102),(R (R Z5441 u26 26) u90 90),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2661,Z6911,Z2661,Z2661⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3735,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1212,Z5052,Z1212,Z1212⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5647 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2795,(R Z7053 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4070 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u93 Z1496 93),(R Z5164 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2300 45),Z5859,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2973,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3258 u128 128),(R (R Z7577 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1003,(R Z4557 u102 102),Z1003,Z1003⟩,⟨(R Z1780 u102 102),Z5309,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2525 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3553,(R (R Z7832 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1131,Z4934,Z1131,Z1131⟩,⟨Z2017,Z5493,Z2017,Z2017⟩,⟨Z2678,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3800,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5071 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2205,(R Z5765 u102 102),Z2205,Z2205⟩,⟨(R Z2838 u87 87),Z7158,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z736,(R (R (R Z4140 u26 26) u78 78) u90 90),Z736,Z736⟩,⟨Z1533,(R Z5181 u78 78),Z1533,Z1533⟩,⟨(R u109 Z2322 109),Z6030,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 Z3016 43),(R Z7355 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z7651 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1025,(R Z4628 u102 102),Z1025,Z1025⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6821,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3632,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u23 Z1151 23),Z4962,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2047,(R (R Z5613 u26 26) u90 90),Z2047,Z2047⟩,⟨(R u113 Z2725 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3835,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1395 91),(R Z5095 u78 78),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2230 107),(R Z5789 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2867,(R (R Z7226 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z813,(R (R Z4204 u26 26) u90 90),Z813,Z813⟩,⟨(R u93 (R u91 Z1599 91) 93),Z5203,(R u93 (R u91 Z1599 91) 93),(R u93 (R u91 Z1599 91) 93)⟩,⟨(R u45 Z2338 45),Z6304,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3077 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3437,Z7683,(R u8 Z159 8)⟩,⟨Z1042,Z4700,Z1042,Z1042⟩,⟨Z1880,Z5408,Z1880,Z1880⟩,⟨Z2628,(R (R Z6873 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3679,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u23 Z1167 23),Z5023,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u8 Z2064 8),(R (R (R Z5630 u26 26) u90 90) u102 102),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2760,Z7007,Z2760,Z2760⟩⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,⟨Z1432,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R Z5829 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2893,(R (R Z7289 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z883,(R Z4340 u102 102),Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z5239 u26 26) u90 90) u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6599 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3134 109),Z7414,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u128 128),(R (R Z7488 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z990,(R (R Z4458 u26 26) u90 90),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5291 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3496,(R (R Z7790 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1110,(R Z4918 u78 78),Z1110,Z1110⟩,⟨Z1955,Z5478,Z1955,Z1955⟩,⟨Z2665,(R Z6918 u16 16),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u8 Z1217 8),Z5056,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5651 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u23 Z2805 23),(R Z7062 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u109 Z659 109),Z4088,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1501 93),(R (R Z5168 u78 78) u102 102),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2308 45),Z5863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2984,(R Z7323 u16 16),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3263,(R (R Z7604 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1007,Z4572,Z1007,Z1007⟩,⟨(R u43 Z1789 43),(R (R Z5314 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),Z6785,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z3585,(R (R Z7842 u64 64) u128 128),Z256⟩,⟨Z1135,(R Z4944 u102 102),Z1135,Z1135⟩,⟨Z2022,Z5502,Z2022,Z2022⟩,⟨(R u49 Z2686 49),Z6937,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3814,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5079 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u43 Z2214 43),Z5770,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2843,(R (R Z7171 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4157 u78 78) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1541 u26 26) u29 29),(R Z5185 u78 78),(R (R Z1541 u26 26) u29 29),(R (R Z1541 u26 26) u29 29)⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 (R u91 Z3035 91) 107),(R Z7363 u16 16),(R u107 (R u91 Z3035 91) 107),(R u107 (R u91 Z3035 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,Z7658,(R u65 Z115 65)⟩,⟨Z1029,(R Z4644 u102 102),Z1029,Z1029⟩,⟨Z1863,Z5381,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6839,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z3639,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨(R u23 Z1155 23),(R (R Z4981 u26 26) u90 90),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2051,(R (R (R Z5617 u26 26) u90 90) u102 102),Z2051,Z2051⟩,⟨Z2736,Z6975,Z2736,Z2736⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z3854,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1400 91),(R Z5099 u78 78),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2235 107),Z5796,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2873,Z7235,Z2873,Z2873⟩⟩,⟨⟨(R Z826 u78 78),Z4232,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1605 91),(R (R Z5209 u26 26) u90 90),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2361 109),(R (R Z6348 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3093,(R Z7388 u16 16),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z175,Z3452,(R (R Z7704 u64 64) u128 128),Z175⟩,⟨(R Z1091 u87 87),Z4720,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1884,Z5412,Z1884,Z1884⟩,⟨Z2645,(R Z6885 u16 16),Z2645,Z2645⟩⟩,⟨⟨(R u8 Z357 8),Z3684,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u23 Z1172 23),(R Z5033 u102 102),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u8 Z2068 8),(R (R Z5635 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2771,Z7016,Z2771,Z2771⟩⟩,⟨⟨Z609,Z3879,Z609,Z609⟩,⟨(R u91 Z1444 91),(R Z5151 u78 78),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2252 43),Z5840,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2924 113),(R Z7294 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4432 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1656,(R (R Z5243 u26 26) u90 90),Z1656,Z1656⟩,⟨Z2476,(R (R Z6686 u64 64) u128 128),Z2476,Z2476⟩,⟨(R u109 Z3143 109),Z7429,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3210 u128 128),(R (R Z7538 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z995,(R (R Z4462 u26 26) u90 90),Z995,Z995⟩,⟨Z1742,Z5299,Z1742,Z1742⟩,⟨(R u113 Z2516 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3506,(R (R Z7796 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1114,Z4922,Z1114,Z1114⟩,⟨Z1962,(R Z5483 u102 102),Z1962,Z1962⟩,⟨Z2670,(R Z6923 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z466,Z3764,Z466,Z466⟩,⟨(R u8 Z1221 8),(R Z5063 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨Z2816,(R (R Z7094 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z677,Z4112,Z677,Z677⟩,⟨(R u93 Z1510 93),(R Z5172 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2312 45),Z5868,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2994 u90 90),(R Z7330 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z7623,(R u65 Z66 65)⟩,⟨Z1017,Z4584,Z1017,Z1017⟩,⟨(R u107 Z1827 107),(R (R Z5346 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6793,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3613,(R (R Z7851 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1140,Z4949,Z1140,Z1140⟩,⟨Z2032,Z5506,Z2032,Z2032⟩,⟨(R u49 Z2694 49),Z6949,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3823,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1387 91),(R Z5083 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2221 43),Z5777,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2853,(R Z7178 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z758,(R Z4172 u78 78),Z758,Z758⟩,⟨(R u93 Z1554 93),(R Z5189 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2330 45),(R (R Z6168 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7368 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,Z7663,(R u65 Z125 65)⟩,⟨Z1033,Z4680,Z1033,Z1033⟩,⟨Z1870,(R Z5392 u102 102),Z1870,Z1870⟩,⟨(R u113 Z2604 113),Z6852,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z3654,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1159 23),(R (R Z4985 u26 26) u90 90),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2056 8),(R (R Z5622 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2749,Z6980,Z2749,Z2749⟩⟩,⟨⟨(R Z586 u16 16),Z3861,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1408 91),(R (R (R Z5118 u26 26) u78 78) u90 90),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2240 107),Z5806,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2882,Z7257,Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1614 93),Z5216,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6458,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3101 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z182,Z3458,(R (R Z7740 u64 64) u128 128),Z182⟩,⟨Z1098,Z4732,Z1098,Z1098⟩,⟨Z1888,(R (R Z5433 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2649,Z6895,Z2649,Z2649⟩⟩,⟨⟨(R u8 Z365 8),Z3708,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5043,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2083,(R (R Z5639 u26 26) u90 90),Z2083,Z2083⟩,⟨(R Z2781 u102 102),Z7027,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,⟨(R u91 Z1448 91),(R Z5156 u78 78),(R u91 Z1448 91),(R u91 Z1448 91)⟩,⟨(R u107 Z2272 107),Z5849,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2947,(R Z7303 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z930 u90 90),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1663,Z5268,Z1663,Z1663⟩,⟨(R Z2484 u128 128),Z6713,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7444,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z3180 u64 64),(R (R Z7460 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z936,(R (R Z4450 u26 26) u90 90),Z936,Z936⟩,⟨(R Z1674 u128 128),Z5276,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2496 49),Z6721,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3465,(R (R Z7765 u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1103,(R Z4911 u78 78),Z1103,Z1103⟩,⟨Z1913,(R (R Z5438 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2654,(R Z6901 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3716,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5048,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨(R Z2100 u72 72),(R (R Z5644 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2786 u102 102),(R (R Z7036 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z618,(R Z4052 u78 78),Z618,Z618⟩,⟨(R Z1465 u90 90),(R Z5161 u78 78),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2277 107),Z5856,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2963,(R Z7311 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3236 u64 64),(R (R Z7563 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1000,(R (R Z4467 u26 26) u90 90),Z1000,Z1000⟩,⟨Z1772,Z5305,Z1772,Z1772⟩,⟨Z2522,(R Z6769 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3536,(R (R Z7822 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1127,Z4931,Z1127,Z1127⟩,⟨Z1968,Z5490,Z1968,Z1968⟩,⟨Z2675,(R Z6928 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R Z485 u26 26),Z3793,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5068 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2202,Z5760,Z2202,Z2202⟩,⟨(R Z2835 u87 87),(R (R Z7151 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4128 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1517 93),(R Z5177 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2317 109),Z5982,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R Z7341 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R (R Z7642 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1022,Z4612,Z1022,Z1022⟩,⟨Z1849,(R (R Z5351 u26 26) u90 90),Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6806,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3618,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1147,(R Z4958 u102 102),Z1147,Z1147⟩,⟨Z2043,(R (R Z5610 u26 26) u90 90),Z2043,Z2043⟩,⟨(R u113 Z2718 113),Z6962,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3830,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1392 91),(R (R (R Z5089 u26 26) u78 78) u90 90),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2226 107),Z5786,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2864 u64 64),(R Z7186 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z776,(R (R Z4201 u26 26) u90 90),Z776,Z776⟩,⟨(R u23 Z1581 23),Z5198,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 Z2335 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3073 u64 64),(R Z7378 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3433,Z7673,Z139⟩,⟨Z1039,Z4690,Z1039,Z1039⟩,⟨Z1877,Z5397,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3672,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u23 Z1164 23),(R (R Z4990 u26 26) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2061,(R (R (R Z5627 u26 26) u90 90) u102 102),Z2061,Z2061⟩,⟨Z2757,(R (R Z7000 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z592,Z3868,Z592,Z592⟩,⟨Z1413,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1413,Z1413⟩,⟨(R u43 Z2245 43),(R Z5820 u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2890 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1636,Z5221,Z1636,Z1636⟩,⟨Z2435,(R (R Z6566 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u45 Z3108 45),(R (R Z7410 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3201,(R (R Z7478 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u91 Z982 91),(R (R Z4454 u26 26) u90 90),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5284,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3491,Z7778,Z194⟩,⟨Z1107,(R Z4915 u78 78),Z1107,Z1107⟩,⟨Z1946,(R (R Z5442 u26 26) u90 90),Z1946,Z1946⟩,⟨Z2662,Z6913,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u8 Z1213 8),Z5053,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5648 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u23 Z2796 23),(R Z7054 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4071 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u93 Z1497 93),(R (R Z5165 u78 78) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2301 45),Z5860,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2975,(R Z7320 u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3260 u128 128),Z7593,(R u1 Z42 1)⟩,⟨Z1004,(R Z4558 u102 102),Z1004,Z1004⟩,⟨Z1781,Z5310,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z6779,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3557,(R (R Z7836 u64 64) u128 128),Z247⟩,⟨Z1132,Z4935,Z1132,Z1132⟩,⟨Z2018,Z5494,Z2018,Z2018⟩,⟨Z2679,Z6933,Z2679,Z2679⟩⟩,⟨⟨(R Z507 u78 78),Z3810,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5072 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2206,(R Z5766 u102 102),Z2206,Z2206⟩,⟨(R Z2839 u87 87),Z7159,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4150 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1534,(R Z5182 u78 78),Z1534,Z1534⟩,⟨(R u109 Z2323 109),Z6042,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3028 107),(R Z7358 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3361,Z7653,(R u1 Z100 1)⟩,⟨Z1026,(R Z4632 u102 102),Z1026,Z1026⟩,⟨Z1858,Z5378,Z1858,Z1858⟩,⟨Z2574,Z6824,Z2574,Z2574⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3633,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R u23 Z1152 23),Z4963,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2048,(R (R Z5614 u26 26) u90 90),Z2048,Z2048⟩,⟨(R u113 Z2726 113),Z6972,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z3842,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1397 91),(R Z5096 u78 78),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2232 107),(R Z5791 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2869,Z7229,Z2869,Z2869⟩⟩,⟨⟨Z822,Z4216,Z822,Z822⟩,⟨(R u93 Z1601 93),Z5205,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2339 45),Z6314,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3078 u64 64),(R Z7384 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3439,(R (R Z7684 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R Z1067 u29 29),Z4708,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1881,Z5409,Z1881,Z1881⟩,⟨Z2633,(R (R Z6877 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R Z352 u87 87),Z3680,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1168 23),Z5024,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u8 Z2065 8),(R (R (R Z5631 u26 26) u90 90) u102 102),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2762,(R (R Z7008 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z602,Z3876,Z602,Z602⟩,⟨Z1433,(R Z5148 u78 78),Z1433,Z1433⟩,⟨(R u43 Z2249 43),(R Z5833 u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z905 u26 26),Z4356,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5240 u26 26) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),Z7419,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3207 u128 128),Z7507,(R u65 Z28 65)⟩,⟨Z991,(R (R Z4459 u26 26) u90 90),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5292,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z6741,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3498,Z7792,(R u1 Z206 1)⟩,⟨Z1111,(R Z4919 u78 78),Z1111,Z1111⟩,⟨Z1956,Z5479,Z1956,Z1956⟩,⟨Z2666,(R Z6919 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1218 8),(R Z5057 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2155,(R (R Z5652 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u23 Z2807 23),(R Z7065 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4092 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1503 93),(R (R Z5169 u78 78) u102 102),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2309 45),Z5864,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2986,(R Z7325 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R Z7611 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1008,Z4576,Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R (R Z5342 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3598,(R (R Z7845 u64 64) u128 128),(R u8 Z258 8)⟩,⟨Z1136,Z4946,Z1136,Z1136⟩,⟨Z2026,Z5503,Z2026,Z2026⟩,⟨(R u49 Z2687 49),Z6938,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3816,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5080 u78 78) u102 102),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u43 Z2216 43),Z5772,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2844,(R (R Z7172 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z750,(R (R Z4160 u78 78) u102 102),Z750,Z750⟩,⟨(R (R Z1544 u26 26) u29 29),(R Z5186 u78 78),(R (R Z1544 u26 26) u29 29),(R (R Z1544 u26 26) u29 29)⟩,⟨(R u109 Z2327 109),(R (R Z6097 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3037 107),(R Z7364 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3393,(R (R Z7659 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1030,(R Z4648 u102 102),Z1030,Z1030⟩,⟨Z1866,Z5384,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6843,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z3641,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u23 Z1156 23),(R (R Z4982 u26 26) u90 90),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2052,(R (R Z5619 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2743,Z6976,Z2743,Z2743⟩⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,⟨(R u91 Z1403 91),(R Z5100 u78 78),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2236 107),Z5798,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2876,(R (R Z7237 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4240,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1608,Z5213,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6356,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3098,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z176,Z3454,(R (R Z7726 u64 64) u128 128),Z176⟩,⟨Z1095,Z4724,Z1095,Z1095⟩,⟨Z1885,Z5413,Z1885,Z1885⟩,⟨Z2646,Z6886,Z2646,Z2646⟩⟩,⟨⟨(R u8 Z359 8),Z3686,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u23 Z1173 23),(R Z5034 u102 102),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u8 Z2069 8),(R (R Z5636 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2773,Z7018,Z2773,Z2773⟩⟩,⟨⟨Z610,Z3880,Z610,Z610⟩,⟨(R u91 Z1445 91),(R Z5153 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2269 107),Z5841,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2928 113),(R Z7295 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z921,(R (R Z4433 u26 26) u90 90),Z921,Z921⟩,⟨Z1657,(R (R Z5244 u26 26) u90 90),Z1657,Z1657⟩,⟨Z2479,(R (R Z6700 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u109 Z3145 109),Z7430,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3211,(R (R Z7545 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z996,(R (R Z4463 u26 26) u90 90),Z996,Z996⟩,⟨Z1754,Z5300,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6764 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3517,Z7797,(R u65 Z225 65)⟩,⟨Z1115,(R (R Z4924 u26 26) u90 90),Z1115,Z1115⟩,⟨Z1964,(R Z5484 u102 102),Z1964,Z1964⟩,⟨Z2671,(R Z6924 u16 16),Z2671,Z2671⟩⟩,⟨⟨Z472,Z3765,Z472,Z472⟩,⟨Z1238,(R Z5064 u78 78),Z1238,Z1238⟩,⟨Z2178,Z5756,Z2178,Z2178⟩,⟨Z2818,Z7112,Z2818,Z2818⟩⟩,⟨⟨Z688,Z4116,Z688,Z688⟩,⟨(R u93 Z1513 93),(R Z5173 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2313 109),Z5869,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2995 u90 90),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R (R Z7626 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1018,Z4588,Z1018,Z1018⟩,⟨(R u107 Z1828 107),(R (R Z5347 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6794,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3614,(R (R Z7852 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1142,Z4950,Z1142,Z1142⟩,⟨Z2034,Z5507,Z2034,Z2034⟩,⟨(R u113 Z2708 113),Z6953,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3826,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u91 Z1388 91),(R Z5084 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2222 43),Z5778,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2856,(R Z7179 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z772,(R Z4176 u78 78),Z772,Z772⟩,⟨Z1560,(R Z5190 u78 78),Z1560,Z1560⟩,⟨(R u45 Z2331 45),Z6186,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R (R Z7666 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1034,Z4681,Z1034,Z1034⟩,⟨Z1873,(R Z5393 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6854,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3656,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1160 23),(R (R Z4986 u26 26) u90 90),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2057,(R (R Z5623 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2750,(R (R Z6981 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z587 u16 16),Z3862,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1409 91),(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2241 107),Z5807,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2885,Z7261,Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4261 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 Z1617 91),Z5217,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6462,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3102,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z183,Z3460,(R (R Z7747 u64 64) u128 128),Z183⟩,⟨Z1099,(R Z4904 u78 78),Z1099,Z1099⟩,⟨Z1889,(R (R Z5434 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2650,Z6896,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z366 8),Z3710,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u23 Z1205 23),Z5044,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2092,(R (R Z5640 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2782,(R (R Z7030 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z614,Z3884,Z614,Z614⟩,⟨(R u91 Z1449 91),(R (R Z5157 u78 78) u102 102),(R u91 Z1449 91),(R u91 Z1449 91)⟩,⟨(R u107 Z2273 107),Z5851,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2949,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4444 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1665,(R Z5269 u102 102),Z1665,Z1665⟩,⟨(R Z2485 u128 128),(R Z6715 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3158,Z7449,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3181 u64 64),Z7463,(R u65 Z21 65)⟩,⟨(R Z960 u27 27),(R (R Z4451 u26 26) u90 90),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1675 u128 128),Z5279,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2505 49),Z6722,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z191,Z3467,(R (R Z7767 u64 64) u128 128),Z191⟩,⟨Z1104,(R Z4912 u78 78),Z1104,Z1104⟩,⟨(R u109 Z1930 109),(R (R Z5439 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,Z6905,Z2659,Z2659⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3719,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u23 Z1210 23),Z5049,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5645 u26 26) u90 90),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2787,Z7047,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z622 45),Z4060,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u93 Z1493 93),(R Z5162 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2278 107),Z5857,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z2968 u26 26),(R Z7316 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3237,Z7569,(R u1 Z38 1)⟩,⟨Z1001,(R (R Z4468 u26 26) u90 90),Z1001,Z1001⟩,⟨(R Z1778 u102 102),Z5306,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2523 49),(R Z6775 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R (R Z7829 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1128,Z4932,Z1128,Z1128⟩,⟨Z1969,Z5491,Z1969,Z1969⟩,⟨Z2676,(R Z6929 u16 16),Z2676,Z2676⟩⟩,⟨⟨Z489,Z3794,Z489,Z489⟩,⟨(R Z1249 u87 87),(R Z5069 u78 78),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2203,(R Z5761 u102 102),Z2203,Z2203⟩,⟨(R Z2836 u87 87),Z7152,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4132 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1518 93),(R Z5179 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2320 109),Z5983,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z87,Z3352,Z7643,Z87⟩,⟨Z1023,Z4616,Z1023,Z1023⟩,⟨Z1850,Z5373,Z1850,Z1850⟩,⟨(R u113 Z2556 113),Z6810,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3619,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u23 Z1149 23),Z4960,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2044,(R (R Z5611 u26 26) u90 90),Z2044,Z2044⟩,⟨(R u113 Z2719 113),Z6966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3831,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1393 91),(R Z5093 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2228 107),Z5787,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2865 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z809,(R (R Z4202 u26 26) u90 90),Z809,Z809⟩,⟨Z1582,Z5201,Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z6296,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3074 u64 64),(R Z7379 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3434,(R (R Z7677 u64 64) u128 128),Z141⟩,⟨Z1040,Z4692,Z1040,Z1040⟩,⟨Z1878,Z5406,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3675,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u23 Z1165 23),(R Z5013 u102 102),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u8 Z2062 8),(R (R (R Z5628 u26 26) u90 90) u102 102),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2758,Z7002,Z2758,Z2758⟩⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,⟨Z1430,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z5825 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2891 u128 128),Z7272,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4317 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1646 u16 16),(R (R Z5237 u26 26) u90 90),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2456 u64 64),(R (R Z6597 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 Z3117 45),Z7411,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3202,(R (R Z7482 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z985 u87 87),(R (R Z4456 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5289 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6732 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R (R Z7781 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1108,(R Z4916 u78 78),Z1108,Z1108⟩,⟨Z1949,(R Z5473 u102 102),Z1949,Z1949⟩,⟨Z2663,(R (R Z6916 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z417 1),Z3758,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u8 Z1215 8),Z5054,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5649 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u23 Z2797 23),(R Z7055 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z639 u29 29),(R (R Z4072 u26 26) u90 90),(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u93 Z1499 93),(R (R Z5166 u78 78) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z5861,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2978,(R Z7321 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3261 u128 128),(R (R Z7596 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1005,(R Z4560 u102 102),Z1005,Z1005⟩,⟨(R Z1782 u102 102),Z5311,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2527 49),Z6781,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3581,(R (R Z7839 u64 64) u128 128),(R u8 Z249 8)⟩,⟨Z1133,Z4936,Z1133,Z1133⟩,⟨Z2020,Z5496,Z2020,Z2020⟩,⟨Z2680,Z6934,Z2680,Z2680⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3811,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1253 u72 72),(R (R (R Z5075 u26 26) u78 78) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u43 Z2212 43),(R Z5767 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2840,Z7160,Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),(R Z4152 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1535,(R Z5183 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2324 109),Z6054,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3031 107),(R Z7360 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z7656,(R u1 Z102 1)⟩,⟨Z1027,(R Z4636 u102 102),Z1027,Z1027⟩,⟨Z1859,Z5379,Z1859,Z1859⟩,⟨Z2575,Z6825,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u23 Z1153 23),Z4964,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2049,(R (R Z5615 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2731,Z6973,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z3843,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1398 91),(R Z5097 u78 78),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2233 107),(R Z5792 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2870,Z7230,Z2870,Z2870⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4220,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u93 Z1602 93),Z5206,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2356 109),Z6332,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R Z7386 u16 16),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z161,Z3447,(R (R Z7686 u64 64) u128 128),Z161⟩,⟨(R u93 Z1076 93),Z4712,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1882,Z5410,Z1882,Z1882⟩,⟨Z2639,(R (R Z6880 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u8 Z354 8),Z3682,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u23 Z1169 23),(R Z5030 u102 102),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2066,(R (R Z5633 u26 26) u90 90),Z2066,Z2066⟩,⟨Z2764,Z7010,Z2764,Z2764⟩⟩,⟨⟨Z603,Z3877,Z603,Z603⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z5149 u78 78) u102 102),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2250 43),(R Z5834 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2916,(R (R Z7292 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z906,Z4364,Z906,Z906⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5241 u26 26) u90 90),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6606,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3208 u128 128),(R (R Z7511 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z992,(R (R Z4460 u26 26) u90 90),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5295,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3500,(R (R Z7793 u64 64) u128 128),(R u1 Z211 1)⟩,⟨Z1112,(R Z4920 u78 78),Z1112,Z1112⟩,⟨Z1958,Z5480,Z1958,Z1958⟩,⟨Z2667,(R Z6920 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z455,Z3762,Z455,Z455⟩,⟨Z1219,(R Z5058 u78 78),Z1219,Z1219⟩,⟨Z2175,(R Z5753 u102 102),Z2175,Z2175⟩,⟨Z2808,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4100,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1506 93),(R (R Z5170 u78 78) u102 102),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2310 45),Z5866,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,(R Z7327 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,(R (R Z7617 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1009,Z4580,Z1009,Z1009⟩,⟨(R u107 Z1818 107),(R (R Z5343 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6789,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3601,(R (R Z7847 u64 64) u128 128),(R u8 Z260 8)⟩,⟨Z1137,Z4947,Z1137,Z1137⟩,⟨Z2028,Z5504,Z2028,Z2028⟩,⟨(R u49 Z2688 49),Z6942,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5081 u78 78),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R u43 Z2217 43),Z5775,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2847,(R Z7175 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z752,(R Z4166 u78 78),Z752,Z752⟩,⟨(R u93 Z1547 93),(R Z5187 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2328 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7365 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,Z7660,(R u65 Z117 65)⟩,⟨Z1031,Z4677,Z1031,Z1031⟩,⟨Z1867,Z5385,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z3652,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1157 23),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u8 Z2053 8),(R (R Z5620 u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2745,Z6977,Z2745,Z2745⟩⟩,⟨⟨Z573,Z3859,Z573,Z573⟩,⟨(R u91 Z1404 91),(R Z5101 u78 78),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2238 107),Z5804,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2878,Z7249,Z2878,Z2878⟩⟩,⟨⟨(R Z828 u72 72),Z4246,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u93 (R u91 Z1610 91) 93),(R Z5214 u102 102),(R u93 (R u91 Z1610 91) 93),(R u93 (R u91 Z1610 91) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6384,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3099 u128 128),(R Z7393 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3455,Z7736,Z177⟩,⟨Z1096,Z4728,Z1096,Z1096⟩,⟨Z1886,Z5416,Z1886,Z1886⟩,⟨Z2647,Z6889,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z360 8),Z3688,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1201,Z5039,Z1201,Z1201⟩,⟨Z2080,(R (R Z5637 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2775,(R (R Z7021 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z611,Z3881,Z611,Z611⟩,⟨(R u91 Z1446 91),(R Z5154 u78 78),(R u91 Z1446 91),(R u91 Z1446 91)⟩,⟨(R u107 Z2270 107),Z5842,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2942,(R Z7298 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z922,(R (R Z4436 u26 26) u90 90),Z922,Z922⟩,⟨Z1659,(R (R Z5245 u26 26) u90 90),Z1659,Z1659⟩,⟨(R Z2482 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3232 u64 64),(R (R Z7551 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z997,(R (R Z4464 u26 26) u90 90),Z997,Z997⟩,⟨Z1755,Z5301,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z6765 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3521,(R (R Z7807 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1122,Z4928,Z1122,Z1122⟩,⟨Z1965,(R Z5485 u102 102),Z1965,Z1965⟩,⟨Z2672,(R Z6925 u16 16),Z2672,Z2672⟩⟩,⟨⟨Z477,Z3767,Z477,Z477⟩,⟨Z1240,(R (R Z5065 u78 78) u102 102),Z1240,Z1240⟩,⟨Z2199,Z5757,Z2199,Z2199⟩,⟨Z2819,(R (R Z7117 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z692 u16 16),Z4120,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1514 93),(R Z5174 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2314 109),Z5870,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2996 u90 90),(R Z7333 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,Z7628,(R u65 Z68 65)⟩,⟨Z1019,(R Z4589 u102 102),Z1019,Z1019⟩,⟨Z1833,(R (R Z5348 u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6798,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3615,Z267,Z267⟩,⟨Z1143,Z4951,Z1143,Z1143⟩,⟨Z2035,Z5508,Z2035,Z2035⟩,⟨(R u113 Z2712 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3827,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 Z1389 91),(R Z5085 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2223 43),Z5779,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2861 u64 64),(R Z7181 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z773,(R Z4180 u78 78),Z773,Z773⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5191 u78 78),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 Z2332 45),Z6202,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,(R Z7375 u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,Z7667,(R u65 Z127 65)⟩,⟨Z1035,Z4683,Z1035,Z1035⟩,⟨Z1874,(R Z5394 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z341,Z3658,Z341,Z341⟩,⟨(R u23 Z1161 23),(R (R Z4987 u26 26) u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u8 Z2058 8),(R (R Z5624 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2754,Z6992,Z2754,Z2754⟩⟩,⟨⟨(R Z588 u16 16),Z3863,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1410 91),(R (R (R Z5120 u26 26) u78 78) u90 90),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2242,Z5813,Z2242,Z2242⟩,⟨(R Z2887 u128 128),Z7263,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4263 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,Z5218,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6476,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3103 u128 128),Z7399,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨Z187,Z3462,(R (R Z7753 u64 64) u128 128),Z187⟩,⟨Z1100,(R Z4905 u78 78),Z1100,Z1100⟩,⟨Z1890,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1890,Z1890⟩,⟨Z2651,Z6897,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z369 8),Z3712,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u23 Z1206 23),Z5045,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5641 u26 26) u90 90),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R Z2783 u102 102),Z7032,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z615,Z3885,Z615,Z615⟩,⟨Z1457,(R Z5158 u78 78),Z1457,Z1457⟩,⟨(R u107 Z2274 107),Z5853,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2952,(R Z7307 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z932,(R (R Z4445 u26 26) u90 90),Z932,Z932⟩,⟨Z1668,Z5271,Z1668,Z1668⟩,⟨(R Z2486 u128 128),Z6716,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3167,(R (R Z7452 u64 64) u128 128),Z3167,Z3167⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39090 ok39090)
