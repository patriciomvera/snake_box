import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s27050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 810742502202318980) (lf 105563317288984) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5302231115) (lf 116011227922480) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 9003056057440805912656) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1062944631225090188) (lf 98967589699636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 7674584199774221926408) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946225)) (node (node (lf 113809185431687) (lf 107215269789712) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322458773) (lf 116561118134330) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 81367887446036) (lf 5973385241) (lf 5973385241)) (lf 9298262528114529304756)) (node (node (lf 7822230218758660702340) (lf 131954482479200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581246) (lf 1071972718918615048) (lf 1581246) (lf 1581246)) (node (lf 1990851) (lf 17180327984) (lf 1990851) (lf 1990851)) (lf 14093884494345342271550))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 12282290311) (lf 954846690329395224) (lf 12282290311) (lf 12282290311)) (node (lf 44535388872717) (lf 1098994319501459506) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130854635782286) (lf 138551351410812) (lf 130854635782286) (lf 130854635782286)) (node (lf 1080978823360118984) (lf 1062924286098374664) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419347177)) (node (node (lf 26939175854089) (lf 927848735823216664) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407757334) (lf 1135017070146060360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007699) (lf 90163980402724) (lf 1007699) (lf 1007699)) (lf 9372063017957968363702)) (node (node (lf 31337759301641) (lf 819749699845537808) (lf 31337759301641) (lf 31337759301641)) (node (lf 117111747322053) (lf 950340894765252622) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1098976173398360114) (lf 16443613413) (lf 16443613413)) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3326269) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1080958479844114472) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 129756532932668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590573)) (node (node (lf 10403045515) (lf 3178869) (lf 10403045515) (lf 10403045515)) (node (lf 100617462112403) (lf 1116998272784728116) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 666609713886167052) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9224480056519836713138)) (node (node (lf 114908697043081) (lf 107215270101046) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638497305) (lf 1144030866470584404) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389402717) (lf 1062939679261163556) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 4093861909) (lf 927847086018904080) (lf 4093861909) (lf 4093861909)) (node (lf 13490512007) (lf 950367283447365652) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 1062963868517138488) (lf 16040911047) (lf 16040911047)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3391821) (lf 11208351879) (lf 11208351879)) (node (lf 127554691563656) (lf 900825489865244712) (lf 127554691563656) (lf 127554691563656)) (node (lf 1071971074416623758) (lf 1071984262045827155) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16175194347)) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 29140480991253) (lf 1116998272918945846) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 78069352497166) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 139104664576213)) (node (node (lf 5704425491) (lf 136352529645688) (lf 5704425491) (lf 5704425491)) (node (lf 68723570860085) (lf 9371900864724097204300) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 936839987327369254) (lf 843877) (lf 843877)) (lf 68727329366077)) (node (node (lf 303139) (lf 7527028270378879615000) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 1062965521677123622) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205353373736) (lf 1062963868517138492) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277077)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 900825488791502872) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13893214411) (lf 129756532932656) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 8781713156148537688168) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819194023) (lf 1116991675178090548) (lf 12819194023) (lf 12819194023)) (node (lf 62127843385361) (lf 7674611221371986198536) (lf 62127843385361) (lf 62127843385361)) (lf 62129722695761)) (node (node (lf 1171595) (lf 107212048171024) (lf 1171595) (lf 1171595)) (node (lf 134152566636692) (lf 138551351017530) (lf 134152566636692) (lf 134152566636692)) (node (lf 8120901705) (lf 1062930883168141332) (lf 8120901705) (lf 8120901705)) (lf 8523817079)) (node (node (lf 3691192343) (lf 1144052856904466556) (lf 3691192343) (lf 3691192343)) (node (lf 2097345) (lf 950350790235832332) (lf 2097345) (lf 2097345)) (node (lf 7047258181) (lf 129749620326448) (lf 7047258181) (lf 7047258181)) (lf 141304358953199))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1116976278525444120) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 116012436029496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13429788191944845590604)) (node (node (lf 7379454317793767399558) (lf 3244397) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 167133284016168) (lf 1135039059036438640) (lf 167133284016168) (lf 167133284016168)) (node (lf 1080978823225868432) (lf 7674728314962298044424) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1153054011731837160)) (node (node (lf 1140957193) (lf 1116999920173121560) (lf 1140957193) (lf 1140957193)) (node (lf 135802505322663) (lf 112163071721548) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 801730897383931940) (lf 1810635) (lf 1810635)) (lf 13872496543863466164280)) (node (node (lf 3825410057) (lf 1144008873016803344) (lf 3825410057) (lf 3825410057)) (node (lf 117111478853765) (lf 116008006647822) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 1098976173398392882) (lf 16443547813) (lf 16443547813)) (lf 141304224751809))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 864790095776350248) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556295) (lf 17181597756) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007368016167084)) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 133053122248883) (lf 9298059832039456702516) (lf 133053122248883) (lf 133053122248883)) (node (lf 134705007206597) (lf 747674507984289804) (lf 134705007206597) (lf 134705007206597)) (lf 68727329415253)) (node (node (lf 114358941237388) (lf 12885450810) (lf 114358941237388) (lf 114358941237388)) (node (lf 11511025036863824265240) (lf 139650862661728) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761941) (lf 9003074047650059616292) (lf 761941) (lf 761941)) (lf 8523849851)) (node (node (lf 4093812749) (lf 1116998270368808976) (lf 4093812749) (lf 4093812749)) (node (lf 57729259986953) (lf 1098994317488193556) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 140753058463800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965346338) (lf 105564391342120) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750412365) (lf 140753327775852) (lf 53331750412365) (lf 53331750412365)) (lf 140203907735759)) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325524332597) (lf 7822338321638029361206) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777815) (lf 1071934784022216718) (lf 1777815) (lf 1777815)) (lf 139104933028021)) (node (node (lf 5704687637) (lf 109964249792584) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 9298276037806919712880) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 140748628918310) (lf 942183) (lf 942183)) (lf 141304224768245)) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 116009885696042) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 1071984262045827132) (lf 136904835915977) (lf 136904835915977)) (lf 3391773)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 10846928731713944436742) (lf 105563317600280) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893197963) (lf 97862105366578) (lf 13893197963) (lf 13893197963)) (lf 7315742763)) (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583339) (lf 12886310970) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 801715504489578504) (lf 114912858316945) (lf 114912858316945)) (lf 13577312605488510992464)) (node (node (lf 13892706439) (lf 1144021517400522768) (lf 13892706439) (lf 13892706439)) (node (lf 65424767508531) (lf 138546787385402) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711885013) (lf 1153049057888632852) (lf 16711885013) (lf 16711885013)) (lf 17114800375)) (node (node (lf 10268893319) (lf 9297843639466133225488) (lf 10268893319) (lf 10268893319)) (node (lf 1630403) (lf 116007872430092) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1062963868517138480) (lf 7315693605) (lf 7315693605)) (lf 1153061709118619886))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 819749701456150568) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724033677) (lf 134154579509304) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639725)) (node (node (lf 2885787659) (lf 3244399) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862660448272) (lf 918833285130829876) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728707) (lf 9002947931467330224136) (lf 1728707) (lf 1728707)) (lf 1153054011597586640)) (node (node (lf 5435957261) (lf 107215269986344) (lf 5435957261) (lf 5435957261)) (node (lf 1107986125593821334) (lf 1144026468424073292) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 90163980468260) (lf 2056403) (lf 2056403)) (lf 13872496542763149099064)) (node (node (lf 118757524684948) (lf 8855247882485865283600) (lf 118757524684948) (lf 118757524684948)) (node (lf 7822338331541218279556) (lf 1098994317085540366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 104457765879864) (lf 7047274535) (lf 7047274535)) (lf 1157564759124410560))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999369) (lf 9297969753449839362088) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 1044951125180874820) (lf 131405666967751) (lf 131405666967751)) (lf 62129856897103)) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482805) (lf 100062001053750) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1044912086343712780) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329300565)) (node (node (lf 3422724115) (lf 109964250579016) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399019) (lf 1135043458425127032) (lf 34638710399019) (lf 34638710399019)) (node (lf 14832804045) (lf 936839987327270950) (lf 14832804045) (lf 14832804045)) (lf 17114833147)) (node (node (lf 12751945878) (lf 7822347307946563190800) (lf 12751945878) (lf 12751945878)) (node (lf 57729796874249) (lf 950352991003951142) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738601) (lf 1071961172301299772) (lf 66527500738601) (lf 66527500738601)) (lf 3293449))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 1144019869743693864) (lf 15772000427) (lf 15772000427)) (node (lf 62127843434569) (lf 630578718649188360) (lf 62127843434569) (lf 62127843434569)) (lf 17114718443)) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 1080963973644025910) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023623) (lf 738671706776043540) (lf 2023623) (lf 2023623)) (lf 139104664461525)) (node (node (lf 117110136283283) (lf 954876383787122766) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 950350789967396872) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1062942977796046890) (lf 1892581) (lf 1892581)) (lf 1153060609606975724)) (node (node (lf 88255274414891845003001860) (lf 9297969744653746339864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906121) (lf 950373881993625642) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 140753326932028) (lf 132506789388489) (lf 132506789388489)) (lf 3178789)))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 12282306727) (lf 1144019868669952024) (lf 12282306727) (lf 12282306727)) (node (lf 59928820162635) (lf 950373882530496562) (lf 59928820162635) (lf 59928820162635)) (lf 16846282987)) (node (node (lf 92919001391241) (lf 3342691) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040386703) (lf 116561118855252) (lf 16040386703) (lf 16040386703)) (node (lf 132505178579145) (lf 140746615619592) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107217)) (node (node (lf 1140973581) (lf 105563317100568) (lf 1140973581) (lf 1140973581)) (node (lf 65424767508519) (lf 954873085050912840) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711884953) (lf 7674593222366639472676) (lf 16711884953) (lf 16711884953)) (lf 16577880247)) (node (node (lf 1237127) (lf 756683908678221840) (lf 1237127) (lf 1237127)) (node (lf 55531042054213) (lf 1044951121422778380) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906709733) (lf 1071984262045827120) (lf 15906709733) (lf 15906709733)) (lf 1148555360443678910))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 918828893258481704) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 116011630624828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823917)) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 927847088434823220) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610181) (lf 639588116658765836) (lf 64327403610181) (lf 64327403610181)) (lf 16846332147)) (node (node (lf 5436219409) (lf 13087637600) (lf 5436219409) (lf 5436219409)) (node (lf 66524279136309) (lf 116561118232660) (lf 66524279136309) (lf 66524279136309)) (node (lf 2056347) (lf 1098968476816965668) (lf 2056347) (lf 2056347)) (lf 141303956185305)) (node (node (lf 1269787) (lf 105562780418064) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 116008409235476) (lf 5302198343) (lf 5302198343)) (node (lf 16040927463) (lf 129749620326456) (lf 16040927463) (lf 16040927463)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3424585) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 105564391030824) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 1062965524495695952) (lf 131405532684431) (lf 131405532684431)) (lf 13503584177088541573198)) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864371) (lf 918839889314283574) (lf 64325255864371) (lf 64325255864371)) (node (lf 729159) (lf 1153049057351761932) (lf 729159) (lf 729159)) (lf 112434676543674628493180980)) (node (node (lf 12013723795) (lf 12885688355) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 954875277631717452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 936839987327336486) (lf 794719) (lf 794719)) (lf 17114816747)) (node (node (lf 204817) (lf 1134986279256850448) (lf 204817) (lf 204817)) (node (lf 99135754527527676485861384) (lf 116009617293350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 1062957271447273532) (lf 66527500509225) (lf 66527500509225)) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 3424599) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 918826689403387944) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 7674485120582419595272) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762366017742)) (node (node (lf 9731956875) (lf 810727101253836816) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 9372026953419035902006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 81367887380500) (lf 1777753) (lf 1777753)) (lf 9298276040563618513108)) (node (node (lf 117110136283269) (lf 1135020368882270286) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564855) (lf 116007603994632) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 4026990640) (lf 1990887) (lf 1990887)) (lf 1153060609204256988)) (node (node (lf 99517145063557) (lf 819738701508034584) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262138234951729288) (lf 1098994318964588586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 1153049061109858372) (lf 136905372803273) (lf 136905372803273)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 1026919682631073957) (lf 954846689523875864) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7181279307) (lf 116011630624816) (lf 7181279307) (lf 7181279307)) (node (lf 9150666052579048063144) (lf 8781713142954398154832) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 84122371432583) (lf 3440987) (lf 84122371432583) (lf 84122371432583)) (node (lf 129753983303820) (lf 105565197271092) (lf 129753983303820) (lf 129753983303820)) (node (lf 62127843418129) (lf 1153011673687425032) (lf 62127843418129) (lf 62127843418129)) (lf 62129856913489)) (node (node (lf 1187983) (lf 918841536031588368) (lf 1187983) (lf 1187983)) (node (lf 99517749035156) (lf 12885688378) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510288969) (lf 1098959680723943444) (lf 6510288969) (lf 6510288969)) (lf 9298276040562678857908)) (node (node (lf 954862087049461892) (lf 136352529055840) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17181450430) (lf 1098994316682887176) (lf 17181450430) (lf 17181450430)) (node (lf 1089999768121016514) (lf 107756703416368) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 115457101795695841518534718))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 8855392002071987912728) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162573) (lf 5570527288) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637)) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130854635749518) (lf 139650863038590) (lf 130854635749518) (lf 130854635749518)) (node (lf 941365585509941392) (lf 1071931485487333384) (lf 941365585509941392) (lf 941365585509941392)) (lf 132507057856721)) (node (node (lf 3288473615) (lf 954870333587488792) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841255) (lf 1144024269400817736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007691) (lf 936838887815643172) (lf 1007691) (lf 1007691)) (lf 2039929)) (node (node (lf 1677893641) (lf 94567664140304) (lf 1677893641) (lf 1677893641)) (node (lf 125907840344261) (lf 950352989393338382) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 140749434191922) (lf 15906676933) (lf 15906676933)) (lf 141304358969537))) (node (node (node (lf 11074183301) (lf 3211583) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 1116987276863143976) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 130856044576828) (lf 1695823) (lf 1695823)) (lf 130307497500845)) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 133602945179827) (lf 1135012671294242868) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 8559955859918876213260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 79724123619464) (lf 927848737836482614) (lf 79724123619464) (lf 79724123619464)) (node (lf 66524279119913) (lf 131954281152608) (lf 66524279119913) (lf 66524279119913)) (node (lf 794717) (lf 1071946878650122276) (lf 794717) (lf 794717)) (lf 1153058410315186392)) (node (node (lf 172045) (lf 954868683783176208) (lf 172045) (lf 172045)) (node (lf 13893165191) (lf 950373880517230612) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1071971067906097208) (lf 16040911015) (lf 16040911015)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 918839888374759464) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 1099005866588143720) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140203907735783)) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412517) (lf 1135012671428460598) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777875) (lf 140747018207246) (lf 1777875) (lf 1777875)) (lf 139104664576181)) (node (node (lf 3556974613) (lf 138551552901244) (lf 3556974613) (lf 3556974613)) (node (lf 8389107771) (lf 954876377143345230) (lf 8389107771) (lf 8389107771)) (node (lf 876645) (lf 1044926379994873894) (lf 876645) (lf 876645)) (lf 14020088513050675347548)) (node (node (lf 319523) (lf 7822176175558769311768) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 1098994318696153126) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 1071971067906097212) (lf 136905372803303) (lf 136905372803303)) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 918839887301017624) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 130856044576816) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 1153052362060709992) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 11476983951) (lf 105565331488822) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192721) (lf 74770817613832) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695729)) (node (node (lf 13892706443) (lf 1080971122617221136) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 139650862661690) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1098959680723976212) (lf 5973286937) (lf 5973286937)) (lf 8121147447)) (node (node (lf 3691175943) (lf 864774701002719248) (lf 3691175943) (lf 3691175943)) (node (lf 1597507) (lf 950352989259120652) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 130849266171952) (lf 7047258149) (lf 7047258149)) (lf 141304358953151))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1134990677303361560) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 127557509644344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091627)) (node (node (lf 7379454317793767399556) (lf 3309933) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369155862660448272) (lf 864791196093300788) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728595) (lf 8560226073697495678984) (lf 1728595) (lf 1728595)) (lf 1085498367919587536)) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 26939175837705) (lf 26939175837705)) (node (lf 855784546461073558) (lf 1080976073640771660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 801730897652367396) (lf 2056413) (lf 2056413)) (lf 13872496543863466033208)) (node (node (lf 84628054252196339615170568) (lf 6715425569931664982032) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 125908377247941) (lf 116008006680590) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 140749434224690) (lf 15369543845) (lf 15369543845)) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 7379508369780556333096) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 17180647484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8855504637150434525356)) (node (node (lf 5167489035) (lf 3375481) (lf 5167489035) (lf 5167489035)) (node (lf 1089971177462849682) (lf 7822338320538517733428) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 76969572433932) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867093)) (node (node (lf 114358941237384) (lf 13087801402) (lf 114358941237384) (lf 114358941237384)) (node (lf 11511308765289750364200) (lf 1117024661869101168) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389369933) (lf 1153055656032239652) (lf 8389369933) (lf 8389369933)) (lf 8389615675)) (node (node (lf 10478164998019837231116) (lf 1135012668878323728) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 57729796874309) (lf 140751649538068) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1099008059235991608) (lf 1908841) (lf 1908841)) (lf 3178761))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 1342130965958639626) (lf 1080969474960392232) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434573) (lf 140753864646772) (lf 62127843434573) (lf 62127843434573)) (lf 17114734831)) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 8855355989767643299894) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 140747018305550) (lf 1728711) (lf 1728711)) (lf 136905641205973)) (node (node (lf 83418980840614172431630340) (lf 954875284275494988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216705591) (lf 14160748592) (lf 69823216705591) (lf 69823216705591)) (node (lf 843843) (lf 1153049059096592422) (lf 843843) (lf 843843)) (lf 141304224768237)) (node (node (lf 10773132748219717271556) (lf 810731499703140376) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595131529) (lf 116009885728810) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915945) (lf 140753058463804) (lf 136904835915945) (lf 136904835915945)) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 10847144912192706764834) (lf 1080969473886650392) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8634004080183119200394) (lf 116010422566962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449960491)) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 109964049088584) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 7674647250169005228040) (lf 132505178595529) (lf 132505178595529)) (lf 13577312605488242360368)) (node (node (lf 1695887) (lf 107213927677976) (lf 1695887) (lf 1695887)) (node (lf 34638441930791) (lf 1135039055815114810) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 747687701318516772) (lf 14564368537) (lf 14564368537)) (lf 16712130791)) (node (node (lf 12282175639) (lf 774711504548462608) (lf 12282175639) (lf 12282175639)) (node (lf 1663171) (lf 116007872462860) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1071971067906097200) (lf 7852564549) (lf 7852564549)) (lf 1153061709118619838))) (node (node (node (lf 4630814725) (lf 3359035) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 94569274753064) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323533) (lf 17181597752) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 98962489425972) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1153035862943596552) (lf 1990867) (lf 1990867)) (lf 1990771)) (node (node (lf 44533509398541) (lf 107213658783784) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107989974220062870) (lf 954876383585796174) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 936838887815708708) (lf 1728667) (lf 1728667)) (lf 141303956300021)) (node (node (lf 972861642219094152) (lf 864791193677381648) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412634141899923931268) (lf 140751649488910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 107756703416376) (lf 7449927719) (lf 7449927719)) (lf 1157564759124345024))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 92919941079177) (lf 864791195287994408) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858267791) (lf 1062965523690389572) (lf 114912858267791) (lf 114912858267791)) (lf 69826572574799)) (node (node (lf 95117487743115) (lf 3473785) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538930286643) (lf 1080963973643714614) (lf 33538930286643) (lf 33538930286643)) (node (lf 9002984002601856041108) (lf 1062926485121630220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329169461)) (node (node (lf 10134659219) (lf 112163273834572) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 1144050657679884408) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353237) (lf 1044926379994775590) (lf 16980353237) (lf 16980353237)) (lf 16980599027)) (node (node (lf 12751945870) (lf 8855364976076177129488) (lf 12751945870) (lf 12751945870)) (node (lf 99135754527527676485877828) (lf 116009617195046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642313) (lf 140750239547452) (lf 66528037642313) (lf 66528037642313)) (lf 3326217))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 40134926016521) (lf 40134926016521)) (node (lf 128654404575370) (lf 8855337967672552390696) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535523123217) (lf 7674476113383164837896) (lf 44535523123217) (lf 44535523123217)) (lf 140203773452495)) (node (node (lf 1216014781417381898) (lf 3506559) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 64325524299813) (lf 1144014369366736950) (lf 64325524299813) (lf 64325524299813)) (node (lf 1630359) (lf 9002749779680795328532) (lf 1630359) (lf 1630359)) (lf 139104664461493)) (node (node (lf 99516071190661) (lf 113262784675918) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581247) (lf 950352988990685192) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 140748897353770) (lf 1990885) (lf 1990885)) (lf 1153060609606975708)) (node (node (lf 99517413531813) (lf 819738698957897752) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560262142083443769540) (lf 1044951123436044330) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 140753461166140) (lf 132506789388457) (lf 132506789388457)) (lf 3195173)))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 7822320290746845429784) (lf 11342766215) (lf 11342766215)) (node (lf 44535388921869) (lf 1044951123972915250) (lf 44535388921869) (lf 44535388921869)) (lf 16040943819)) (node (node (lf 110511187435657) (lf 3178857) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040583311) (lf 12886311008) (lf 16040583311) (lf 16040583311)) (node (lf 114912724066449) (lf 882780298319200264) (lf 114912724066449) (lf 114912724066449)) (lf 141303419363561)) (node (node (lf 26939175854093) (lf 105563317362712) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680295) (lf 109964048465992) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117012018828214424) (lf 8560036937906308562980) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 17114783975)) (node (node (lf 1499287) (lf 8855193839290336739344) (lf 1499287) (lf 1499287)) (node (lf 97926681079912863791333380) (lf 1062965519932293132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 140753058463792) (lf 16443580645) (lf 16443580645)) (lf 141304359002361))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 927836092513239080) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707800064226900869260) (lf 116012436029500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104396091597)) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406334308386) (lf 954868686199095348) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 48933972254741) (lf 639588116927201292) (lf 48933972254741) (lf 48933972254741)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 107215270084660) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772715033) (lf 1080980471687282772) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020867216195738) (lf 140748494667812) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 9445854497302812360920)) (node (node (lf 483355) (lf 954842291477364752) (lf 483355) (lf 483355)) (node (lf 5302181895) (lf 950357387842568212) (lf 5302181895) (lf 5302181895)) (node (lf 16577798375) (lf 134148203708472) (lf 16577798375) (lf 16577798375)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 92919873962120) (lf 954855485616898088) (lf 92919873962120) (lf 92919873962120)) (node (lf 1071971074416656582) (lf 1098994321514725456) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13503584177088541540430)) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834789) (lf 954868686333313078) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 738668408241160206) (lf 974937) (lf 974937)) (lf 139104933028083)) (node (node (lf 12013756563) (lf 12885688387) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 8855392030659290234956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778319) (lf 1044926379994841126) (lf 778319) (lf 778319)) (lf 1144052860663513322)) (node (node (lf 794649) (lf 774711505085333528) (lf 794649) (lf 794649)) (node (lf 128106595147973) (lf 950367284655325222) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 1071964470836232252) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162383))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 1080956277062631464) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 666607515668217864) (lf 53331750395977) (lf 53331750395977)) (lf 1974385)) (node (node (lf 9731956875) (lf 107212047859728) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 109964048269370) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 801722101290909716) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513076)) (node (node (lf 810731505810817156) (lf 1144027568137027662) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325175) (lf 116007604027400) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 114354578456624) (lf 1892547) (lf 1892547)) (lf 2089087)) (node (node (lf 125906229469349) (lf 8855256894083166552088) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769480) (lf 116010422517808) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 1153052359644790852) (lf 136905372803241) (lf 136905372803241)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 1026915284316102788) (lf 83569326637080) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5167996939) (lf 116012436029488) (lf 5167996939) (lf 5167996939)) (node (lf 8855486620552901755048) (lf 1153051260938453072) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92918464454791) (lf 3490139) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 900818893063913524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192777) (lf 747672308961034248) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913457)) (node (node (lf 13892722831) (lf 927848735286345744) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751396) (lf 131954281152570) (lf 134152566751396) (lf 134152566751396)) (node (lf 8120967257) (lf 140747420925972) (lf 8120967257) (lf 8120967257)) (lf 2023543)) (node (node (lf 954862087250813060) (lf 138551552344160) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 17181450430) (lf 140751649439752) (lf 17181450430) (lf 17181450430)) (node (lf 7315726437) (lf 114354578489392) (lf 7315726437) (lf 7315726437)) (lf 141304358985967))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 9150539907251877609496) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 14160461880) (lf 59928551661581) (lf 59928551661581)) (lf 13429788193594314408036)) (node (node (lf 7379454313395251101828) (lf 3178861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62125695639569) (lf 954875282731991116) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080978823360118928) (lf 140746615652360) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 141303419347153)) (node (node (lf 5435957263) (lf 107212585041944) (lf 5435957263) (lf 5435957263)) (node (lf 135802505322675) (lf 927853686309896268) (lf 135802505322675) (lf 135802505322675)) (node (lf 104576584825608356753915930) (lf 1044925280483147812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077753)) (node (node (lf 3825410069) (lf 105564660170768) (lf 3825410069) (lf 3825410069)) (node (lf 112713432342661) (lf 116008006582286) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 936846584397135922) (lf 15906676901) (lf 15906676901)) (lf 141304358904001))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 1135001675372658728) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028331806795) (lf 134154579509308) (lf 61028331806795) (lf 61028331806795)) (lf 139104127393965)) (node (node (lf 13624270987) (lf 3309941) (lf 13624270987) (lf 13624270987)) (node (lf 133602810945683) (lf 1144019870549000244) (lf 133602810945683) (lf 133602810945683)) (node (lf 102762974726248130400632852) (lf 1153002877862707212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528306159701)) (node (node (lf 936828446616682632) (lf 107214598307894) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119897) (lf 136352327729248) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241820749) (lf 1098968476816998436) (lf 6241820749) (lf 6241820749)) (lf 1153058410180968664)) (node (node (lf 499733) (lf 105562780729360) (lf 499733) (lf 499733)) (node (lf 8486430125394151096454) (lf 1044951121959649300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 140751447654456) (lf 16577781927) (lf 16577781927)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3408207) (lf 11208417415) (lf 11208417415)) (node (lf 58827831861259) (lf 927847087629516840) (lf 58827831861259) (lf 58827831861259)) (node (lf 1712209) (lf 140753059340392) (lf 1712209) (lf 1712209)) (lf 132507192058063)) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286629) (lf 1144019870683217974) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777863) (lf 936826793187803150) (lf 1777863) (lf 1777863)) (lf 139104933028069)) (node (node (lf 5704458261) (lf 139651064529022) (lf 5704458261) (lf 5704458261)) (node (lf 8389107765) (lf 1117009263874277460) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1062940778772791334) (lf 942181) (lf 942181)) (lf 14020088513050675216444)) (node (node (lf 352291) (lf 9150341748868272947224) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 116009885630506) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 140751447654460) (lf 132506789404873) (lf 132506789404873)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 30239321546759) (lf 927847086555775000) (lf 30239321546759) (lf 30239321546759)) (node (lf 13758980235) (lf 134154579509296) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1153052362329145452) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111943) (lf 3440993) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419495) (lf 1080963977670688822) (lf 16040419495) (lf 16040419495)) (node (lf 114912858317001) (lf 936823494652854280) (lf 114912858317001) (lf 114912858317001)) (lf 62129722499121)) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930803) (lf 954875276826345530) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120901657) (lf 140747420958740) (lf 8120901657) (lf 8120901657)) (lf 8523800631)) (node (node (lf 10268893331) (lf 7822104113566684741648) (lf 10268893331) (lf 10268893331)) (node (lf 565315) (lf 116007872364556) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 17180360752) (lf 7852630117) (lf 7852630117)) (lf 141304358887615))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 1143997876692320280) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114897932) (lf 129756532932664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057873101)) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 167133284016144) (lf 8855256909476329340980) (lf 167133284016144) (lf 167133284016144)) (node (lf 696403) (lf 8707800026287440527368) (lf 696403) (lf 696403)) (lf 1153054011731837136)) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 1117004870659801164) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 9002812838871671652388) (lf 1810587) (lf 1810587)) (lf 113643491687329514818043960)) (node (node (lf 84122707067016) (lf 864790094165737488) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111747289221) (lf 950367283044712462) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 8707718984583891894322) (lf 1892455) (lf 1892455)) (lf 141303956250817))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 8855247895680004816936) (lf 57728186064937) (lf 57728186064937)) (node (lf 100948774286038799349235726) (lf 1062965523287736382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999)) (node (node (lf 5167521805) (lf 3408249) (lf 5167521805) (lf 5167521805)) (node (lf 133052988022930) (lf 1135006070466150452) (lf 133052988022930) (lf 133052988022930)) (node (lf 9003002018649834406084) (lf 76969840869388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867061)) (node (node (lf 114358941221000) (lf 113262784528442) (lf 114358941221000) (lf 114358941221000)) (node (lf 11511308765289750364184) (lf 1135039060378615920) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 761933) (lf 91263223595046) (lf 761933) (lf 761933)) (lf 8523833403)) (node (node (lf 12819062935) (lf 1144019868133081104) (lf 12819062935) (lf 12819062935)) (node (lf 44535120437257) (lf 950352990869733412) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642343) (lf 936853181466918972) (lf 66528037642343) (lf 66528037642343)) (lf 3211529))) (node (node (node (lf 40134925950983) (lf 3391829) (lf 40134925950983) (lf 40134925950983)) (node (lf 10994736881380117200906) (lf 1116998271979421736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523155985) (lf 5239505895649074839560) (lf 44535523155985) (lf 44535523155985)) (lf 16175194319)) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 8855364996966898057270) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023635) (lf 6567779561946705330196) (lf 2023635) (lf 2023635)) (lf 136905641205941)) (node (node (lf 99516071190675) (lf 112163273048140) (lf 99516071190675) (lf 99516071190675)) (node (lf 1432213954964701238) (lf 950336496316022792) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 942187) (lf 8707664936990316838954) (lf 942187) (lf 942187)) (lf 141304224719085)) (node (node (lf 10773348927599102173218) (lf 864790094702608408) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128107668971721) (lf 950363986388828202) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108608430249) (lf 1071986461069115452) (lf 128108608430249) (lf 128108608430249)) (lf 3522845)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 1116998270905679896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 116010422599730) (lf 1679437) (lf 1679437)) (lf 16040960235)) (node (node (lf 92919001325701) (lf 3228003) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819161231) (lf 112163072344140) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 74770817679368) (lf 114912858284177) (lf 114912858284177)) (lf 132507192107241)) (node (node (lf 1187857) (lf 878301993096364056) (lf 1187857) (lf 1187857)) (node (lf 34638441930775) (lf 918844288031883336) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885001) (lf 747687701855387684) (lf 16711885001) (lf 16711885001)) (lf 16712130743)) (node (node (lf 1237139) (lf 6715371526736136437776) (lf 1237139) (lf 1237139)) (node (lf 1613893) (lf 950367282910494732) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 140751447654448) (lf 7852564517) (lf 7852564517)) (lf 1153061709118554302))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 105564660367400) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 104459175182396) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091621)) (node (node (lf 2885902347) (lf 3342703) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 900825490670551092) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728659) (lf 1153052355618258952) (lf 1728659) (lf 1728659)) (lf 7852679219)) (node (node (lf 3288473609) (lf 98967589773364) (lf 3288473609) (lf 3288473609)) (node (lf 31339772813353) (lf 113262583349326) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056395) (lf 1044925280483213348) (lf 2056395) (lf 2056395)) (lf 141303956300009)) (node (node (lf 118757524684936) (lf 7822239221555506102288) (lf 118757524684936) (lf 118757524684936)) (node (lf 8412670170696942895236) (lf 950350790772703252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 114354578489400) (lf 7986798631) (lf 7986798631)) (lf 1157564758855909568))) (node (node (node (lf 4764852231) (lf 3375433) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402149) (lf 7822239234749645635624) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 1098994320709419076) (lf 131405666967695) (lf 131405666967695)) (lf 13503584177088541573222)) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579237) (lf 1135007169977466934) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 140746884087820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 112434676557187077582389300)) (node (node (lf 10403094675) (lf 113262785462350) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 7822338331533634011208) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353229) (lf 140748628820006) (lf 16980353229) (lf 16980353229)) (lf 16980599019)) (node (node (lf 12751913102) (lf 954842292282884112) (lf 12751913102) (lf 12751913102)) (node (lf 99135164195684672269221896) (lf 950357389050527782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642281) (lf 936856480001851452) (lf 66528037642281) (lf 66528037642281)) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 9150485872852442087464) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 639585917098639368) (lf 62128917192783) (lf 62128917192783)) (lf 17114718439)) (node (node (lf 1216014781417381894) (lf 13087014947) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 64325524299797) (lf 9150666024534118629430) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023575) (lf 1153011674492731412) (lf 2023575) (lf 2023575)) (lf 139104664330421)) (node (node (lf 117108257235077) (lf 1080977173353726030) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114341567) (lf 116007603929096) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 8707718980185845383210) (lf 1876163) (lf 1876163)) (lf 1153060609606910172)) (node (node (lf 95119098552453) (lf 864791194214252568) (lf 95119098552453) (lf 95119098552453)) (node (lf 7969930299079227113608) (lf 1062965521945559082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835899561) (lf 140753863868476) (lf 136904835899561) (lf 136904835899561)) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3326257) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 7822338305145354944536) (lf 15503532199) (lf 15503532199)) (node (lf 59928551710789) (lf 1062965522482430002) (lf 59928551710789) (lf 59928551710789)) (lf 16040943787)) (node (node (lf 110512261177481) (lf 3211625) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635782310) (lf 131954281644144) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178579089) (lf 936823494652952584) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074449)) (node (node (lf 44531361898509) (lf 107215269855256) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307581975) (lf 1080973874617516104) (lf 34638307581975) (lf 34638307581975)) (node (lf 761931) (lf 1153012775078117412) (lf 761931) (lf 761931)) (lf 17114783927)) (node (node (lf 12282159239) (lf 9150341744470226436112) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1098994316951322636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1071986461069115440) (lf 15638241477) (lf 15638241477)) (lf 141304359002353))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 954857690277511208) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132620) (lf 127557509644348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091565)) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 105565196648500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 6051198665889813790732) (lf 51132995510293) (lf 51132995510293)) (lf 16577880243)) (node (node (lf 114908697059469) (lf 927848737702264884) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279136297) (lf 1117009268706312276) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321749) (lf 936838887815741476) (lf 6510321749) (lf 6510321749)) (lf 1153058410315284712)) (node (node (lf 1269907) (lf 900825488254631952) (lf 1269907) (lf 1269907)) (node (lf 13893181639) (lf 116008409301012) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 17180360760) (lf 15638257863) (lf 15638257863)) (lf 3227907))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 1116985074618155048) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 936862535504150670) (lf 140751650029648) (lf 936862535504150670) (lf 936862535504150670)) (lf 140203907735787)) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834773) (lf 105565330866230) (lf 33538661834773) (lf 33538661834773)) (node (lf 680007) (lf 747675607495917582) (lf 680007) (lf 680007)) (lf 136905641320661)) (node (node (lf 7748434236364146507923) (lf 13087801440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 9150539935839179931724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 140748628885542) (lf 1040479) (lf 1040479)) (lf 2072701)) (node (node (lf 794641) (lf 756688304174596120) (lf 794641) (lf 794641)) (node (lf 110514274869385) (lf 950373881725190182) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 140750642249788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244303))) (node (node (node (lf 79791760605869319544422404) (lf 3490135) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119165653132) (lf 1116985074618466344) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843418185) (lf 7674512142180183867400) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946281)) (node (node (lf 113809185431691) (lf 105562780229648) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 112163071557690) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 801722101559345172) (lf 5973385289) (lf 5973385289)) (lf 9298276040563618382004)) (node (node (lf 954846693886673028) (lf 116561319559252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325175) (lf 950367282642059272) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 127550328602672) (lf 1990891) (lf 1990891)) (lf 14093884496544902529118)) (node (node (lf 99517413499013) (lf 9150404799263056248856) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443753096) (lf 14160429104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 8707908152260916215888) (lf 132506789159081) (lf 132506789159081)) (lf 3162407))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 1026919682362613892) (lf 1116976278525132824) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5302214667) (lf 127557509644336) (lf 5302214667) (lf 5302214667)) (node (lf 9150634525732254580904) (lf 1153052360450097232) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 129753983254668) (lf 1080962878159061044) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750363153) (lf 7674593206973476683784) (lf 53331750363153) (lf 53331750363153)) (lf 62129856716849)) (node (node (lf 13892722831) (lf 954870333050617872) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751380) (lf 136352327729210) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510288921) (lf 1044916484390223892) (lf 6510288921) (lf 6510288921)) (lf 8121147507)) (node (node (lf 1237015) (lf 139651063988320) (lf 1237015) (lf 1237015)) (node (lf 17181450430) (lf 950340894631034892) (lf 17181450430) (lf 17181450430)) (node (lf 7852597349) (lf 127550328635440) (lf 7852597349) (lf 7852597349)) (lf 141304358985919))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 9371900836136794882072) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100344237589254090412032012) (lf 116011630624824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429734148749317144652)) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 167129056083984) (lf 1117024660526923888) (lf 167129056083984) (lf 167129056083984)) (node (lf 1080978823360086160) (lf 7674701293364533772296) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141303419314385)) (node (node (lf 44533509398543) (lf 1080971123154092056) (lf 44533509398543) (lf 44533509398543)) (node (lf 135801968418983) (lf 954875284074168396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 140748494602276) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 31337759285257) (lf 1080958478233501712) (lf 31337759285257) (lf 31337759285257)) (node (lf 125908377215173) (lf 950357387439915022) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 1062947375842558002) (lf 16443547845) (lf 16443547845)) (lf 141304224751857))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 1144008874627416104) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 17180549180) (lf 61028331806735) (lf 61028331806735)) (lf 9298240007368016167116)) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067639189650) (lf 8855337974269622157364) (lf 100067639189650) (lf 100067639189650)) (node (lf 134704738771141) (lf 738667308729532428) (lf 134704738771141) (lf 134704738771141)) (lf 66528306159669)) (node (node (lf 936828446616682632) (lf 1080971125167358006) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279021593) (lf 138551351017568) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369941) (lf 140748494700580) (lf 8389369941) (lf 8389369941)) (lf 2056315)) (node (node (lf 499725) (lf 1080969473349779472) (lf 499725) (lf 499725)) (node (lf 1646665) (lf 1062965520469164052) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1062977062656868408) (lf 15503777959) (lf 15503777959)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3457359) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577679573002) (lf 954868685393788968) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (lf 16175194343)) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538930286613) (lf 8855337975369133785142) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023641) (lf 1062927584633257998) (lf 2023641) (lf 2023641)) (lf 139104933028053)) (node (node (lf 5704425477) (lf 927851487487967304) (lf 5704425477) (lf 5704425477)) (node (lf 1423205656064114740) (lf 9372081013107238862932) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 876647) (lf 1071947978161750054) (lf 876647) (lf 876647)) (lf 14020088513050138345532)) (node (node (lf 417827) (lf 105564660236312) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 950357389318963242) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 1062977062656868412) (lf 132506789404841) (lf 132506789404841)) (lf 3473689)))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 954868684320047128) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772278987) (lf 17181597744) (lf 15772278987) (lf 15772278987)) (lf 7449976939)) (node (node (lf 84122371432581) (lf 3473761) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819193999) (lf 1116992774689718326) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 140746615554056) (lf 132505178595533) (lf 132505178595533)) (lf 62129454063665)) (node (node (lf 1171591) (lf 1135014318145765392) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 136347495694394) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 8560226080294565445652) (lf 14564368585) (lf 14564368585)) (lf 16712130803)) (node (node (lf 1253527) (lf 684626314640162832) (lf 1253527) (lf 1253527)) (node (lf 1614019) (lf 950357387305697292) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1044949469739221040) (lf 7315693637) (lf 7315693637)) (lf 140204578824383))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 810742502201393192) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 130856044576824) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873069)) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 1369155862660448272) (lf 105565196337204) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (lf 1153054011731804368)) (node (node (lf 3288473613) (lf 107213927809064) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161174) (lf 1135019269169315916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 1153019372147982372) (lf 1728715) (lf 1728715)) (lf 13872496543862660726840)) (node (node (lf 972861642219094152) (lf 7527082309176361648144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412670172896167502018) (lf 1044951121556996110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1153049059901898802) (lf 7449944167) (lf 7449944167)) (lf 9482770506747171700928))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 9150395800859894513704) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 950373883738456132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856929871)) (node (node (lf 5167489029) (lf 3424633) (lf 5167489029) (lf 5167489029)) (node (lf 133053122240658) (lf 105565330554934) (lf 133053122240658) (lf 133053122240658)) (node (lf 8117540287063797563540) (lf 936825693676175372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528305913909)) (node (node (lf 1204243) (lf 13087014970) (lf 1204243) (lf 1204243)) (node (lf 34638710399027) (lf 1144046259633373296) (lf 34638710399027) (lf 34638710399027)) (node (lf 1024093) (lf 91263492030502) (lf 1024093) (lf 1024093)) (lf 8255266875)) (node (node (lf 10335993998) (lf 7822320286348798918672) (lf 10335993998) (lf 10335993998)) (node (lf 57729259970569) (lf 116009483075620) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 1062953972912341052) (lf 66527500754985) (lf 66527500754985)) (lf 3227913))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 1135012670488936488) (lf 11611234443) (lf 11611234443)) (node (lf 53331750412361) (lf 630578717843881992) (lf 53331750412361) (lf 53331750412361)) (lf 140203773485263)) (node (node (lf 1215980696489771014) (lf 3441023) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 64325255864341) (lf 8855392018564662329398) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728663) (lf 738671706507608084) (lf 1728663) (lf 1728663)) (lf 136905641074869)) (node (node (lf 117108257235091) (lf 1144026468625399884) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953575607) (lf 950340894362599432) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 93462515351594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445872513900345131228)) (node (node (lf 10773348921001831055364) (lf 810731502253277208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035209) (lf 950367284923760682) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 1099008059235991612) (lf 136905372803301) (lf 136905372803301)) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1135012669415194648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921925) (lf 950367285460631602) (lf 44535388921925) (lf 44535388921925)) (lf 15906726059)) (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583335) (lf 113262583971918) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595473) (lf 936823494652919816) (lf 132505178595473) (lf 132505178595473)) (lf 141303419363565)) (node (node (lf 9346855575561) (lf 107212584730648) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 927851487286640712) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564270233) (lf 747687702123823140) (lf 14564270233) (lf 14564270233)) (lf 17114783987)) (node (node (lf 12282159251) (lf 864783497095872528) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 950373879980359692) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1062977062656868400) (lf 6778560549) (lf 6778560549)) (lf 1153061708850118846))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 900814494748966952) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132676) (lf 116011227922492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823949)) (node (node (lf 5033517067) (lf 3408241) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 918839889180065844) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 639588116121894924) (lf 1744981) (lf 1744981)) (lf 8255332403)) (node (node (lf 44533509398537) (lf 13087801516) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772813337) (lf 1080977173152399438) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 1062939679261130788) (lf 1663131) (lf 1663131)) (lf 141303956283625)) (node (node (lf 118757524668552) (lf 8855256889685120040976) (lf 118757524668552) (lf 118757524668552)) (node (lf 8412670172895966150788) (lf 950352989795991572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 127550328635448) (lf 6912794663) (lf 6912794663)) (lf 1157563659344281792))) (node (node (node (lf 4765048839) (lf 3408201) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 9297978760649094119464) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532717199) (lf 140751649931332) (lf 131405532717199) (lf 131405532717199)) (lf 13503521126143666995278)) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579221) (lf 900825490804768822) (lf 31339638579221) (lf 31339638579221)) (node (lf 729171) (lf 8560226075896518934540) (lf 729171) (lf 729171)) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 116561320345684) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 7822347340931912024140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297895628) (lf 91263492096038) (lf 138553297895628) (lf 138553297895628)) (lf 17114816755)) (node (node (lf 104463940632718) (lf 9371900831738748370960) (lf 104463940632718) (lf 104463940632718)) (node (lf 99135754527527676485877768) (lf 116009617260582) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 1044942872669356092) (lf 62129453998121) (lf 62129453998121)) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3408215) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125925) (lf 7822338313941447966760) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 639585917903945736) (lf 53331750412305) (lf 53331750412305)) (lf 17114718415)) (node (node (lf 1216014781350232070) (lf 878285499884830736) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 64324987297813) (lf 9298239977124063477814) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108004269683425430) (lf 747678906030800916) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 134705544077493)) (node (node (lf 117110136316053) (lf 1117005970372755534) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114341567) (lf 950357387037261832) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 936846584397054000) (lf 1925351) (lf 1925351)) (lf 1139548161054703836)) (node (node (lf 125905692598437) (lf 7822239225953552613400) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560226109437932765320) (lf 1071972721200316458) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 8560226106682844512324) (lf 128108474212521) (lf 128108474212521)) (lf 3260709)))) (node (node (node (node (lf 873778601320824964) (lf 3162419) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 100616656707719) (lf 7822347312344609701912) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162629) (lf 1071972721737187378) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610)) (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 130853293572238) (lf 136352328155256) (lf 130853293572238) (lf 130853293572238)) (node (lf 132505178546321) (lf 1044909887320457224) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363537)) (node (node (lf 1140973577) (lf 918841536568459288) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855638) (lf 1117002671636545608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 680011) (lf 90163711967268) (lf 680011) (lf 680011)) (lf 16577781943)) (node (node (lf 1253401) (lf 810742500590780432) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 140751649472524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 97860561862706) (lf 15638241445) (lf 15638241445)) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 94569275064360) (lf 31339370061861) (lf 31339370061861)) (node (lf 8707854107422429315212) (lf 129749620514876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057627309)) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 1080969475765698612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 6124985642184786214924) (lf 64327135043605) (lf 64327135043605)) (lf 16846315699)) (node (node (lf 114908697059465) (lf 107214464090164) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136281) (lf 1135023667215827028) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321741) (lf 1044925280483246116) (lf 6510321741) (lf 6510321741)) (lf 1153058410315284696)) (node (node (lf 1269899) (lf 918839886764146704) (lf 1269899) (lf 1269899)) (node (lf 15503794375) (lf 116008409333780) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1044949469739221048) (lf 15638257831) (lf 15638257831)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 127554691580040) (lf 1134999473396072488) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071971074416656526) (lf 1062977069569114216) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192090831)) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325524299827) (lf 1080969475899916342) (lf 64325524299827) (lf 64325524299827)) (node (lf 974919) (lf 78069084061710) (lf 974919) (lf 974919)) (lf 136905641320629)) (node (node (lf 1220629) (lf 131954483134576) (lf 1220629) (lf 1220629)) (node (lf 4094124085) (lf 9298113888429124780108) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 882796790993616934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 68727732084845)) (node (node (lf 158336117047312) (lf 864783497632743448) (lf 158336117047312) (lf 158336117047312)) (node (lf 128107132035271) (lf 1044951123167608870) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487591464) (lf 1044949469739221052) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293455))) (node (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129753983303844) (lf 819754099771097140) (lf 129753983303844) (lf 129753983303844)) (node (lf 62128917192781) (lf 738665109706276872) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946257)) (node (node (lf 9731956871) (lf 105562780491792) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 113262583201850) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901717) (lf 1153019371074240532) (lf 8120901717) (lf 8120901717)) (lf 9150688575524852891828)) (node (node (lf 954862087250813074) (lf 1144030866671910996) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2089151) (lf 1062965519663857672) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 129749620293680) (lf 1925315) (lf 1925315)) (lf 14093884496544902398014)) (node (node (lf 125906229502117) (lf 9371765728147973521432) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 14160461872) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 8781695128555888640080) (lf 136904835670185) (lf 136904835670185)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p27050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abe3578ca70fc60a2464347e38d5e329c4ca88f9192e080c1148c8d0fc60c3c64982fd193a32c44d082730522183430b8cad1c2616343b08e5c9343325c0f182030452323405e80c318e631e408d82a71cea3a623f1c6af194e23e464687e3017a030c639814718f2046c4d2836f13411f8e0f186af194e325c1018229191a0a441478c791d321ff43dc881505521f8c70946af992e080c11489b10f721ff43578e95190d1abe35789a711f2080c4d4820304aa32ac4d18c8c9353086454649a78406095465586af06d2265447c8c97191a0c3464982fd193a32c4392828b134e3a5c656868b0ec22a745538aa90f520e0a4d3cc730406095465588f9191a31e40a3811b134e268e1468685195d1abe4d887b90ffa23e464b82030452323475180bd018631cc0a38c790236269474a89a3190e095410c828d0d5e26843d2836b13513a8e4d887b90ffa3a8c47c82729d47325c10182290c2e187465786ab04aa321c0f183130b66084a4d8c8151362080c1148c8d017a030c6398ea198f22a2608d82a693631f8c4d84a879c260aa24d8c815040626540fc88f90452323415482a71c26045414980e118f2046c63947e391f21f8a4cac8f9150e167c104803f133e0a4c1478ca71362384c30b8994933f31cc22c8c8d18f2051c08d899e9363080c5438255190e325c11489b119192a1e47c8c97040611646468cab04be0a2410c828d194e29fc657830d0d0a2a0c6498a871ce61abc65887ad0e4a2a2274fc1e3061e0aea47ccc8d192e09dc101822911f20a4c145828f1c26321c65389b1855239d474a48f9991a325c13a8c73040607cc13b822908b231e40a3811b11f20a9c40a87b90ffa3a646438255051a384c35589b09d333a540298ca71d32085274ec7fd11ae3a6e40a82a69d3316cc1488cae9d2f02f43f14e9583c60c4c10982110b66014c657829318f1391e2d786850bb51a5e3ae8649196619ec34b86a1195e32ac3928e469d2739d41574e9181723a3e0918c789d1b12dc25f8ca9076f0e3c21a83b6903f143c268477991ae207a101c203192d1dc63b8852b0ef139fe1c783b69ccf019c27b4ab18b721812101c20318e6071c64e49af8b72180a461c8b31185080e64e82031962116401f8ab104ea09ec6448cad03ca1d844d782071cfe31f417d8c9306a639bc73383669cff071464e4e5d8c4a29461548a4d9cbe229a4d7ccad08b232342cf81ff19561a2c1268a4d149226bc5284ab1991a32741018cb1040a167c2d28cab195a1a2c1268761148228d452289af8f561ac24cac00f04e5080e64e8e7f040609dc13a8c73132a39746398cad08b23a04654843b084a2ac24cace7f040609d46398277195a16a422c8c8d132a3a041038ca9087600442128e4d19260d3c653828f18f2051c08d89ae932b31cc64682fd192e324c1a78ca7051e0a2463c8147190e046c119830f132a0dbc4cb4e8b8fae397e46c8816840716a41018205060200fc72f4e7f8b5239fc1018205060200fc63e8e89993a3a1e0e48c729cff32240f285a908b232347438cad1cfe184464e82831d1200fc73782071012203418082fd0f721efc63e8c9719262054452882302a20ab441282bf05520454185830f0aca09346438627195610542df80e3002a089a744cc890b520d4c1418c93007e0bf41034e8784f631cc64e8e871cbb0c0472e4e8784f631cc64e85a9040e010c72e4e8586a63272456c7c711593a0e46b87fc9d03011c2d582069cff32b4646867b0d16384c6558cb31cfb16e439b86029cf71a5c6594e578f7e200244cc56f0f8e226222cce571926116464b47ef91661fba22cc2d31939018e1c8806308b217041e24e798c2209a2738c39d1951395e7388c7d05a2055c16380431cad39de1548e758ffa235c40a4e738b521aec1048011059539c67388c969cdf39bc1348c730c2209ec6564e7185ce3272737c0b104cd39b63ff8e6b91b2202a734c351193920960a882b88f831f044124e679cb620ea3eace5b0fa939961c780470b560eca731c78d0f6939861c780470b560ed23f1c61704e51f163e287e29cbf31cc72ec1c918f9396e46b88089cb323644104e57830605ec0c985130369110600382bc88771104294843a8fb3221c3ec484d9192213272ac0470b560812729c03f01c139461878c969c9f22a43fac8c90fe9393635d82cc9c9716a435d82cd0022082244ac7bf112a15ba724c2c7059200442b982089c8f16bc2ed4e4583ca014c10a4e438d760bf437f4e41867a0d1c4fa4e3f809e16c410a4dc784be096c2cf860090b71aec2cd86f88c17234c304c8bd10b50fa630585710c110f6e1f483db09ed35fe6bf868f0d1a371a6bfcd7d0d1235fa71ece2303ae0ff60df801e87ef0ff427283f69c770e3c26585a7076d186e3c587b48c33186c30c853a9c73145c0d94e378a2e06d271ac88b0bc3237c43645df8bc215842ef4e33837e031a718c8df111521a620084268f931f244344e2f82ee06ca716c3bd0812123422e4e2b877a1182714c409086d389e28c81b4836f06ec1af8356835b06dc27481ac9c4b18443124e23832a06f40eb4e218b36180270fc6310c82160a70ec50d067e1caa70dc6830cfe379a70cc1bd02f5385e50a8ae1066e2b0270acc7d034a325a709ccaf195a1a0464640bf817602fc29d4e1182ae0b2a707c1e103dd) (q (ReplayFast.packedGroup 6 0x1abc64481e50452116407b8ca706a209a410c88091ce61ee465888151076226c2c382a906ce1a143458caf195a169430a869681ef11642b540ad8d5e321c64481e5040608a422c8c97088202b4649830f04261ffc3dd880b104232741a98e9f0ada09a2056c441192e1abc6438c8903ca080c11480ad194e0c4c10987ff0f76202c07b8e691cdd03de10182290d5e32240f28c870882325c0568ca70626084c3ff87bb10161ff43dc889b1076097c2cf845901ee0bf47348c9d196209a473c83670ac6183434b8cac81ef080c1148c97190e02b4653831308b232343578c8903ca110410987fd0f7220bc1a58723102a0aa433d87ff0f76202c424825f0b3e24d4104829d004200fc02380430b7231cc6548c7d1b8e02c41e3826b0ac6392c1ce84bf196102b61328441015a1abc6438c89040608a422c8c8d193a15ac0fc82fb05fa31f407b8cad0c221b643dc810c8ad715ac54140f78406097c2cf88f90b72185434a82650c921e3c325855501ee1afc3b9478f8a6a1d4c3c785830cf20e4414d845c8d7f097c2dc878d0f5219e414d8e2d1b8d03de132820304be23e434a859f0c2a192c32485550d5e16e42208c87191208a449b858305361afc63c87730166014c722878d100219e43df84430fba03da47cc2650882080c05686af190e32241148459191a32bc30986d90f7220541538115132a23e45414995995e3234357820304ca08a46448c870882184c36c87b9102a0a9c08a80ad0ad623e60fc82fb18fa038474446d983ca1ff44048215000a09aa2b5c36f1c91099622086af190e32240f282030452099465786130ad60854002826b10121ee440a82030452323415482a71c2609ec0978c728ad71abc6448caf0c2607941018229191a1ff43ff87b90f762054405826b016231cc13d8a8684cb080c0f984410d5e321c64481e50452116464682650616084c3ff87bb10160a6c63c80b304d61844656827b18e6051c08d836f135909963578c8903ca15ac73788f904ca1b6247cc20303e61abc64481e50ad60b1c0ab8c7d04d61844656827b1d111f5e46c87d68ad7080c22086af190e3224114880b0f761ffc72289a28883325c64385670b6632bc2208313194e1b6440487b9102a15aa36cc6af191207944ca456b992e321c2208313194e080c2d98caf04523234153829b1d1d110610186d9190e16cc65786af191207941148441000a02cc1088c790ffe1eec64e880b1cde0d4414d8ca68883080c36c81f303ea321c2d6856b0ace158464b80ad0d5e32240f2822908b23234220826b1926202440587b90f76205441788490ffe0844000804b11f20aa41a5834918fa19ec391819f02ae06046e3801f096e0f1c1c78e7091f3057c3578c8903ca080c114856704d620243dc882f11f2325a36ccc870b6632bc2d6856b0ace1584101825f0b3e325c3578c8903ca08a422c8c8d0db2008401f8047008607e4639899f195231f4058829b088209ac6538c9310120c4c3dc8815105e2124154834b0cf61c8c6e383c7073a12dc25f8e4319611b6664385b3195e159c3578c8903ca1b64134826b1cd202cc4d18ca68db3325c36c820304be167c1048c870d5e32240f2822908b2202440587b90f7620bc3ff8349042200142208c9305f6385236cc6af192e159c64385b3195e0c4c6538c8903ca1b643dc8809132b09ac05989a28fc715543b946d9991a080c12f859f0412321c64e87e318fa02b4114810d902a0a9c08a81c901c231ca056c9a10ad22654649810d001e321c1018229191a325c12f859f04120bec17e8c7d193a32c405688090f72205444d88a511820a9c08a89a9134215842d98caf134e31e408d8c7301d6105436c8cad0ec218a236cc2030452116430a8e8d0d2e1b624d3c0b91d0d26864ca8c93001e0434101825f0b3e0824357822905f631f44d08c87134e32224d4c00f021a080c12f859f0412265464982fb18fa26843578c87191208a42b389a79c8a31e405c8e88815b268405686af190e32240f282030452099c1358e690ace184c6538e45195e268e14d8c7893432654649810d015a003c3578c8903ca080c11484590ffa1ffc3dc87bb11362304405826b0ac615b43068611195a169410482fb05fa325c63e8cb10d2e3a2474686d8932b02b43578c8903ca26543ff87bb10163a141334995815a1104357899488831abc6438c8903ca080c11484590ace15a4135880b101a1eec3df8c970ffe208c220410d8d5e321c64481e5040608a422c810d19260db4405880d0f761efc3ff8823134215a464b8441861e110410849a18d5e0434649836d10161eec3ff8995990e32240f2820304523944109436d8d5e32240f28e851cdd043605686af190e32240f28203045204341b68cad0506184405c826b18f2210e4068e571c890db60868c9d040607cc056801b0d5e321c64481e5045209ec639899504061abc64481e5045232343fe87ff0f721eec40a880b1cde09ac1a88613194e32bc14d8ea0821b327405686af190e32240f28203045232342b385ad0b6609ac657880910161ee43dd8c97102a210c15482a70cf62684656827b0c2a31cc08d8c79021a0a6c33c8ca70ef60d44189836c9343080c11486af19120794056856704d620243dc8815191a0a9c3108e9105052656109830b058d23e622c8e1506911f8e17d8e511925) (ReplayFast.packedGroup 6 0x3b4e0bc8171003d3b462e983d69d9f154c3bb4ecd881214ea765c66b0f6d3b26257851306123954269432d91be2332195c32b09ea0cb2763c7eb11262392762c74b0d9a3b0e1b087649d473a8c3934ec183263afe28981b09d7b12b436584c49d77144c7464eb98a5a3852653c09b1c6d28fe2f088cc946b023c041801e93271eac1c44837946a28fc41b819b06e207540ee8103132531e63848c78948f145c0d84a4591be20d2521c4ad072e1302415c8eb105529063388a36947b32b44654a3b877221d6475887509c128de38b871b0b05134628984d0946723c4433c8bd10cd28c631d849d087928be37a85530ee5276e27f892f8a9e12b43658765038a131241bca31125e28fc2748a35146606ec27c84e709ca20dc52185590a86076c0ee89db1326144c28b8a3d146e12b45178a471d3e1e7c3d28a4514820d8c3a586cb194e3aca517c559106e290c385874d06d61dfc47488ed11d6237c44488810abe1494232846f07fe3a3c51d492f946a28fc5188a2f148e0ddc49781db03ba276c4c9818f03a2075446381bd01fe007c04781b4945f28fc2ae883714861c2c49781db03ba276c4c9818f14661d341b5877f11da237c41a81b7145e32ce0d881b5006e05b465941b7856a06da75bc17709a13ad628485d30e5d3ace28184850abd3ac60828e2c9d5f1d4c3b94ead892e1182751c4df07ad3a4638a873e954f17bc2c18a398c561d543b74837954e3a8c5238a35106e1ea45228749147e150c3d68a410a32157449781dd1326063c0d881b5006e020c04d8a370a0612142af888911d623a451c8a310e1a1dfc1b58a3294730dc471888c7037a007a41bcea3148e20dc28c873f0e2a28c4519836b0e9a13d40da870509e2157451f854303ba264c04d8a370a061dfc47488eb1112157c232847b08de28e47488a3a9d57154c2684ea98a721dca416c8d110591f9646887e49d4f1c4c38785829d4b237c46e87669d4720dc3888a350f461cfc2748e9e9d4319a422d4e9f86ee1e4c29c81d09d331d643ab85829d2f12cc3ab86c09d2b16643024e9188123a3e082845c9d1b12bc2a884d09d1312bc2684e8787421332742c491081210e273dc3ff087d39ce25784cc9ce3224c44848098c2a1a544044e6f82ae0b1a734c37f015719ac3cb40a98152003405549a98bde26a2101c5b90b32080a72fc6710cea160a72ec6df0dda160a725c7a10e221b6c37287511c9520de51a8837148e39463d1838586ee0e12725c7911c93197433185829c7714640d84e3186e238560cd81d09c2714644d34837954e28d441b8a3d0a3224bc0c781b1036a28fc0ba816f03ba264c659c083003e321e0df80f9039d20de5198c87145e0d7c3a686c30a9205a46598893106e23947098a450f520e141b48371036e0ad45184e138a921d92643ca330e9a1b0c37486ef148a28f41b18547190e32cc44988e50ec932ce2568871098a13ec51f4cb18a2a17e43a14caf955221b2656c8eb11d132ae2aa863b0ee932a61de83fa994f26c43b24c9791be2372649c8e118fa1312437c86f0eca23444704c8d87b23226436885791be215a643c15f02ca2a344ed4c7d91a221ba63cc55d0e9226543bf8c7391ba2aa646f88ec954f276c0ed8a3e951b1464543c18f03612a062dc8790936338c446e49a98e22178c2c187590cba1e424d3c1930361268e25786eb0c32160a4d0c6db0dca160a3f4c8df0fd1267e448889311a926563a48764926b1c4437788f98a221cfa463c1bf03a107be01981ee913f15441d084ce8ffb01ec2e3c7fd11ae1f2a2e2c5c70b8a13da428c71d0f2504362e3810c908300f4074483f84e2160a410c5990c05202e2cd86029013166432542738c2e02f413c827281d7397c3f940e781ce003c07548018a2a13da3eec51903651f1e27a81b28f7f14643888740864b16ec35e83250f161cd439047bb916620fa3dcc15705fe39323c7c0b304d51d1628a85ff0e811cf644388508db3055c36ac03d02f51afe30886288d5f0f0400f4697871a12fc1ce456b8a1e13da22cc59b0c090db602284cb0305080e34a8604821b019c11340f7808a38ea056cc8d040608a43578c8903ca02b412a8cab01ee32740868ca706a239bc40487b9102a0aa415386850d1632bc656827b18e6046c14c8c78821b323410180ad193a03dc0f9825519561abc6448229021a31cc13d8cad0c221a2c2c28e5d05521d8440a8cb10f7220241b68c9306460a7635d82c8821b323410180ad04aa32ac3578c89045202c414e88090f722054154868502190a7605686af1912079414e826a88831e343d840f7993a1abc64480f70c2232b42d28613195e18342b68563040602b412a8cab192e11642208ca706a239ec3248cb30eba1db41b38cb110821c9436a87c7118d110605686af191203dc14ec613021b0a5c65740f7840602b412a8cab01ee16bc6578c9d021a0a7465342658e7a139c3a240f7993a080c05682551956325c1148c8d01ee099417e8cb10b0e1c940868ca7053a32bc34282a90bb620641a5c8c9113d0a7614b80ac821b1abc6448e69021909963578c8919260d4c086c20301ee07ec64680ad04aa32ac3578c8903ca08a422c826910121ee440a883b05520d9c33d86850d161d746578cad0c2a192207bc6af1912116407b8c9306a62a0207bcc8d040602b464b82551956))) (q (q (ReplayFast.packedGroup 6 0x2694463c09b1173063c71b442b90da10ac28c8890885710ac54c48599172216242bc4ad0a9e0d9464948419dde23921eac3b910d20f5442b886088572a6c0ed8a9b152613f42158aa10a9e279c4208a9d118e222c46f88dd19653bce2cf86049967153c49b81dd134a063c54883630e961d943698cb3150521064f3884115353b260c981b299271d940b48c929d6f1c4439f87430dbe26a2436c86d11212a2e07c887181fe007a436c86d153e10ac550883710e2139427c85130a2e2a6c54c8a930bb22a2c3db83e915220d8c6f54a8b95421b2c2568a910ab2153c0dd83630e961d9446e88db11be23ac445887f0abe1494232846f07fe3a8454b487190e22a6a463c5591d6d21c641b842b15422a7c43688711532153c0ee89a5031e2a441b18ec9118e0d0c0d881771505231e2ac8505031e2a443a5876511ba237c445855f08ca233449b8ef30e162a2c1be873103a2075446385cb0bb206f407f8a93146a007c772804507ed3b2636186cd1d922a0a779c5051e3d2a8e19e870b0e5521c636584ad0a0a153c0c78a9106c61d2c3b288e5112621c2436c891153e2a8c384842b15421d2441b8ef309f2144c28b8a9915261b2c2ec886d0e4d3bce7798a9a90e321c478d84c49e431c243a4854f06ca1b3478fced70ec924be466872690db233446f886d11ba24ba779ca9f15461c242158aa1106e14144208a9d0baa2a44779872f0e4e0d0c36186cb15063b2454c4841926e077442089a49d8305dc7604f1d88de3c0a78dc15f03611d563aa87530b053c6629685390eed3c5e46888589e1318d478447ed908e1fb2784c62b0b053b960c7809b035d3b6e3a8837f1dc932ae3ce8751195523a639788cb10c723ac2ae88e90efd21064208f0e90472324411442b95363b6c431875108560dfc76f486395462a6c5488f17153a10ac41b886309992aa63a6855d06d61c343bf4863831e150c3a685191e123c644318a92906b2aa441a4f198aba140c24285d71d66222444688eb11a223a442c877f09be0f5c0358e269e2f2a6c2158f1383ba3c4c4d24f158e2a1d0a0dbc74d06d606da789c519126e3c4c420c49d031e040c0e781bd037e28d40d7884102853c4e49b8f0f831e040c782c14b039e020c04781bd07f939ee08181ce885710ac448cedb15351996348844b0c4239ea215ca9b0cca2a8c54f854308561e742668837153a063c49b8f05037a06fc51a88911c6e2a4a747c3bd092a3a3a448c5d50a0a15647598891112623547858a8b06fa3c1a785c33d1df71c2c397442b953e14142a185590cca2a8c3a888370ede2a2c19e870b0856175439788cf11a2223475bc55f03ba3bec23a89a5020a2a5a215c6651546150c54e84cd031e329c2154863813606d2215c7511e222a5c7858a9f0ede2a2c3858837067a14142ac818f126e2a4c2ec8f0f077210ac24e8a9508023adc4758863089a112c076864d039e1e440de81bf09ce28d40da4eb791961cb4361877290a3144c75b442b8ea23c4454b8a9f0ede2a2c3858837067a3c54215476f86fa2142215c7511e222a5c54983b9153e20dc2ec8f130c9a112c43188eb1196215442f872d07ae1b0c035876f0c4218ec54a814d019210aa78ac40119562a52789c75106fe1e52788c669020a1e442788eac9e17063c2968f0586fe0742332ca910cca2a7c384877b031e2a6c3da85430a0a3c14266874d0aba063c784877f11d223ac444855f1e163c3e232893708f611bc54a8a970c76041420481cf08ba10f40de81bf0786366e06d801e898712b42614665953e1c240c78a91106e2a6c2a185050cca2a742ea8ef30e5e0cf45458f0f134a122c1528c0f1b3636541f483df0a2e0fbc27b8c8f0e3e0914301859f1a4d3c3e3a6855d031e3c243bf88e911d622247598f0b994e2a4a779c74d0aba3c2c4654665953e1c24548818f106e150c2828f051de60d0c54184cd153e1414384874d0aba063c784877f11d223ac444855f08ca1992779c7090e9a15747798f0b91d623a43bf8f0909993bce28285430e12157446588890e5e157c0ee84651de62692784c18f1e1119967858517152619942378539152e3c3608281ce9e1711940c78937036a3b7404d85390cc93bce2e585d90d622a4c31d8ef29e130da4783c10303a93c163a6852d0aaa2a542a1855d03ba07440e789a506d204143bf8a9711d211a447588890abd3c0e1dc83d69173234445c4eab8a223aaa780c7430b7a13da77fc79b1dfb1c4439f4efb88fe121423a8a95152638b454b4ef98d8613423e1c00b110e1f0a75bc6f51d6d1346257855309a13bde04d849f02953bd6256815f09891996549846f08f62a5c54a863b081210dc3b785a70d621ab433286069de7145c04d814d029602e40748041007a0fd4778c4f3035d1f9e30487e69ddf224c4384eed91d6218a775c7110f36392c39d8e9713513aae2578eaa9dd312b427f81690d9e15242624e87895e3a1a44fc4af113d3b9e2ec850900e60ee423983d69dcb1e7445ec66b0f2922ee45e88ba9dc7155431d876e947314ec3b78a390c76104a770c7130bc61cea266c1dd13490e9e1d384cc9dbf1e6c3888792903f12bc2a986f5103d3aae3738eaa9d6f12bc2a98eb69dbb063c0e781b5036203e40b68a349db7076c4f34ed9895e3ada76bc72b065b0cb446e4ed5947e1caa764c1771d91) (ReplayFast.packedGroup 6 0x30c00f4f8f8b321dc27c6c11308c53e2e22a84a69f131d2442b4f878cda3dee247845e9ec70e4c29d4f138b723a622fbc221003d17b62f685f70b053b0e10d825a9c5318542c14aa18432097a54fc74b1d852a76426839a953716fc0068226953309046c0467390a61fea337c6730cde160a54bc5a307652a560df810b039d2a4e1e284f691ab28fc393487790ee2352473c59b1c4215e437d483986ae20e447346b98d721bea548c0b901c1224619c872a90db13c41fd445b877a116a266cc87114d10ae54d88910856144c436818f099a06d2315c6350c552a0e200887c8f8f139c3e344cd813213321d8c0410761269629b843c926f169c1da47c38772235a372c5190bf61d0a215ca9d1ec62a4c54d8a990a7a13ec4488f7b02be2a4455086e5153e22fc54a863b0aaa1f0c26285e11116157c243846f134a2a5c7148045076a16742d5842b013209823e1ca9902be22fc54a88910d9e2a0c0b681730f8610aa45fc53d09f611ec1cb88be8f87224449b87c308ca121c23789a5152e02640a6814b01aa040400f47c38aaa18ec29e84fb1122157c444888b1dda178426183951c522a5c1dc84cd013212740a587c3086d1b960af8a93153214f427d8f130d861b9426285e11116157c237847b152e2a5431d85551c5201141da4f138f4e10ac2fd82649523057c54c853d09f63c4c54f86cb098a31f447089a315213e161da85a308793c4e7898890954f1e9c5534f8383ae3e06084810f003d3df62ec8f0a9ef72a6c44881ad099a3dec4484f4f9e9e1dda714c48f1c513a8e03985d91d453dde3d087110e852a7654e89a503ba2a6a54eca9b15323d8c5498a9d1eee2a7c24284fb112224dc7be815f1c7e2a0c215816d02e602640c78c87036a007c27280ff1eff086c0344f7d912206b47bdc09910d93de604c81ac9eef2a6c26688910a32063c7b7842a9eeb1e6c3a88f738e221e427b8c06b03593dbe04c81b48d27113c09086929de313947784f1b8e1a3c6a7b6c5f50b053dae2d58e7e90b70c0c42d83089ed313d40da4f6790ce223a7b2c46911ad3d8e44885170856027c7b0c18f03693d7e1ca86c31ce53d761be81d09eb7219c4788780991b0e5c2a28c8d09853b5676a84c49eb301041d94f578aba0624386887711e61df27aac44b14661df27a9c8c904c13d462498f3c9e9f14d421f40a38076028a7a6c71d06fa1e627a5c7491e8f1c247a34ef58d863bd27a4c7410b960f5a7a3c6530ef93d161bc88ea9e871c6416186c08cbf148c3be44e189c218241eb440f8b06103c32f845a9e8323b479fcc971345322630785850bba189c443889c8c331c243be43d987b2322426044578e9a1c243bf44138c32115c2094efb867e3bea79ec3bd08b93cee3aa8772916706744594e359c6a130279cc1d309ea14e43cc4e3f8a7a1b3c71f4f3786fe3b7a45fc4c30bc2222c2af47c988961a443e488be9e6b0ee47684f33832a007a792c7091e371d243bf47038a6e118a37ec7030ae61bf2075ce0f01d60ac275bc401089939e62c58e0e9c7f157c71a84c49c5f06540ae47c387fe03b4226456f8f8615ba4f3c59d0765268e2a7874b06c61d92475c2190665237e3a8879091b33c943c848d78802112a468c40908b9233e10c832a919300dc01d84ce916b017c27b48b3832e007a332c55b0cc922be36e89a2914f144c78d48a38a323ada412c2f513cd07be2cb81ee8f1f078c3c741e783ce209244bc23d1c7d224e0f28e78908f144c717421183c6084215ec1e705790aee0f382ba857f079c15f42b983ce0ae210ac1e30429084e0f1821284d70794135426783ca099a134c1e504d109b60f2826c87370e341cd439d871a0e721cfc38d073d07b60f081ec889b156c22644c5895a1312260c4ad0981157e2ac855e8eff15743bf477d8aba1df23c1c55d0f05113e2ad844e8897156c22541f183c207c20f5c1e103d520e6423883890ff224c43f4877912621da3f5c8930fd52176449885c8017232400547cf91921f3a425c8d910951fce46c87f2910f2364453487991a221e2442c8d1119d21ee46f887a90c3237c430487d91d621f2419c8eb1065211642288b4910721144514853908a214a3efc8870fbd1f4644387d0906322cc41847e191661f82440c8d7115d1f6e46b87da8adf225c2b745259106149243fc8850a4921f643f852490f7220429244e190f6138243cc87909c121de43e84e08f7b21dc270400b8f7a002a798c5b1042f078c10b4eb38ab23aca743c50f0aa23a1a78ac18f03a11e062ae87809c3b1c2c70e43a78aa60e9a772c5191e29390e28b8ee4990316a472143af871e0eba1dac38f07691b0625986c082bb12d40ae44d5895e1352267c4af099d134e25784d288270e4c20943b1871e0ec21d9c38f07650f161c883c4815b02b46404f2f8326389a76fc7511dbd3a5e38b8e969dc3172c1324aa78e7e0994770870f154d3cb628a85f90e8126a63ac87570cc626a472e8264877f0efc27b4f2b8bf21cea794c5790c053c9e0c48320874f12bc37883a695031c6c5404f258de21b84724462b8c5628da791c4f503613c7e1de84f693cf0bbc17b8d3090db2a6c436842b0a2224dc0ed81dd13ce26940c78c871e3706c40da816f146932ce1f184f691bb12fc60648578da6215a215c42b11ba2a6a649c2a50d2523760ed81dd13ce)) (q (ReplayFast.packedGroup 6 0x1c243a686531ea943360cd837903a9432e29b81ce9f4315147d04fcf84863f3a80ec33d2039370611b90369aff35fc6e04faf8a963eba71fc5051c7d323627e8c8c91471e844514e7d8b3639f284fc195039d41161209042a0170bbc822450787da141a77dc50d1df53d7629e909e8997169c2654e338b72402a208c4111c6503a605e80e883df066c7ae41e183c207ba1d3c50f074d432638d87171d3239243ca456b895e15aa209c46f0772112a062c53b018a104a863c18f036a321c51a50c589620e4428c871109ed3d9e3a68f669b971ba43b84d498f5a0e2269bcd491b960ba41798d369b9736e46f782ed1a8135266e58d4905ca37ba861c57b0aea181c85c8602a1830264302486f89f6151c365886f09891d8e4768c970ec542fe24d90aea17b0e3c2c085750a26133c73981770df51d6e3ad853aa177027c85b4dfd9bfa363c3408dfe8eeb14e43ba5009a012260285cc49f215d42de1c783910a2e0fe285ac0dd216707644844185893a06123f6c7ed0395429e38e90a6a163123c0c2c38f07260612857c38f0722026c28b83f4a15b0e4c1c88ea0a15718f43b850a98a3212c41c88715214f064c27b50a583b62472851c6e90a323bfa850c953072e255a07ec0fd082211727b9c7a11ee5427e27d855e8997132c1da4f6d8bd63db251ec50d147a3bea1dbc0410b460eda84ec6670cc2160a84dca6d14ce1b2c53750998352277a84bc61f0b0540d60299034912f078c44b509580ba0282803c03f200d424e2cf803f040942463e7880ca11f17ec3d9508d8b3e096401c8204a103095c840422580f61f443fc401984e209bc1128019044d20862df8820a117170c11348218d422082844c3ef0149421e1b78380844b15ec112801ea10b16fc113508380ba016414f45f784de17da829c77320a61dda2b2c565057942062df907f80ba089a83ec0b120f7184413546278c1e189a83cc037014941de1b48380a0eb105425050738d0a0aa2838c5031631006600c8582a0df013c82c506d86aa0c3415d506b8626084a834c04f042d419e309826a9f9f162c34285af1f9e07b2832c6850b5e1772831c11501c541860299058a0bf017400f505d822a0a9a82dc1a900ed41662d98214a0af02cc81d50398c2640e282ac6330b05414e31e87b4a0a30f2c4de504f94de0d8c52c504d94d229942348a6294af0c3c52b504b9106201a824c0b3207340e41535041825e4102823c02b03d5411617382eb1a89410e0138e0e9c9f393c3135041816240ea81fc02b1c1d40f61f38e64a077184c15590399cd609aa81bc053206d3a2e1558e8b01a140de2d89035855639d410a50338ac2159c313503180f640be42987d299f702c413542dd85ba33ec1788d2885bb0b7416d8cee9f630dcc7d8502d8d760b2a815c03502763fd2814c6150c8d409e28885530dce39ca719c10b1c6540961f5859d00760ed20aac50308de157a060c1550182007a811c5030a82157a810ca091d0e282a80fc19b06e2075280ec70b0bb21cb27b3c4750ca640743be84db09be157c7b3844aa03b23c447988671ce2112c26c855ea037140c2428862a03300ec2ce83eb076537066e08d7b0d1636fa80bc6170b4a09dc32540e984ea00fc07450158aa6155473f50138b46169c3b850118612403e0ab82cea01b08c411b8d20a0171a5441050099306174c4b450078b4a0812802c98112d211c44b94f9b83ba26da070cf9b0e5d02fe05f8a8b01c11e7e3cf8386a00700f40c150018b761c824fec77b13fe27f27ffc7950f2e1c6c74c4ffd8a7e157a7fdc37711b13fe629f847f0abd3fde0208ff58172038a7f9c0bd01c53fc62518fef8d6211543544fed8086011c267462b8eea18ac3b94feb8a3e112a7f4c52308953f8e7398fe31d113f9e70f87749fcb3a2473981571fc701140bd4fe1843a17227efc3c308b90666279819908ba104400f489f8a1e227a7eec50f07f50e163d28384951700f402084ce91b33f14545462b8ea218ac46c4fdb8b320972545ca8b07fb3f140ea81d303320ff27ecca370f2d3f5e0488085003d082601f82089fab1d2c3b24fd3886a05327e8ce9914831e4c52087949f9f17747e6c8830ff53f2e3a688629f9314d421b4fc78786040422e4fab813a3eaa7e2c1bd032a07427e1c673073538be0de8e2e9f8315547dfc6450ee90be6774816906be0ad417c48a18bba01ec41ac7d1114106de0db883515513ef60de853a9f7711542524fb9806a038a7dbc63d0ee93cce0cc8f329f63040c0e94d119f623442783c3731e0d21de43b872e9f6b19343c84a3b8ab628ea7d9c66b0d5113862ad83b909c13ec60e28dea9f5f1d2c31187668afb15f43254fad8a823b5a414c87f11c90be641482f89f5717f424f83f69daf1b3476b4fa98c7a0a1a1f6c50507d93e9e31e827e93fb1c344fe43ed89fe143451043df87da0f7c27b4fa58b7a16ec27b4b658a7a1312283ca250a0e2d9251fca3f09893e3e2cd8f8e9f471c34431c8630abd08262d2827b04113e861cb84c29f3f21044ca4f9d8e563e6e4cf855e93ff1c2438589fe95e71c243858af29f3302cc13348299dde20a251eca3d15513b5e76b8ec49cd739ac40b4f97813e064c71b4f958de61dc27c9c8ad0c4d218e4318888830b155431d843682ff0614008817e9f231b2c39549a98e221e4c4d487968187) (ReplayFast.packedGroup 6 0x1e628e4c4f3039d469633691a481571e9405551c7831e07528e2c3cf0735340e08a91ab163612245a14cef9a02340c1798cee9dbb3b740de90c69f5b14147d64ee39c963b8a8cfcb0b0ca62c12658c7a719613dfe0468f7ea03b142480e48bd86ea22f25b2c4fb16c9427e27d919e9f4313f47d04ba982762ea273ec69b1cf93d8e0de909e94733d8c51c469388f21a4a05fc4af017d3a8e2848ea2833306540cc49a98f4226a21ecc4fd07b10f5623383d4a2371c443d1911a81570dd445e866b01561d643568637146d102e205861ea38718fc24c843ca3830cdc57151bf8cd63dca8dec65314c946ee1c9838f087d46e63a48766a36f12d425982caa32319dc8d24efd8f423bf21e1c409078546168c89185163946462429190917b1e9445e4e8d8a223a327afcf5f13da0ce44fa51318ea23d348968675226146d62d281f30c95450e04f9142a1d3125487445f18be246d242dc85b04c146d62f28582a36710340634f6389623d8a7bdc6691ef546c63fa903e962f26f423b8b16a35746ac4de848b163946be243846f138146b60448ec8a357121c24289c6a35315044ca472b8e121caa8d3c9cb10a2270a8d2c1070922468e204845ea34319143bb48919c3a22444f6519f8a7a13028cec4b509660b3a8cdc21b21b94666204848f0879465e24c86aa9ef710247bd43ad875a133a7c3c4091f0d465603983d688b71024246845a9d4310242478ea0a2eb0ef48ba4a318aaa28c28c2c48523094446888842a91ab235426251938d9e13fc44888cd0bc23ba28c8c475162d3d6e326829e91af194c7ad88d6947f141429e86cf147e44ea8c7c47f21d946362ea8f0aa31706340b681aea313059426251118c8a03748884f118ea23c4274bcfe51d2d135674484d50a1e3992864d0c90f25461e242847f162946162378b369cff168c73f5183a306277c1a189eca3070d141a38a48899701ac1eb4045808a132a7b4c4e71ed146061558e75042145fe422880691d31c24474517d8a2e05d4024517b82ce15ba8bcc49b029145de0fe827ca1b308d4837421f843e4362767c6f51d9d3b8e3ce87511dc545d6083866d1d5945ce1e9860b8c163ad28b8c82f06913c861a18f20a2df0184113516d956a29247be8aaaa2d71b3444847e783561f9c781516980d63c0a43bc50d067e1c2c43b51678c9a1f0a468c49111a14596871827ca2c7174c2ec8a6aa2c3076c500515f88f62c62657cf25195e3af207dc149029a03ec8aec059003d456e28b849b07f53e4627f8f909efb14247be5159804e07c27c2cf850871455e04a817303592a2e21883b086f71c741bd8eca919312740a443a9813a0532024c3a911922a2c7f680488f87119c3e1515584321c741bd83329d7b151c75e51538a12174c1dc84ad10ed1ae637e8df487571bf429a852b0d720eac2d084369f3b14147ce51518cd63d328a7c45109ed453624f86b08e63174c28488850e62137c75a513b868644ea8a5c5d50ba629828a4cad7067a29828a3c9ad067226ca8a2cadf06722afa8a1c1871c710efe38f83bea1fb09d487e51418f6e31aa788c79d1e2144fe0c9809f1c7144f637986e30b052a065408600a26f399489b83b2a2771754394486988da21a289cc5d31df51abe1c886aea26f168c13f4f5f868a0cfc5554731910a3c5c3988f5f07a544d638e837b015544ce26e887aa2631ddc7a18e1ea25f1b2c3b247078e0e15ba896c6f30dc6397a765c7931d961e62715c4951c5544ae3a8879d1f6d44a62008eed10fa137446b5127807e43ea54fcdbb05e234e216ec2dd1a62367c1708d00907320e454f46fb8aea160437d51258b8a089a891c5750af6180a2bbc5710aed1c862bd85810e4243923adc5810afe0e4c3ad51218aea15ec3004ed589fe3b5288fc4630d3e117288ec36908ad446e1ba80aa86570ccc195871905993dae0238f6aa02721e429243afa0260eba88cc043040d0d76159826306b9445e1f783e8a22b07cc1845011a0220c12889c157059915f638f87191c3d14762b9857c885b0214761442988521474216510d83e609f252ad10d068e0cfc52a511183e60a1a4f3c3e513cd3af627f8ebca21f169410345778aee191a886c9e3067a27da1e0c3c1011a0fe2885c0750355442602c80a08ec71d243b150eb8e1643aa883c1a51a1144162d380411cfd440e38e87968ec71d8c792510187820fea87fc4691ff90406080814aa1fb02f407243878f4a0e1a87dc5a9040d0f0e1e18462a1f319b4083845ea1ef0ef42b550f58a6e1172395c3430e5543ce282853f0d9e38d2878c1fd050d43be31785828bef0a8c2fb82a0a1db11a459b50eb8e122be2874c3bd01f922463858890a1cf01740524e3588f60e5c71a855e9f6b23240d74dad865a1ca26bac7051f69179e2f385f31d312b96385870915c935b66b686cd0d962aea6b6cac30d9e2cfa1a8c3511aea36b41a98dce86a30d446b8834f1ad90d461aa83511b4d43961c884b109ed438e06980d9003d438627184ef035d05760c6815ca1bf138c27781b09e47139c79150dd832201a27bfc3c11efd436e27684b3059a0cc286cc3c100d1430e04d90c3216d2ea602c8035014902065d484f680ff01fc00080808e531ca426d8730a1af064c7b750d586f61c740c988eaa1a70c2418186bb059d43463a8837f0f253cf624a8f3ca19f)))) (q (q (q (ReplayFast.packedGroup 6 0x11c43298fe90c313e1e0898f869afb08b46be465f8dc6197a76ac54902ca3b528e8c537086d0dee1be819b03a214e41bd51c7a45a1d028e2c17709a546261bf91338206471a7dec7490e1211ac2008f4b0ca63ef47aa50cf8ca6433c30c482990523eba881c8db1f5d39ee0c78e7aa19f433c7ded13311d93d160cd87151e89399e1be91029ab3399c8e84d3383ba13e268cc4b51f791ee63dc833091af1aec46b47e3832206d23a9c7531af635641158d328ea71d4c69182331a311d4e116823f1aa114763a987e30a392a9e2a985110dce2a9a17cc6cf06720be2875c0292389356e32e861e9a9b356c1218d4ca097275c6424fb7893610f2789c71119f23c4c3c943d5872e0f52646c07502ca3232315c5530ea218aa7cdc6dd1c913d962cc86950c91279e21889e69e8716747ac4e458b6217748258e449dd7220432b4ee58326291a34bc0310d2d3b1e0a891e89d7b013c2d8823d042d3a2601d8a969aeb1b0c7f24bd39f0238f2339c67303c12be63d58fb695ef07bc29c8f4c95eb040c8664af19e6613da577c7150a323b9422c873e95db1c74199444f877211cc2274aeb8a323baa573cbfd17f60c3c5e94adf97fe1d84606465f8ea63d0a209c65f082527ee2ac8f651aea21e20d9c1b313f6076c57841798a924622024c17900912b4e3778e8c90d315340668868955b3b4c74449b78a323b720d9c1b315e1251e76381ca83672ab457c89470a862b7c0ee89b7031e073c0ea8ad3037a0da43a68ae715ea1414875886308ca3c1204ac09503652b9e28c90c695bf040c7cd4aad928e063c56f83770f3e3a7c0e881d515a62bdc5788af50a5a153c2828aad11ca39c4777855f03ba26dc7fd81051f6a2bb4577815508d23af4573923115d548d67d28604a3f3063c64391f914692ab62a789a31d8a1b0c3658aad1a8a2bba919c6dd0dd6397a917c5151e3d0e9629b852d09360e94917523182be390c44f89fb02ca2bba917c0db08713d3e2aa86451e9d3fde2188ff69b7716a46dd522d89ee0f8c0da51c58b124712901c5b30c26480a705ce831cb639142b3878e9bf7085482585da996b32d470583cf1bf548ae2cc8646a45315441d08436a44b0dfc08987990a6a14e423184f303ad423e3678ed491f323e48478740a26b1e9489a51e3813e38da8acc18d02da38ea86ec27d08553e5686289649927175464940bb8176038a70dc353183d34a60c781ce98df26fc1528b2a8233047c08c8c6e99df064445a4cb79ada2d4459e86d3158116562ca915898eb31d40948cb6900318143018715100131ce6398e1b1bbe19f46f04c739bc637a43448dec90831b2c4d188411d7922e604f88b8953f06fc0e749d7848a08e468b482599de209454f42f385e634a216fc2df1a590b8e17182d905da34aa171cd3105c6367a31ac6351f29275626f877c93a31c248f2485b812a216a4e7c0890436437415185c11b8d216e0b981f910b5270e7098f2f006e060a4ddc7010e8126d66398fae89f313e44ea498d86e60e0a27cc9c3070213e44eb83771385241e1bb818f1e2a478c0ea44f9937648944da870d06d61d344e189070a86076c4c68373031e3c540ea80c1022613e428b89d110c611bc4e7522786e60e02912d087138526c64d88ffca3bf477c0ea52238bb211bc0705221860e057c0e580c90505487e1bb83808f531ea41c443578e960d8c0dd8356a43b044c0eb51e78c7a1e9c6e54fada3ce471a41cc70b1f590d863a582b506c220e290dc77304ca1cfc2dd8754a43306440458e368c6f18dc2c1521781ae037c00f521588d23ff45418888a12f0aa440c8e5720c1210e421878e99f31c443cb4cf7896212cc2978531212d333620f83cd07353326308826c998f16fc0864cc18c7e10ea086c10d044e019427b4cbf87d647d2007c015001e029265eccbd198e070c0e28cc90456333265eccbf197a071c6784cbf997e071c67c822b19ed32fe660822b197d331e0e181c5198d484e00a800f014148463408626a41f19fc313520d82a205aa905c59505ee00bc0f852098b1607c28f4c30f23d1481e11681f0a40b201c4099203842a001413552019fee40ac1fa51cb8336472c8ffc53903ad47d62ce860694fb145c357801f01160fd24f2ca7d23ea076c4f251f5a3ea29b48fec18f1e0d1e7e1bb879ea3f7063c0da90c723f304fc8fbc1bd039d47d64ce81dd14f947ce08990cca3e328440ee898aa3df26b40ee8abc85c347bc17582e11b4547be68282d519fd47b665283cf1bb938462d38f5891af0bfc708487388d6235a3f6c7ed10e5038628280e08203125408051eb9d02081c2cf83f8a3d33a0c3bc90690ad20af2100d10f050608028f3c0c103a1479628285d31d66267c3934e9f831e1e8c3888e9ea3c73a7c8f0c4e70181477e28c80c1836a06c402c80370181477601c91198b3e081a835c4b5095e060a7dac51302ea3ed2782c18f1e093b663a8879d0edd36ee18091189b530134011811700f5212e2c488970736212c3ff4d458a263b62024c50f009134e6119906a9a5b34e46968da905ca368269ccd391a8a0b546dd4d3985a60b6c69c51db9b720c3c6d351d98cd21d447b951d7848640fa8eac0af01a1474e02982149a6b017412980a69a3f347c69a82371a2947462e28a92a39f1c341904a838ab614fc54151cd895e12cc38051cb8e3a) (ReplayFast.packedGroup 6 0x242423c8c93117224ca009c57f030a26041e9818709a60e3c2bd89250a1a06e41c2879f0cf2261c3a687090ca63d1c47688ef0bc20684009897d02f21b0c49c90b51e9d068678b88850a1a134c2ad9121201240144b48c611e061cbc1dc81a110f10e1626983d3030a06e44928187130a1d2c1b1897112fa15448598985071e0e4c2bf8575070a10dc21c80dd0c910e162a78465093644848048969070a0e1e06e8938870b14341c78393087e18843b388e511c221744428f031df601ac03a8945154224ca0dcc1bb0afe26042ba896d080211ac2a681b9130e1e7c4c2864706c6188c61f88288373156c3a690ce830b0f4c26981b9030a24940ec8909089a25b44c9898506c61d2c2a68401124a076448481bb0ab60e1c1c289871e4a23b443d8373186911361c78942870f0da42268387130d11361b58af5128906160dc83d309a61d6c22681850a8614140ed891f0f3e11a4496874d0e12218c1b58af5122911360dd850503b624ac3a583630f56247c200846921fe485444484dd1dda32b422680ed203e24546238aa90f4a24b23d5c38f127a244a3adc1b903ba076c47b40138a1e154c1c78013003a133c0bd8e72837306e4390d1fd07a5155e3a6836b10c506e61e9818703720e140c789870eb62514390836b0a2625f4546855713091d6e84383d2837307740dc83d3030e240c1c28911132624ec48784f920ee2a322abc7ab12ed14961bb8f148373134c1e9894d131a1eac3d28899096e10542ab854509fe12b4200855b09621d6c0dc887f0a4a48544728c7d13b626124a6c3d3030e25d428989770f561e9485e852d129925de4c683d292eb34cc4be494d9c6225324b9c97f0d9626224b3c517214d21de0c4887682f71bd40bd48298e96156c2008828929b063c3904943927224f624e80dd198124ee2a890bc908f144c7b04619893218fc91443d3928625741e9818709a6186442385431275211e2378846927725844b287090e9a1414431836b12cd18660c389610a0a0f4c49884d30c32257c23a85430abe2234442918d12cd186630c884792a2430c85246199262258423785d91db6258c2a090231116223464b88851e2e3b147be8f1d1276250403a891d1d82268c365895687a7061c4b084d3127a24044a6891d12ba0f4c1c78fab12a211bc28288471112186465689651552259e57a8940908f150c2af4619831e02644458c970c323b6c4b146198a823b144d1893b0d96211c4ab43d387a6134c0c3893d1202253448e895d12be11d44b9896712c50f4e2698187127a24044a6891d07a615fc4b0895f12ba141404c838f0af6259433c86190ca6448465a895092e7063c4b08505013215042af888b192e3b1449d842b23c607cc890826092cf134c0c3893d1202253448e83d301323d8427390d087a725744af847512c2259c28280990f6e3d84289851712ae25447ae83b9111622342f08f1707a642847749111127525c60b288408c33134c0c3867b12ba11d42bf89610af6259433c87b50e9a194c30c8e0711e6126c7388ffd12a525be1be91ca925f1d9464b892e92cf172c2e990bb12a11a4e23c85090ba60ee4349495589f638d20c3c187244e42944ae494d83b625720c3d227030d0bce696894d05e60b8a4a6cd2d05d20b8a0c3c1871287240449ec1dd12b90e063d18cf8830f134c0c3838109a60dcc0c349218a323d82482c3631f5d14f623a896f131222640dd836315063ebc26b89b0830f0e3c4ae890512c6409c4ab84ad09f614f44908951215e026c85f90b908ca42dc4a9895f0bfe10044988f671eba3e544b28889111a061c0c98edf0ea2428c3cd882b1dda27ec4a083691276137c91c4921871e24144b19027124232b428c90e5031e25045548f9492432574237895711123d72482c95d1242254c85f89510a0611bc482492192ba06ec1b189210e96257426b85031506254446d90b91f5e257a490c469120b15043a5851921ca063c4a08f9506d63e8a44cc74d0e96262237dc7110f4239a2269c955120a25e42698977210e250c38586fb127a25349238921031e22644b884ff0d9621044d1815f11ca23840d88e711dde22144b985171eba427c39383cb12cd24164b991c512e214f43cf897b129a1d34843894303ba24144c9924512e9471637d893d10a2490a6d0c51323891bee4a68581003a0b4416689730df6250c0cd81dd1e0e241237dc2d109a625dc19c82b5249225e437d86cd1b4149263cf81b712f5477612c91dca48f076c4b947ad89f6215a269c4d3120a07744b944d3929a134c4b885490f5225e43a583890f5a1e8c4ba897b12e6491457a8942a48b076c386836b1242406c0c78ca712cd134e1c78511248a1bbc269897302ee490a922c511248a250c872c71521c949164a6893d248a06dc74f897aa48b490c4b950e583364392921c1db12413c762818f1ca483036c3bac0930299196e29687748cb319642b3865aa47f07744e6523d8aa639ca877c63921dd211642288128b2b0bb42ca523b8862038a91cc2b5066a0c7a349c6931e053d066458d01824631da546cf250d963d0244cc1771d7d078e0bb8a8c834b078c2d988988347068c68081a918f5068e0d281a3192948de6d5830f1b7948c601c80a69aab08fc6aa522d948a0d5a6b5cdaf1b920c3c6b54cc3838e071466151e9839e14dc7474fe98772)) (q (ReplayFast.packedGroup 6 0x8145f78be90b3e2fcc3a083f90e4a094441849458d4a191a4a1c5b123a524fe0e28bea927700ec73f49398b1608c42d885dc925304d403d49258b7224ea003c00717d1212e257892880570f3c4254007800e2f445f2823f124a00ac3f9881712720a9a49dc4b309621664714493997ca1eac5d18135025e2dcc48b8b8a8f57045408d8121024e2e2c5b98bf1006a017412b908880572f9411f87ab03d607b4015859117e924965f2823f0f5607a45f9858b03da1fcc40b892517ea09fc3458837056209840918ba3122e24ca492cbe5047e1eac5f9858b03da1fcc40b892516e624cc48b8ba302460a9a499cbeb038e2e2a015c4af006600ac5f783b7171524965f98be5047e07a4257806b04c220dc492827d079e0edc5f7492d97f213b42718bf30e8224ae39289e492530f1c1e783d117de2a2c5f84925804e1eac11f81eb0ff21f440038bd11f9e247c5fb82991745247e026812100f520c61e78a7490072fcc27684e317f21d043928a4e8f5712cc16882eb05aa2edc8898be6842f00f483540078416001c16887ab1249001e003830f17ce12cc185891e800f085c3f88e83000e08b410982110b66014c5fb829b17450d2601b906a842f08b40f6822d095e0d22003c22d041612bc27684ef0666249400387ff0fe6085c1a4c5970b222fbc5fa83b7208e2e2a10bc007100620c43ff87f309da13bc1058333124a2fb4189822d095e12d49038021005e2edc1a4819f02f9001e27684ef04160ccc4928bed062608b425780070ef21fc44948f31042e2fcc2b092070066009c5f7902516e524a611684af0002013c903920916e6165c5f9902517dd249e0298210924b0b4416a91b717cd001e5f68313045a084c5f68313045a15a44928be7057a001c108492589da13bc10583332339247e25a82ce922f00d425884b50172457248acbbf034e2dea489cbb9034e2dd2488c5b320c245fc32b490f884a313a412c42318a50bce27e8a4285db145c04f8ca885c72094487900b19e20bb468542df85be0b8c69642df85be0bca487c82520160b941748cf2921b084473688929217184c8378e6d04d504b6011812d00f524263da87b30e6e1dda481c15702f923ee50881d9138921e60af88be815721e4055484b8052212a332c0330cc923de24d924091eb1d646ad48f18112466a471c8671dc523562c78ccc90730ce441c4101810e040229fc53f12a91eae25a87aa8efb165c3be4595848a165245cc6151ec9226609e8ff68d2f164c34b421f807234d20cec19d043d21fe13d900690f342b40094867a162004a3f3c50b0fcd1ef627f88d48f5713bc86d421f811a087a3bec033073d113e3be8a33089d0dbe1b790808eb7387c2be872f84460cca390c03515211c1e30880b110921cf472d88ab04da0d8c31446658b2e3f0c0f0464f80820edc21a8fdd152d19262c88e0e8aff02cc83d453d83b214f22bdc4f903ba288229ec1db13b10eb62a883ac89bb14f426e8d1f046608ec692453d8a7a353411f82471aa514f668a8d13049a346a26ec22b046235f2269c4ef039d13062c89042889b145c224c097035d11161158123054e20643fa8e571c1e15848e9441382060a8a203c2a91cea084a1e9c5731e510e66309835304d10e2e33b9224830f1c2c0c488748027061c009894e870f026c71c41b98e1a06e20c3c1870026077447d41878026061c0ed89168373194c2094187802647f44a541858bae3c0a009c18700260f4c4c181db125207748fe890c8027134c1e980130a0a150c0c284750abe222465681b9070e0e2c0ed879f12590e2e1c380130a86134c282818508ea157c4458c9707160e644d186cb03b6248a1c5c4d3002606141c385430a0a11d42af888b192e0e2c1cc83631f5e076c48f438b88ea0e2c1ccc1db12550e2e2a885430a0a157c4458c970e960d8c0ed81dd0ece244c47b862101ba46ea1c3c4d3002606142a1850508ea157c4448cad0372222c64b8187070e0e2c4c4853d134624ec4b9438ba43e0f4a1c3c3d30f3e134c00981850a86141423a855f111232b40dc872103ba24421c2c517071e0e441f983f5013e448a0dcc74d1e8d06160c283d3002606e40c781dd1e0e242a0dcc1db124d06861bb81798336059e576806d95ee0a640ea4013830a0f4c0c384d30ab626040dd8013034226143a5854f06c606e44c381790ca2193c1ba838512fa12b427f86cb1082268c0af816102ce236c47288e1192e21f442e8eef110a101c2228449098201b44a2870b154624bc3de893322864022036c4ff11ea0e2c2588391214e435428b8933201225a47818727073201b43834385a17a14b478a4179834226141b1854f0e96004c0dd81851302061c269855b02f225f449d896d08d644a48814179834226141b1854f002606ec0c28981030e134c25684ff0d96210441489a302be25b447288e310ba22ec0bc9009200a25a47b88f02837326142ad8f4b1f7a23b44b68c9712761d94365897c8343004c0c2898107a6134c1c7879f130e06843a686531e8e25f447788f10a2621442a988851e2e219c45d8e73127e1b0c0db913b128a24cc86b89090d263e5c4b441a18a9212b400981bb0afe06144c0818709a6156c1c7857b0cf2261c3a686531e8e23b4478887b10ce22ec200896d0aaa05e48909009200a25a46ff83b9094e0e1c3324179a17e) (ReplayFast.packedGroup 6 0x26843b84199820a2a0c24b819916e7052c01a8148961f294c19b89de95f319a4082849708be3ab429b91c88333041400f819921963f1a57bd18315812bb638580e092f32bb4169897895db36ac1738cfe95ab004c0828a829143013c2d888a095070e4c5414ad184aa16fc8b74ac99c16205254ccac9153242045688d8104563572568c22d1aa92b2669d8d27049608cc64190811a392a6654c8c99047e323a54cc24515312b1e0788aa18fbe206a547c5610ac6195a179c54505e52a3654286ac95070e445418012950b19b4009909c9507125c22e400d802e00340c147ed82d215243f68ee894ff121407048cf9f020ff2195c193119e0864195833302ae3c8a3a3ce8320dd0b86170874719e929d67d2860694af14647484a4f8e164792525c59f0c05290e71b83e8946714e42968fbe945736ec8ee8264945315548d04a218e2207bc3c949b595520d8c4da4a07831e477c78a4a038a6e14b406d8491020a10e401d814493f71b2c29f49e99c9627a24f9c79d215527c66ac833093d70b5416c8d4a920705fc481830493d3145438887a11e55276e0cd83791f0527667b68264936347c40ed88fa93570bf487d46278cfa189a4d1c58f005a0e6a4c8c67d191126364ef8a53067e29b22e3c0770b8e41ba4c4c58b0492383a4c3c1db00ed1b062aa843c858b0b1436049858a2213da4c0c0131fa219e2283c1210afe39ac15543ed8a0e0fb427d850114511d663ab87591cbe3f620f7d21f03dd1e1636687848f5b374c3d68daa92fb1d5c3ac8e491fb125de01980ea8f5b0d546b947859b5a268a3a3cd3b05ae34ba29ec47f13623eba0f7c97d0a7a14e43a381ef13e91d1e29e85390e8d1d963118b428e8f076c0f78adc8a7b1d944c2875706160b244c087110a7a0d8c3ac85390e8e14ac4bb87850f0e261c15a836303b61eb448e8a0f03a2144427981951fc61cdc3758d9f0b060cd42e4821d13bd25de3ab830b059214f43b2836312ee26124c3c90f142126064be8981130b27b40ed8abc930326144be87570a720b241858980930b25f429e876506c614e44c082b5121e367c19c8a14930705a40b18a0e930307bc4fa81db15b925f629c897c8ecb1d944c08e51160526060ed89811ca21d924c0c539140225f61bf8f148ecb14f42a785390e8e25f45838aaf0d9a0d943b288e1110a2c0c282916b03de2b3a4bec5390a4a25f429e85390a4a26041b2854f0a721d1c58786cd0eca23844428a051c3a07bc56849819302260c0ed8a0693070d942a785390e8e1b340ed85050eca238444281ef22d627ca4c0c5390a49243e19b890e92ff1e947d9453d86fe25cc29e459d8b3a166c739453d930225fc3a8853d16120d7c3a88b090eae14e40f782c915c64704487453d930214e47d887510a7926063a88539142e28ac7d881dd132125fe3a8853912fe3c544f881db159925fe3a88377158525f64f581db156525ee02985b11bf525e616b8d0c92ef0ad46d54451946a06ba1e2c4510789251e2a781bb128e268a4bac1db140525ce29c8f1492e3010c88c496d8b4a3f6a487c2b51b3d2096412890f18b1255627684ef065d253e08d82aa929b31040e48bc69287046c81a44d38a66134a49fcbc718ce12fc62949338ec2318a496c52f095e149c7b58e6107ca10f2413c23712851f663ec8826909708cc1268bde904b108441244b1838e12c23eac8f1003d1eae119830f042716cc10944b183862efa1b7c24d20e50d3e3ea80d0859b1d845bd4205852e0cba0c0c4b3096a0b32003c007179a12bc25a84ef09c624cc01f893f0f5624cc1028007179a060449f8be903e62fac5f285270a620c0413d877717f22fd43b084b105f6253c1a7836f17e609344964205800e2f3449f8933007e12bc25a84ef09c608143d5c1b502f908161028007179a060449f908d04a6212a102c007179a060449f8be90602253410244b197ca12c425a8a6f049a08cc1258bf317a22dcc02e891721c62e8c3d589ca927f24fc5db494f97ce2fa45f284ed09de2f44198823314ad0d3e5f38be909da13bc5f6832f061a0d3c56a494d97ca001c5e6908d106e09345f9484b97e62f445f48007179a13b427784e306020bec5fc874117ce0cc4392830f151d200e86c82351d39101e119830f14a50d2627784e30369060625984b5059a0d242038b8b000e2f3427684ef066206045b9803904a60802203cbe717d6001c5e684ed09de00fc2038be906620b4c40182552231200e0038bcd007e212c4014349896612d41668be717d6253c25984b5059a2f9c1a48b8b17d2101c5b98007179a00fc5f2824b129a44644aa494d97d62f942038b73000e2f34425825517a20c3c09a894c90972dcc5f28007179a08245fa85310a4e2fcc345884b12d22ad45638a8515f207dc8e68ac90ec22fe24b4c4af09d6138c1fc83fb08623daa203cbe517d6001c5e6820917ea00fc8ee8bf30d16253c5f4824d1006094c5e885b1061e101a401cbe517e609340038bcd21f6200a1a4c18116e62fac1a48968830301ac5f58007179a06044b4c1c9176d060625784b509de138c02181b5030125565f9806b000e2f3427584e31d022fbc1fc83cf1495253e1698be8929b001c5e684af096a13bc27182d314fe26ac0fa8f6f030227a40d38bb690630f1c7304205800e2f340218bf916e613ac27684e31caa))) (q (q (ReplayFast.packedGroup 6 0x2c0c0db8add12ba2d1c3d88b450d9a1ae4516c379031e3ae47da8370940b03344d649f9945a27e45e68a04989f2d2461fc1b7160530d62a78c7897f3004c8984bf783e609725fac1ef22a12fc63538db491d7063c1bc88eb09ce02545db8bef17e12fce4428f7c976f05b41608e2e8fab39ec0de8103031e321c5db915709ca1f525f8d1ad17a52fbe0b9837097db3c542968fb486ef0ddc89e4beb8c7e465a423c84710ed039e10a917f0ca902fe0738551017d2a5e54b828697d30a641994be78c5a10da5f2c54902d2423a5abc0412475195e2d98656948315d478746278b0a189a0bcc37d02f1279e16b8a408aeb0e442ba4989804e26224d1c42513451c8609d872091ab00a446a46698b16475a1d6c5130759198e02089e68cbb198c32e86690026160a53ecf750cba198c8ec80131341061e2868186948308e4763451d8a3a1dc24c8c5af132120ae68381c319a1103e2788719081d16762ce86008f731c741c547a19ab21ee21b8c19306f20dc23c1c63b09321034914445388a613da206c40d113e0e8424c816f14f911460c78c8708a11606386874d105620cc656832106b21e843c145758aea16045ab48f99d321e62315c79d0c5522de0c784cc8f270e441c987928eb31d6452047c991f243323d0c20b04c63d6a375c1ef237d17be38887a112d63bf47cd85110dd617bc39d43ad82ea0eb2291c6910f9222dc2918ea497a327f47a64ae9831e1c541bc8ae906652f360db89ee955b14443778aac91f305bc0ba8f8083331c5428888f881fb03f40cc4b67a152229a5b0c45d00252d7e28886e71dfd2d768fb819896b714b429c905294ab29541824b598e261c3c8774b57950a0e4c7c680129527063c54a897f1526007a5aac5df106a01fa3a1c18f0a32431c3a181bd1e192c9e0af8e3a961b270c0de873e95d308845e94acb8322020c0da4aa59e6647da54cc5551d092a4e4f18cee94ef2a7c00f4a559dea0c0a4f8d1fb1e1d1d0e0c785190e2a132c70989c3118e12d40ab89f08e7f0de470a44598e7e11643a14a278fbe03ba262cf9f0989119e1dc84671dda3ada0b3c19306fa059a512c64320a902560b9809494470dfc5108fc50026233a510c37f0716044c45ec4f503a91e5e38e837d0f2e22f43cc47958f2e1e5427a91fe943f0dfc150400f806a003c0714a1d84fe2e8c1414a1b802e06345494a0784fe449c1414a0387be35624fec6770026397a4fbcc3b187a1a24620431b9b3e355c18d8db093c714cc0e749d989d207524c9c7110dda1b7c72f87990546087474c48d1820a23424bfca950222007a4bec6390be61ac243bc877244e2cea43bd22710ee2cf2491c0ff00d122f63a887b690ef489c59c80ab10ee2d042828ff9111232b40d08d33226644745804877a44e2ce40d091891a6521c62ad870b067e174c2388eb50772232c43b8eed1fd5068691381a10f4b489c59c47a38a1a01c479a432f8e320cba3a7cff304fd19d691688ec8ce3125c87c463783e610b48b245358a5214d43b9457b87fe1b022b7c97d2191148608981d4889f194c22742ef9b7a34344bc82ef1c9a37d2055c9d90155132e85489b686ef09c420543719f8a3e040ea428181be07f47d440ab86e210ac140863706e202ac0608b3b06ee34ca1ddc5210e9e15bc0c583bb10e90dde56d918912ae063c2a1837716821d340db870d1576406c58c81dd09f203746438e430136126c0b9816d10e20512140c37108560304055863f03ba0a0427c43818c7e0a060c7849d127a03746538281029a052481282930d550dde1b58b4086eb06f4501801e86e7132c0d643719a6647f405542819cc20a0206dc09b218102ae0ed8a0f0c6e030405581db13b234cc511892306e6150c8c88a1f08ea0dd41f68a250abe3fec0818371111a036c50d8f170286174c8b4437592460dd43d18381144219c433a83771cba26044f182650b3e2a621b9c1db1446289c2a1837313ee2bd42bd43738e9a248c1b5870d2036286c2bd837186e60dc2055c5430182264c0ed87a506ea19ac3cb84f11d42004c38d8705117a1d5c88d9135144a02ac316846512fe172c2f38a5501c1264e4ec8d490c6e264c50381db07da150c49189f7144e27f41b581dd06e6218c27c846511b2040c5b94a078e9a1d2c5b34975820a3dea31bc63712e9276657a8d3292d707bc7b946378c6e2c02483c49d1e1d18de8fe8d3289bb2a6426e462d8c5a18da47bc0df21e11e7e2cf85a90e811e4e23180128c17037c8bb45258e221e6206ac0d51b350dde3d1871107021e4c33a86710eae27621b8c8f711b106860ed8a0e81832c9c5ac8d3301822bd457440c181822d840d08b5d0e122d642828543179a28740c78b0d0e9a25ac1b581dd10c613e42328ca716aa11bc782810516ad06865e68a1d161a03045b08b5912d61464503837115d206dc5658edd1a6503065938b590c162c343cf8b5f06c62d645e88b5d03422ba441c8acb0e161d2c2a0837712d6063c29289070a7207543d280c116b6139c28b879916aa0a4c2e984851d660384445833d192e29dc3b39157154a18841418ffb0175276672e89d897a32d645938e9f0c152f360ed8b58976f02647b0460b83b628720c2c471068e182c0c2477d9fda3d4a28fcf550a3e3d5a0c2c50b00ea0612339c6730ef92e8e01f911897172abc1b18ac29507) (ReplayFast.packedGroup 6 0x47b2096cd8d1be2366c41b812d194a36b42dc869d197e37946ee841f07ae33ac6fd8d2f156224f404d8a7903b627826fdc8371be2351c1438cf3078e2ea26d6cd8d106e19ec3568df307de425c6758875175200e4143412d906e19ec0278d131be61a746f281370562206440a87f50f9e396c2608d471a5e0f1c096807b19aa000c13a907b1ae5366e42a8d8c9b0300e487d4d7d805222826afc38914d52ac61c48ab09abb08dc1198db69ab707744e34d5983ba272a6abc52d23a135560278d1e878700e441a83ef094e029443a83c29aa708e46dc4d499d021bd47b54d2b930627b24d2c52d134933f60c781d6992b0c341aa8ace956329a44ebc1dd132d24562cf8ab0845f2454612422d845a412c6ab422d845a08bc4eb8d30845b31fc1168c9499e318449024c9f9a92354c6db822d1a7d326e64f8dd707a2326a64fc3cb079a327a16bc2d51a560b5c67842d585aa0bac67e4d53a01a3522124c2491a7e31fc1288d30849309241228247193d35368c18341142909266db82491929352e2d8858b0bb63f3481f4985895e26126a4cd631a2e091c6ab4d3585221d62699c67700260a4478949af8b3e26ba697c5b90b3e181a696c0392129349e459833081cf16cc0734d2589da14c43c84d1f804601ea63bc4b1172531c665d8c71023631da65dc121025632ea054c0a5015214646774d1d9cae416268dcc45187212fc5df4d159cb6480a689ce7721b1342e6858c9f049636da685c24f049a3252680c1351a01318609c8de09153318445288a91d061fd40f086491abe000482c4cff8fe6205c67cc1230555329e2d785b31ac5266e091899a9933164472784c098c316449084a8d8f9e416a528c13501d504b61e3884d0f9e268c0968ddd07ca3792526c3130421264608d8dc0862f37c46f58415062e2642246c5a915090c5e0a085851b1a1a2c20a848d1ad208dc2d886651ae609d41488316891b00e402e825321160a6405280a10326123414b80131c7926466f88deb1b1a37cc4c88d69046e1a2c52886269323050401c8df11b1a017412980a5078e31844c8487580b2326242ac2331b7920d61f788348e33017449b85bf2102029405083e307e2064c27b88010e322a32339cd730ccb18447c9920487af1a34093903505562934819431d8456164490788a511523a0c3fa90590002192205acd47006637c46c68591188e312c2e589371ad208ac32486650ce61fc43fd84fd1d06396c45692111be60c746b9907b00ae001405a8dbc863b11940358c4718960a4c675805323a6015c10885b507ae215443a831d19130a446e9493780ba095c67a4893852e26021cfc29319d50c6690890d90c4e163c2c68d691bd637746fa85bf04aa011c1f291f521f61bbc49b4317870610aa05ac6110b1e1fc43fc87fb1d06396c39e88ad042241ec449839f0c520c6418b80b5016e151c3a590128f5b10c46ee80290b1e00fc20a9211114a22a47418e5b109a43641cd90eb1ad20f1c6f585bf04aa167c5d190930c0a035c13a848f1ae6004c2bf8ceb112601845688295003e0b043d64c6f81ee3432513ce5b20cd21162128ddd07ca399241ac69d1905204608a813d19d601342bf80b30caf289c40845b7994a37748f680290b12247c41a9064894708a401a814121fa35cc637861102820fbc67a84a909462ea402e867b0d3a110c6758d691be615fc422865681cb363401a8df1028243f46b985b7078e0fbc0728deb19d61a2c0598123194d16de0a08df10952128c2218c8919d616dc33686a88b6f19ec12c8cf50d3a01742db8df299eb00d40a0908899e7107c3324cd19b7a0e240d48a1298fb399463e8ddd005240c446a40e59be237ac2c28d8d0d1600fc05c813d01ca09d46b98611199a35a414c8df30d5241942d784a51136110c7754ccd8b6217744419204998304f47f884a8996b00fc254867b0a0e43f46b94ca982420aaa653c2ab103220541a58e5b04d6158c2b385dc993304fc0524c8f847e36f2644c03900b23fbc12c80a4990716e412c8ef298f337946f886b1083e31e22d1c5a31eb131f61e883cd1bd631e67a18ddc98df37ac630c24d1b7931661258dbc922303246f88287084a2442627c423084a37941f38ddc987f3a0c72d8f9904ce09a467580050ace184c10a8df3053235a25e6cbcd1bd52f962df8ef2922339946ee45b79ad2183c48840578b6e015c10a4bcd904e35a2586cb2916720e5c58d49f9938a2d0c1528a6893ab162483248c9806a4422432d1ed1bd5215e3658dac80df01bc4c547a998de298a3b2c76516511cbe200865308d6112a33acaa906d619d238fcb01160e1b2c584444b8aba21ec43288ed13aa112a384c71f0e5d01d66a082d51b4d01c606e88c880df01bc4cb8075137901be038806f14c11ae68cf8afe8657489c1958abd03b227146278af515b9124e23884928a3f054c7f144938a161c3432983b90a3d0cae35c832b0f520cac35c84930e122b74586895d0f923aaa384cb49187e2af2249d22714210cae9138857157a2d245a28709160606dc56e849316723ba45f2886b068632b4534845706d20caa249cabd16922c0c0db8add12ba28b2207c493081e43da42bc8571421270e0db89b290af421c4fc46b9a44e1ae2366c74b10ad1ae655e8a1112ba2d2458181b715ba0de435c8a2d1f8a270a35ccabd1692)) (q (ReplayFast.packedGroup 6 0x2cc2bf81210cad094605a8df1001e363413f8681085637cc14b8382816b0e2405a419790321fd482240b5801e02d4114825104aa094c6528dbd08561cf40f98ceb053237c46f585851b1a08a46f986a90b5e0aa440c8219069645142ed40b59ae637c400782511b1a10ac14180b5053233ac2bf8e5b102a0aa41568121024e32946f28835062e128a05ac25108560a0c6b98dbd007e10ac6c68c49001e108c4af8a6b049a092c6f58ca50b7e167c302805d0e3242041f190e3032e02d2211cdf3007e36346f8800f0d521ab449b8ca504961eb428388111fea33aa1cfc1dd1391094613f842a843f342c6c38d7904a2322a096c2550b7e167c303908123ba087c709830114ad039612a83ef0072439a05ac59f1001008e1238db8801f0e246b48df1001e08a40118deb0b6216146c6868b016a33544c8842b19d60a1c14181f301ca0c7455f8dbd025e0ac44e3881901320d2c50983450bb503964c88ceb194a344c3ca40b5804637ac6f88d8d0d1635a40078229025a02d407286b11bca2d0c1cf82750ad21c8408a903719d50e7e6f88d8d0d1616142d88d730c22199423d8ccc816b04b40118deb1be236343458d69001e08a4215827f079233ac09d80b5063b0a4c354412d873e008e6f8800f045204b42ff8d8d063a1a046f9842319aa10ac143828304b20a4c6528ceb1976008c15388170fae475420a8910884737c46c6831d0d1a37943408df3001e04b42ff85f50bd617ec114842304b232943af873d19d604f47c5475f8ad203a430e84911a6619e239ecd8d1be235cc3088898863b3634007812d0bf635a41148b43063a3354215828704b23294027812b00460ac440c87cf130d0c766c68d691be208a43af831d19d609646de8ca5009e363468982a91be6206414d8e57149a374a096c00f045236340968cd508560a1c12c8ca502561cf440c82a68e7b36346b4812d19aa003c114842b050e096465280230256013c5468dbc825b36346f8800f045204b433d86810d1a37cc6f285b90cc637742c7842304b232946e38029078e20dc675813d1f7610541cd873d103604d415348378052048448f87f98fa2206c15344238cc637746c68d691a8e00cc215827f05261114675412d9ad20c7412c8ca51b7a013c0968b4b1b1a08a421582a903e6206455f8e5706720842096c259194a08a42fe804f1b1a37c421182a91be6206440b869d1cae221c6f28215026e04b463e431d9be235a46c6875f19d608a46a3842b04fe1fe4652902b082a0a4c6f988a9063a198c6f247f988461e561498df28ebf08a4029875f1a8e09646528dbd0a0e04846b982af1032395c86c82111be60c4c644475f8b220aa440c88170fea395c443904303c2474c6528ddd2066105480c46738c1e039a314ce9321b116d67058e9a8ad302f413a8e52816f02dc7a044b983b6262a252c04f01cd0e7e12f800e825b105481940b79a02047c67040b5938e07745a1407d8f2a2d3a02bc1dd11f5003e6b4812d001e37ac6c682371be21a2c6af400f9ad204b46c68df110aa015c652800f1abe1a343408de5106a37ca007c057194a37c46c6812d10aa20dc6a3828700fa37941f781410cc6003c6ee8415016901f63468a7b00fa0f1c1f58cf31bb901f63468a73175211ec1eb8cea80af04b41cf87231b1a21546f886730ff237942118df3122a0f1c1f28ddd00ae33540958d55205e268a02bc7f91bca21542118df3122a0f946ee80290b1e0f1c0278837188e312c5d1803f04ea0b4449e8d731bea184444c8ceb08aa04f4252841507362124427873d10a63a0c72d8c3f118622ac3e9920500ae084483d81bb0c5201f42b485b5031202dc2a7875f0dae12e48094899824241223fcc8550d1a04dc53d8d13056237cc40c89150f9e0f1c0ed807e8ce737c46c68855106e351c13f84c10fe21fcc741881721b237cc1498ceb02420a9a1cfcdf11b1a21541cf8ca5222e37943468d5e873f0fa41e38df11b1a215441b839f135e37cc211c6811a250e7e6c68df11a8e09fc01384c10fe21fe474187d121b2247c1cf8df2825b36346f8867b025a1c8c2118deb0d621aa42d88585046e25ec2ed8ceb11363a0c72d88990ce60a4c0728d7320fa335244cc8971949108e6c68df10bf2215441b8899194a36b434e8de5116a3354141842307ae0e7a45acde51b1a37c45d48ceb07ae105463c48998bf2215433d8d131be61a746f281370562206440b87f51cae213444384c111aa351c6ee8e651cc23a0420a86ef1d1a40cc17d923720d1061e02d88b4825b19ec6c6812d1bd61ac435485b1046e061c33980e519aa20dc1418293128633aa072c31701c919ce6c68237106e09fc1498ceb079339dc41341879b1a04b46f582371be216142d886b10cf6329444c8187022a453424e8e651bba47b46be41878cf604b46f586b10b62363411b8899194a013c2328df10b0a311c625867319aa04ac011899d1332228415885430a0a0f2440c855f1cae1f3c4448f31030e01da339cd8d1bd608dc6f885850b621ac433d8673078e12642ee80e9110633c46b94673807e36346f582371be216142d8897919d62a446608275082a19ca4bcc237196a1054218802b1bb924f66dd89ab1a1a36f46d58979034e0c3c4f39170913332946f885851b1a351c0138989106e03ac3fd82870242220c67585dd1132) (ReplayFast.packedGroup 6 0x277c5048f1d00d601cc03780dd032d151648e81dd1446262c04882148a6b1c2c3a585410a0a13e4365886f065a44bc497815f067a23940d689971ce23bbc04f8f5d20a2427a25cc057097114761bf81d303aa14e427a8eca864307744d9420d8e160cf4106832088cf12b42a3887a8893152c4144397820a234427981d4825b064c0b98448823f0e5c27e80cd025a21a408f846710bd131625b81651a550cb636585471f220cb47ea44a39e4a3c6c570410d8a8e043222ed05f1a4d11563a68358889f1c342274443936646344cb43db8a123b421c1c38314250f567af8e168723067c720833b15c10e265008aa913e90e0e5a58345157d04be42b80d0823304bc08c8c74825f04d4091812f18d90bb6500836b13e90a9e2ad915284a3172c130914a844b3f14467421586fe040c0cb80d907f907ae3858f26832f040c0a1412d8a8a0f52086c54b0181041e2a384c481e339044c640d18a8e44ba05ac3d1044a262203ec47f137d003e6528d8d026a01f46c68389194a003c05a8d69053237cc0688deb049e1a1453540d1801e01f405a8d69053237cc0308d8d071232948428e6718b229ac4cb8a71020e46f205ac38900fa32946c68235001e040c4cb400f80fa36341c48ca5001e33ac02680b501a237ac1278a6b0d0a37cc30a828d0b8604b42d2887f0946335433c844308b903466c68ca518b203446f280b500fa36341c4800f14d629a44cb868708ea051c6f9810d14c9034603e800f0b3202d42df860519d636346528c5900fa3634652800f0b0a03443e8887f10362a2466a40b5994a33ac0268d8d1ad208d405a8ca51b1a35a411a807d19d6003c2cc82510c2a16e471982030a6a0a442fa8391130101f66c68ca5026a01f40788de51b1a37ac3478389194a0f4458e83f7138e2d0c0078197166e11a47e98b2a832f37946c68deb0d1e0f4458e82ed19a101f603e8229032e09546de828b1a8e36341c48ca521ba07ac3f98817054d07ae013800f03c207ac2ca8ddd05d637d421a8c6e832f03c46f2807d045236341c48ca51ad216446f9842b032e0a4c6b94197809e003c1538215103220542b085670fea396c8228cfb1a8e09ec66a40f180fa36341c480f1053237cc0cb8deb0d0a040c4e3419780fa03c414580f104aa01f400782991be608a46c68389194a35cc86e9039054e04f4219800510321f3c2ed40f1845236346528d69009e03c405ac0b51bd503c66528d69009e003c4b6807d0452363407881971be503c630a85b908aa0f6a03ecd8d071232940078ceb024201f46f580f11bca1a3c1e88b43138e2c740a383f7086a193c59583bd21d903c603e8deb1b1a32946758121009a08a400780f11be61a142db82af085e206440a87f50fb6180c6b98279816603ba078c279194a33ac14685c3001e18546c68121009a08a409685a501e2110c449427980fa37ac6c68ca519d6048402682291ad202d62d8821480fb33ac1148d8d0712329405a8df304a2095409680d11bca1a1c03e40d1801e04b430b859901a210cc13c864a81a3351c0138d8d0242013466a80af1512117440c881708861f3c3eb858520ea0342128cd8d19d637cc6528121009a35a40cbc5b3042902d66528ceb045202d46b48255051a04b66a38d8d024235cc82482a70ac6065a05ac5b9001e18542cc8d8d194a33ac090804d045202d412885350c52160c45c88090a3a04b47108e2d070619e229ac5351b1902d66c685b9001e18542cc8ca50242013411483890bea18043138629117220242aa8433085e02d40098a99120118a6007827904ee08541538cd51a8e15848d888188c4f363411485348c0f09dc72a4603801e405c4c48d4688bb02bc5638a8881e336346b980b301e21f6c74d42159d3a08521c8c2510c2a38b41de845d072240a22fac121046a1fe42c24591826e16422edc4a9078e0f946ee80291251164634386288b0b0f1c1f2891f0052377229ac5b51ae50c6664d83188723268429a410d8c2a16641c885c31c660434101417182e2207a086c4951e7a14541288529021915a640a88810cb1128e2e186771125108e129814287b70a6c4c043918c2a48ac06e88b8870719dc0098d34866f284419f8adc8633377c64e83cf1ba90c5e28886dd0e7509461c8839316c106ce19b8076825b1b6c28e410d9342486a05ac9a11e75003e00780b5051a0e24128800f021a09546f58df1016a1aa46c6868b025a0a2c675412d92be09546f58df304a608a46c685b70b5608641448fff0366374c5a7836b1609043612880b5001e0e24146842b04ea33546f88d8d1be61a040968a6b051609c4675811b055a206440b884d110e04346f5824f0c4e329420a8c4f122104364af8c490b7e167c3028603078e145475389a3021a066c1ed8ddc825b37c46c68df30d021aa4356828b19d610ac13a8cd502360ab440c88171cae221c0968ca506321054422412d87de04b2128c389016a003c1468df11b1a094405a800f1be61a0418b807d84320a2c14481b31ba62c141b5807c862f37c46c68df30d0209441148d470b22003c3548257194a009c5284251816a003c1c48d47051a10ac1438df11b1a16446f9868104a229ac35486ad0516198c49b8ceb1bba3294090897684a3323c6c640b59be2003c6b980b504a23634346868b0d0237946f58df3106a0a646528ceb009a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf140a2401da44e006c2a1801d16962d4c3a68af515c21c341b5901b118e2c7a00ec3610036489c2a1838900390e3e08291e8803b14640c78f610362023c4f8801d071e409c0c143bb831e321c38c90a90e850e2628c81e309961ba430a89b712ae231c7b0894112ca254427d806b06d6180a1b0c01b244e0d84176801b244e46243d94361842a0d8c1af85191586258c76e42ed801e026404d82ed16962c7c4f283e90bae37aa176c5190136020c04c8c49031e06c46de86db08b22bbc113870f1ad2403c6d5830f1282294c4db8a2b09b9038633e8d92819f063c0de8e2f039e0b2408285790d7a1bb2065c1c5038e3312024c4b30e1e01240544073a2b2248401b83588093146436f870f238d006e00d92270971006e0ed9227071211244fa8361142a464c507870b0a0a247402483d505da150c5008839142e154c00d81051e22284c03985f5111a2824442850f074e38ac448866f0d863a5a00dd227071211244fa8361142a464c5078a011072285c2a982b5095e01241ea82ed03de28340658a130f3a368c163829d003606f451c40cba44e0e2422489f506c228548c98a0f1072285c2a982b503761c2c282891b123201241ea854300e617d423a8889111628240708f9d10c2143c2c385cd0d861b1c91e8fe51fc640841ca8c11029e100490a84270196033c1dd436183b60bb4388838b05da489c024891d08d20fb41b08a1287db14442f74361a44e012422482ed08d22d7c50b8a01071227d40dd83650a222834388854307da282c2a884d709b20ad41b4878d06c235d46d544d98a2224747e292331fc5135e0f7849786fe1e62234c389244e0bb40248a0f09f605fc507898314020d7c3668a170f363432224c2ed009207bc7a6837d03361c740ea819b17d10e26913804907110fb622484d70a790e260ed89ec86f70d7c58440fd892e0dec279819501f90dee0828c8716b90bb60ed9227009227b450c8af513ea06dc500426b94020d8c50b4215960e0d8c5a84197967e0d8c5804101959e0d8c5714049a44e45840ed8215244e065c0248edb14250126913810113ea012450a85050a8601cc4468885231a277c0cb840d244e151210ad22709720124913851d032f076c0808049081a489c2a1891d142a27d450c89ff0a0a1d3455482ed097223cc43181031ce211940a58b7300e6052450980d3154a11a2080d22722c2040420681970e7e1ee42968bf8832f06ec0808049081a489c0cb863d06f21cfc2ba85391d9e0fb40d084ad03b628643a691f3044a283414092151415065e080865f0336012420692270f6a0de439f865b03b624743ad410183b601242069227142a285c50085050e960d8c0dd837b0e7e1ec450c8537188e040425c85db0ce2282c90a8a0c820328542828543142601cc4448cad1e9647cc506404983b60122037ce65152d012610a806f0dd210348f392270a862474509826b03ba01cc759898b09b2136c27d8a09141e154c810804911b20da43258a1910e62834080819684d7479c50986e91112223c65688bb071228643a8879b1eea28a46e5864d1416188423f8ee10d21085603786e903b6197c2069227123a066c1bc873f0eb63c62037c1db0e46489c50b8a010e7601bc37d922709720d8c206826b143101be913873b142e489c5098a0106c6247420684b902061cf450c85450e22288c1c5821501262dcc01b806f09422b4c507473d93ea28043a585430e1a0bb44da901b1416282406e91788e77489c57a84b880e73acc039451d82061472390c52d1d511036913842a865f388c86942c385860cba0fcc1f90611087610e828d11f108c61188d4a879308dc1e4439384523532172c3930819083643387208317062c10641eb867e07aa02bc11500ad0b5617282d480db0df403643178e1e0c5a2d1c2531a59156e09d88c8886b10d42d143bb8ab60eea2c0c36b0b010bbe16882ee8bef1e4c2fb440d875a1032390c3ad0f051c660c98b668ddb12d450d46dd847a228236dc7131e011b5e24487a28cf315d4483467786c6251a332c23712f5193e78c921c86b3044c0098f8086af1d240dd836306ae26548dc835905661b0c3108263244101b60cd806c86eb10242488fc71d9a06fc1ba464b8f3624d2278c18f09ce13c404a8f8111e22f4a314d1571445189e2329185020a10240a2808f1f09185e7c085948c071d34301458588ca2902290d13306d22bd458f8afb16462b94520874d0b09115e22b8fe906d214844e0461592be26da301c4851d66406c446870509be3c5c7a4460192a226da234c469141211bc23d8a0d234a282a234c91d22ea021c50680d508d2282a039cff900e517d62e98a7e8bb718fc06e849d134916560c7915914ed119e0c78fac81f7127c2ca80fa8833252c4db426b8e96150416882ed13ea0e240dd867511da23cc15b87e9148a325c7388455235246e4308858d020601c450584190dae23044628e5b0f8a09ac00180cb241a072a20cc55908ce10647ae45b785361aaa2cac49f0ee916468f083328b0b11944314567960e1c7c4e88afa825b145c096837080e7282c0398a088ac725940ee81db139a26dc50c450b8a16442a2b0c4fb20e1152e37687371e25151e8af80aa832f3a3c8748529155901ce0ee855f131611d47588a0c80df13ec29e8a0b0a82277c5048eb30bae223478b838b141a) (ReplayFast.packedGroup 6 0x489c2b085430a3205140b380cf0a8e2b6c58c80ab1666157c0db888916823bb48b3896a819f006c28c800d01fa004c91386cd019e39bc12888bf15ae2c840db8aeb1645094656c8b2f036e2bac598416782be033e0678450828b19e400d41118036003408580fd15ea489c2a18aab156a2ae40aa8889195a0942085d2270036042c00e8111163e2cf445f8b2c8223180408888bf12ae26da088c953136d042e57a92270ac2006c0c7815f1c762c7c570801d165a11ec7fe8889195a2aa48c48b52803b489c00d800d070210aa006d227001a356c00d88c7001a489c00d818f190e044455f835f12be00740dd8167114e489c58e8723003621dc87987ed02d22cac0648e3f0aaa189a006c1dd244e0074006814506420e5c2a1850500361c8c085855f11160dcc64b8ec5111232b41b089cb0aa645f4511439786420514088801d0e46489c43b81dd070b26b48c989b28643003400d8f970a860074282801b244e1c8c0068145064221dc085855f111a22144458c9706e63b141c281dd12021f221c2d227003607744cb89cb1df244ea1b9d227028a04440ee89ac8217122c03e889f075a05bc085432183ba05140068111003a489c00d89ad02d228fc7cb8996828b0034463801a81331edc007400d822200742828723244e006c2a1800d2356157c44681450642174c1b988770a260e1473780990aa61cc40ee9146813310043db80991b56003c47391dd23de27ac6de438580360074391837310ee063c75f4373803a00342a18505244e46ac2af888b0bc2044477491ee8643489c23b4145801a05e422b409988021edc6f5400d82220074391801b15ea051404c8847003600740888af5244e14142a184b7001a157c444888b195a17847748aab04a32aa48c48ac4801b489c00d8465230a461c24281050812117c468895109ca00320a2c01b031e321c2828723244e150c1f4814504a221dc2578513150e2b2c73791250642157c44688850996229a190c397090a35ac56b4251a44e051439183e90a8609447ae8eb3072e45246e44251911622342f088851dd245b20ebc53906e9059e39184010f6e003c04c83e9028a37aa088d22704a2356c00d8167031e478c00d837302da05cc00e872304a2059c28292270a86077408581110abe267c221411180360dcc0b6817302be0074391832110a221dc12881670a0a489c2a18901132e1754085855f1116223c2f088bb16ca075c36187b50e42276a085c47500fa042c4e081111c590dce00d818f148e059a085c465091611d403e83851382007c0858e2c8643059c00d818f23c6094400e8723244e006c190815f02ee0dcc43b432184a2059c00e85050e46489c2a183b1095221dc44f807d0abe223444284b9231a0c8225cca6f209e14f4531407d891601f2254d227003612dc0ee84a1939626cc1b185348763006c772816684a3006c4638167803a1c8c00d816702ee21dc0af922704a246ac2a185050abe222c2f08b650d860ec423b88bf08ae1d442068a2903ba26fa1d8c16702be0074391801b02ee21dc913825106e721046ac4251803a1c8c00d816702ee21dc0af922706e612841288b1d117e444459542518036462400d8373003a1c8c04c8af50942059c0bb887702be489c2a187b51cf60ec429c865b08563f0431891b504a1128600e872300360dcc0b3815f02ee21dc420922712c61f521b9c01b0a86489c00e816702be1c8c0bb8877028a21041f4837315ea05148c483b18e461ed473d8ae50e421b0c3de43738f6e2c846f588bf0856071c59780dd19b1059e91381671ab60074913816709420dcc36181dd0a8626f452789b286e70ec41b944a1803612e486a837288ef07744de43b1a44e445421543738a860074282922702ce46ac2af888f1176223478b888509721c8c00d83e9028a0dcc428875110ee356c0eb83b10d861c9c394870b229226cc7518a528763135c2548d0f1bbe380425f81c91bee0ec466b41d7831e0df438e879706660a640eb852d0c9a197c3a886910c421ddc3798bd086e70fa43db8d1082cf12e400e8723244e006c0c781671ef211dc3db885106e611948c2810503aa073c3c6853708bd0dce00e872310ee489c3db8751028a0fa400d8505031e150c2af888d110a3c5c1b986c309ae13640e28cc31a1e050409e84a11de207540e7878d0e051366683882b097e0ec46eb43738e4e1ca426f83732291135e514842a899725047858930872f11948c29187020a102422f8e63072d12e600e8723244e006c3da847708af150c00e8505244e46ac2af8889195a3bb400d818f03ba271c4e68457137911de3918f7907d234440a2d14b22c62c7200ed227003a05141cf43778e361c5c70f87511f8228a43c4837688b3489c1cf414588b20512234c477166d116600d818f218a14641bf8466878b48641e24145803a489c0a284270893006c854851906f2119a213c1dd23de270c4e6440186be2e2a0a2c01d02890fb639a8cb287131d3c1434361939a2aa44d940a9806e41e4054805913c5051600d818f1c7645640f19227028a0d841c4921903ba0f1628c818f036a38ec01b91591202185a1c4d2270a8646ac2b0855f111232b4554832086c3489c2b141458a32063c0da803721522ba200ec01b23120072031c01f0d5e248a006c18f190e170403181cf037a28d42289003001a)) (q (ReplayFast.packedGroup 6 0x14cc29c81bd08a2060c8018045071e0dd457d88bf15f9011638681bd0a6e13ec4a58aff008a2bec1d28afd21fe222489980fb195a0da435c8780808b22fc0aa8afd111228c47768cad03722c1200ec01d00260034913801b031e150c4a589b91602321c4638afb008a04140e7852d0a6614dc29c81bd06ea28d457e853f117e1b0c0af87211de2447c3da404595fe2c1c4a58afb02aa2bd43ea888d159e2fcc52c401383ba004c00692270036252c0c784cd1371004e9138045001a2c2c00692270036004c58489b9160e2c048998e4306d2057c6574013801a489c009894b0155004e00992270ac2003400d85430e3e26e45838b0115f602a40248af50cf21f5429f810a81570034913801b031e1c7c4dc8b0115f6041429f81cf15fa14b429981d68153159c582404583ba0114006922716160034913801b0a862c244dc87490776040c8998a41159e3bdc1b484650e1a2bec281886280932c247c48aae808b077402292270f661c8c006801b161226e4557836505d901160ee801d8036489c0068419137100360ee800d003a012405480ab244e24044d6804502ea26ca022c01d244e006c006804500921c8c05480ab017e26fc4d68901095e141428b818f077e033c4e583a71db2103c4e689c121fe22343e48885227e13444cb86c30e55033e00e9227015626b405484af00921414022801b0a863b144728e711f2e43fc4cb89c11e420ef44b389cc817f145c10684990aa20e8474382e508720eac30c80be815702a4022801b02ee145c07e40a98092007491380a9015607741c284f8815702a4024801d001a489c05580cf1db207740dd85430ab213e44d689cd137e12b41af81691dd21fb43a68e3f10d6106c43e40cf97ea059a055c049008a00740069227082a126405580cf1db218ec0ee84ad0376150c2ac89ad139a0d7c77487ed0e9a21ac064857b10f9033e20a80ab0a0a07744e586cd135902a60ee80cf01520124022801d001a489c00d84f9020e26fc024801d244e0114006801b031e478c4cb8edb13660cf438584ad11fa23fc28281bb0a8615644e683610e9a0dac47688ef10f63f2c47485e1110a20b42018405082e17442e78aa30316130c362816122f5041e4d98505031e126431d8cab06c223bc44291e3132e2a8c78586c30b963c640e785b71e29033e00d8045003a489c0ee8901025902a60ee80490036011428b801d244e13e44e5884102be269c0a2404983ba007400692270036272402484f9089226cc08880cf234e1bbc0bb89cd060e0acc33a4049803a489c4e4804909f62404022800d003602a44d684270d9a27a44e540a9878a2722024c4fb001a01142fc801b0a2e0074913818f0e2a3ddc3a08cb1139a1b0c4e58363164e041a022c1dd02de02a4022801d001a489c48089ad136601240bac1b71072273431589ca82df077400e922702de006c4808a2c82df02a4022801d001a489c0ee80498a0a06ec4d689bd09f20d7c3f690f30d9a05a406489bf139638fc2aa863b23320122054c045003a003491380a903ba04464d689c9136606dc37589cc8153077400d9227022206b400e800d13922a9c38a8513095e063c7098f2f08ce05bc0ba80a906fa2a4c3d08198835b011400e800d244e06b421381dd0ac226b44e489bd09f21b340b489cb117e238c4df41ad83ba489c2b08045003a003400d818f135a272427c86cd0e2a272c3d38e131e5e1b94054404580360114289817701fb2a1c00d4045803a0034913804501fa06b40ee89bd09f226fc128853f0d8627cc2154251937a13e44df89fb139506b607e8045244e158400e81ad15ca07742a189bd139a26cc4df847b0aad06b60ee801b244e003407e8575008a158400e81bb031e26f427c89cd137e14fc256874d0d861b2c90a83790e12272c4e082c31e12193a07ec045003a0774913801b031e27244de84f9137e21e471d40cf9202228c4e44045803a003402280cf01fa32ac0ee8145a44e128400d40fd801a3e1c91380cf0a86158400e80490abe222465681dd06c1033e00d800d0aea2fbc0068575003606b40c7837906e21cfc3848eb9058600d401d85370c5a10fa024d1af162d011600e800d0036063c0228459218a228a022d227003a0034067839f0aea006c0c78e3b02e614647b09159244e158400e800d0a86119c1b483590b2a073c044852d0a6e02a402487050e26403c0228be708ca3f2c91f40459cc2011418240cf801a489c00d818f176e033c2048a95091e03f40b98111003e25fc7ef4111a152258207ec01b031e00749138e3b073d033e0c7801306f20dc4866873f02e616440d6828b006a00e486e401d801a006c07e8013116e006c463801d003646240a29227019e2aec5a081b715ea2b6a067c01b001a03f406785050e46489c2a18af5226614842c28ae502220da48798fcb1589059e20087231ada1bf43d88df4828b006c8c4814482172b64531833d162a2b64531810b1649051600e8af5019e1414391801b031e321c00692270a8639ec5728537037a2b5451a814502be05cc46c83690ce214842c281111f9622fc5a04145835a006a088cb1515b22c94598846f0aad042e3859222819f006c463801b001a033c07e8013116d033e00692270ac22bd40858111019e2c7c59e8ae102d21b340db88bf16a22d4c6558b2c819f006c00680fd0026) (ReplayFast.packedGroup 6 0xfc07190df24250d1e30885330a4e15fc40988ad0c4a165409982371c890bb68708c4117fe08bc62186810ac103fe07f85eb0a5e149c2f7843f01fe489c27784e301aa06bc226809f221d03fe29785270bde10fc13b84d1244e03fc24c849b09de14840f982ed0be238ec06a42ed895e12d427684ef09c605f418081b5068e0bb43db8c0f189230cc63285f5849a413a2f8c7b709622e7a2f7c4b50942486421cd22701a903fe2978527086e09ec21c40d58a6614c429784ef0a4e26c424d8c87039e03fc06a45eda44e283a2f5c04320d5179e171811102ae0b7c2be42e386120b8c2be45db85a20b7c36c82e28ba30e5c86945cf85f6444a2e6cc2512563112050c187014101a627784eb096a01a22e0cf6308310806100827c8acf00a42b345458136456a1e1c6bb06e50e4611b8ccc868f09641e1426ba44e1512078c0f10722263206fc0df0ad90856827826b068e08521c8c391142902fe16880be80d301a400f459597c22f8c3b08bd8826714c42978595126630f208ec1331996337c08e8d7a8adf0164061456d83ea0a1a195c32b15ed10ee2d2856e8573134421d40099cb61de415c82bb001215b413645b98c2602cc13645b78172018400f459b809e1ff486c453b96da14ea2cacc5f0a7507e62dc81f88b230ce42c2c01b15b90e4e00d89c486570b441c9832a8b07006c5a24483902a33e2240c7f50c9111fe2cd8a7488d311a4343868d1c1911a670286811c0d116e06084f9090211b45b143218d0e410203ec09500fa0c8204ac45b138a120c04a445b890211fc4e3407d8b0611a422d807d165511a623a8469138d160e04a8b2908b611d223cc67b0b0511d623a8b3508f2271223ac48b08ea27022c1d18f08ea2c922bec01b05050ea624f83a88af72c0c1b18b46836f163c35f41ad8812073a006c00d1671038607081ad0d1606da038c10300e115d601f8039028d15be2cf86aa81ab346400f80d5008e10e22b3c589079e1b722b1c01b168d15869138a128abf08e46a7455986f208922abc00d012910368e1840c89431284206454b91ee10321c4c38908190dde1bb840c80df01bc206435786ae1032038c0710819151e5fb840c8a8b2d6c206454397d6103229fd10d0819116622c840c88af115c206453d943a103229bca07081914d64be840c88a31144206452b9f821032290c60b08190a06140840c8837106c206451da2561032288d137081914162fb840c87fb0ff420643bb87761032281d0ab0819006600c840c86eb0dd420644fb8c661032278c631081909ee13d840c83eb07d420641fd83fa103213ac2750819037e06f840c84ef09dc206427184e21032137c26f0819035e06b840c83e707cc20644e58c5e103226fc63f08191376321840c89b7190420641f783ee103226cc639081907fe0ff840c84fb09f420640d381a6103206cc0d90819135e514840c89a3191420643bf83360efa0b3c1670819037606e840c808b011420644cd803602569138b428113063c04a81b1011205b41ac84cb953e007a261c4430e8112e62df8a4a89533a0c68a41f98c3a0dca0b3c1f902cd01160fc8044894307e490b406383f2018a1bbc1f906ed08760fc821c891f07e4278448583f2152a22ec1f908b908960fc822488ef07e4693447183f22bc2233c1f911d5117e0fc8bd288b307e45ac445783f22892228c1f90c6d112e0fc899281ab07e406a444983f22a0a221c1f91d4d10ae0fc856e884f07e43ac441b83f243ba20cc1f91fad105e0fc862a881f07e48fc440983f23cca202c1f923f5100e0fc85f0880307e489643fd83f215f21e2c1f90bcd0eee0fc90e2876307e445943ad83f223621d5c1f907f90e9e0fc85ec874b07e44d443a183f2229a1cfc1f90ea90e5e0fc8ed2871f07e4457438583f228da1c0c1f91d310df60fc8e3c86eb07e470f437383f2160a00fc1f9003d0dc60d48db886870cd41a18ae0850f0a1c2064341961e0cd41a089f486c3461458d8b3508e22d0a1afc9d713f10cae8c18a6c864346ac68189c485db14643a042e5980623745dc42d7803627ba16ac63d08190b4e7d3840c859728cc206416982d20b5a13fc27f081906460c8873319de06d215ec52b1f91030e0fc80c2850b006c55e4283a44e2af2128c513041b119c0fcd227003625720ebd1e7081906f6141840c83730a1420641ad835a06da070c0e11b1e365c33f8d9881c3038434486831b3903860708d90836f37f4343868d1c1106b6342868f1c0504ce099811b024e333a099cce5026632e20ccc68f0791062e23e85d71919060e329844a82eb1ce491a416f853a3abc164416985ba0b5417382d319d9059e3aa8fe682c315e42f58713137505563448d86828b31ac62b84bf179504b60469100811302243f141118612055c182410b80360caa083c3ed246904164fe879881fb0d7c19540fb8a9e3b5a067c32b019e2c441af8acc819f0d941b18ab2817f0d9419540ab85960b7a054c6c31e7d01268ea87d905790116143828303fe20fa00ec1911efe273a009c17303f100369138013001a2c2a00dc1dd0036004c006922713724624585401383ba0034913877b003626e4009818f190e252c4534013803a004c006922713722c1c5808aaf23262bd456740138036146400e8013001a489c0c78543129626e45808aaf077605a473d8acf0a5a))) (q (q (ReplayFast.packedGroup 6 0x4045ff41a790960696257904f213631120cbc4ed09c61d042578c2517fa30c46158c1317ae0d4c11b8a5b14be1b2c52e414584c606f4913892500a20fbc0a28b91184e30c46098bd7185e02c41c685930d6a184c0d2881320cd051602a8101028a065c5c4410195ce04020cbc14517aa2f6c0a8cbdd06a6108457e41458466413a02acbff184a2e4c5ec8c43187608cc1904051818201445ff8b9317b22dec02a8c4281832e445fe8bd716f230bc02ac0b1046a242a028d22700aa01445c7405586a629645678ae7061e092c5b8405197f62ddc5ea8c1f0256200a006cb5121360cf4571400b81822ffc0719227001a13bc0058e3901820bf40288347000e2ff45fd891306a62802028c0c10061002e060800b17722ffc13d8208801703045ff800b000e0d1c018c2091771002e1e380e3001a03045ff82fd05a212ac0f28145122e2ff45dc8b6b18062fec6048ba502a200c41c683530b1e02cc664880d1046213400581e7057e0e741cd805500a20c4435b84bd097610740e09012828b0f1c0cb814503922f020a2c2f50b1e109438389a28183038c00682fd05a20f1c25a8145034e001c060891704f607cc1e081b707de0b9c5df8c391756310461d80310b1e15fc20f8a9d10190b9e0718007244e0bf407f82e706a6305c60e8ba71832107c09389be85cf038c0f992270a6214bc2598a5913720a945828403091a187a0dbc27b244e245c0db82e7178a2ef45dd835303890b9e48b84c5045e305c60d8c1d17aa1624308868b072108be91384eb09da13bc2718353045e2ebc0e28080845f0d4c9138f99101a208c72b81e7045e07144138bd6845f30ac1878bde838b093452c41b7987a30945d58c410d1609342bf8e5b102a0aa2060c53301c6003417e81a7000e051401c84b10a5e12d427684ef171e31dc1a9922703e62964060845d12aa0cc414a80c6834f12c41a38c77032f07145c3414581c612c429985310a5e13bc2938e39028a0d1c5c88b870a76092c0d3922703e6277a0a2c0e3001a138c27583f507f2065c2588b930b5207cc13d814505da39f462441978a6214cc071800d05fa001c2778e39096214bc29381f3032e2e3c5c88b870a760d4c12581a713b9065e071800703fa07cc913800d05fa13bc71c84e309d60fd41fc85a901fe12d4276827b028a065c26980b90b6e007c23b804b036e0b94125822f13be069c5e342e5a44e2f5c609823506a62962117c24b01e229ac3d486e90c460b9a0dbcb7716fe2de45b8835304660c3c48641978a6613bc117400d832e303407181f3244e2f24277800d170638e4618824b034e277a006c19718aa00341a38007181a09ec633858f179200c41e38917176215fc4068e5b109a20541cd841f18b60fbc631868b186209341544197801a065c172922717fe14c4257852704f61ddc6048761167d065e0068347000e00fc07185310a4e065c61c922704f607cc3bb8c530b1a1d8422d82e71c4a229472d857f036e2eb2173c9cb054a29ba0dbc4b5122e16dc5be852117b5065e00683c70a6613bc0db8bbf1a361a5c4248e5b032e08bc25a84eb09c60f041fa4197895e13ac27184f9032e0fd461d8917024e2eaa0cbc4af09f20d1c00380e3095e13ac271922704f607cc0ff8c41032e15fc0a28bab122e0fe20dbc593001a0d1c003803f01c614c4293922704f607cc1738777127e12fc3b0861108b6158448b8ba10afe204c45681b70c4a107c3458bc307de2f122b0c4b516de272c0908ba10b6e2ed4290c23514dd116e29984b509d613bc27183c1045e0fd21a3c0ff01d10b9e00680e301fe0f1c29784af096a489c13d827503e607fc1738917078213e40cb8f5108b60fbc1a384c5a1be168a1a3c00709d613b41a385c919ed0d1e33d869f18d20d1c5d9445b8a6214bc25984af09d6138c1f984030c3e1a6c22d8c5c8783021c1dd42e7a44e14cc25784eb09de138c1fc83f5028a065c27c822f827a073a0cbca67054a2cea006cc77244e12bc173822f001a065a060c4b1172209341198b9921022e22006c0c105ce08bc25792270a4e14c43b983c10f3600321e0c4af05aa21da060c0ff0a6212bc2938777244e0b9c17a80c1167e08be258822e818312bc17487611a36030217ac94d17350ba6174842518aa1d8461c42e997261d845ce422f970e12fc5ca42178a6614bc25a8087027e031c00f4167a44e26c2071d22702ce038c6c0809f013a26c2071c0e30bd6489c0b3803901fe12bc10b910f013e02740d08d1b045e2adc2628a05170d085e07185eb0a4e489c2718167007214c425784ed0eee085c04f820705ce1e7c65b42e797922e740e48c44842f059c8ee853309d6138c1f9803909de085c0e7813f2211085e07181bd0a66138c0b391dd007212d427783c10186073a0b3d22709c613ac1fc859f096612bc29381670bd6038c87084af042e08bc4f68abb02ca071c5c34167a39a1bfc39b85e902cd08be1178bc905ce30c2117c2e905ea2ef210bc4af1a3608bc2f6420983922e320a2c69d0bca33da071c217244e082401f80ff0a6214bc25984eb09c6038c1fc83f523d617f42cf83a704aa17fc13a861f028a04f40698068828b3fd425784b30dfe14c4293877721c214842578145034114863d7878d0755038e27584e323ba0fcc0a080e3013e26c2071c4eb09c647741f9814101fe) (ReplayFast.packedGroup 6 0x12d427783e7087a245c250819d00ba022c19980e3169a150c22086b081c714c4293877709da138c3a08d7f042a27da005c00b01c607cc0c040e3895e00247b584df0a62135c91384e3018e0edc276874100163a0417d85f0818f0024271800b0966003425790250b9e3b2406340cd895e031e21c8f6a810309d413b892c803312bc00480d51ed5003625a84b3059e002e25780091ed614c400584d7003210bc13b84df000e0204066800d185630946098c2906a61a3c589400d89d6138c00484af1ed60064217800b010203341fd84ed0e8214c426f84b308ae135c91380c701fe038c2e1800d00fa316a07fd22703e6027c1ea40e389da138c3a081a6819b09dc00384af00123dac259845709f60edc8128925074e16fc02840c789d613b4271874107f6151404e80f0810312bc0048f6b003212cc22b84ed09de088c1984019895e00247b584ed09de020400c89550662031c14481bc818f13b42778331096a08842504081895e00247b5853109ae489c6128c13018e01e691384af00123dac29784ed0a4e138c496840d0e821edc6194019895e00247b5853109ae489c005852f09da149c2718019125a3edc21e840d0e820f9c3db8b85173e04ac4e54019895e00247b5853109ae489c005843104ea0374003801913962c241a981391831006625780091ed610c429884d7244e002c2768c45182a310461d82d90d1a2d342be8f2d03e60032005c009001612bc7b58531244e135c5ff8bfb181209dc03c400b97fa188491385310a4e1ddc0048bff17f6002c063892c8017303427684e30e82301c3928b50801303fc071800b06020bec9138009003202046018bff17f62b7c5978425171a031e13a807980f2001a040c0ff01c6002c18082fb00120064066862103fe14cc25985270102031c126824b046604cc2ca85bf06e60434080827119ed04361668b828203420414b8954818f0204004801901c607cc913800b05f60c0407f84af09da298c31182e914d609d479680072136296462283531841020607f80e300160c0417d81f3001200640669227020209d40038a6f244e09341258b2f0102031c60b8c1b16ee107c1f78c18810330e40408b7b083e0fbc61d41018c422cbc537824d049604045ca8c5116fa0fbc4124101883e10945cb8b9907de2db2066d227184a309c6188c130ec2031c00382751722109459740c7a44e01e61a98b088013038c00582fb06020b4429885270eba1ddc13b827b000e00246128c1317220d4c05883671076396c133400981c6002c18085310a4e1ddc13b800703ca12cc1ba85ad0eba0bec1688079181a300c5ff8bfb0d6a0e342c9835306ce20f441d8823112a0024836861315ce300414b8c0a80f314c4071800b05f60c04293877704ee001c13d84b306ea0b540f99227008603fc0638079049a092c1198b7117b22e245ea8bdb17be0fbc0a8407989da13bc1988007244e01e449285e900a203c404d835e80f3489c27584ed09c60fe41f98741042e265c3d48a6d019a01e43928b9c818f14c4071800b05f60c04293877704ee001c13d84b306ea0b540f9922709da138c2df85c30e8201e41268a6b0b9a1a1470d81c480f330f40e38b988033038c00582fb09da13bc00c8955066201e4144800680f3038c00582fb00320c2c0ff922706020b4407f83c7018e01e46128c31185a304c35a8353022e0aec49287c1185e203c1cc40c7981a300c5ff8bfb18121ad42c9835304f6002415d8b8d10921f04058802d0736203c210826d181e3014306894480f3038c00582fb09da00640f9830100860b4407f83c709c601e4620827b018e1d0461e824d0b99031e13184ed09de0cc44aa85330a5e12d44928295018e11740db4081988a12bc27684e30e82040461e407992aa0da427684ef06620c2c9138043095e138c03c8c21183a09ec040874118360406126909a8103098c27684ef06622554299852f096a249460f82950c26031c22e81c080f3489c25784b506a607145848b0100120434417817d033e0d3439186cb0ec6318c6338b0b124a2084692401981c607fc0f9922700160bec18084af0032001c03c827b1882319c6048c2d183a0d4c64a81c50e3e2c245678c4d18be17a41878cf7052e165200cc0e303fe07cc913800b05f6010c13b8c09185a307400c840717c1006625984b5003101e607181f3244e002c17d830101fe13ac27684ef09c6098c0de810100f230945c88bfd182602c41a98117124a2b448428c2f0102012c833811b0cad045e0a28c3080f303fc071800b06020bec0f9810104c606f40ff922705a20f1c27584ed09c601e408b83f907e61d0483f8577034a1a941268c64822f489c25989250b7e2b44842908108360dcc025860d036e07041a9811714b2092c5c141c196ee2e9c1258898836f30e45c98b7b18862eac01680b10496419c848891e822f14bc275846303ca09a4406880f0f9e1eec08b8b9316f631c41258d1e822f489c257836715fe2c0452c8b0512921b44364824b112a19445c0407981fe038c005830105f607cc0808263037a0b441e38c0d18062ffc5fd8b8d0d6a00b41a981b7124a2b44842908118162e940258b75022e16e440688230f9e0aec68f833b00f106de0718bff00160bec5fd8353060230349138145895e13b427187410e3d040691384ed09c605143a08197034e)) (q (ReplayFast.packedGroup 6 0xa24145827106e6141416882c119ce1acc0a780491b4d03ce0608de11bda362433d81150276339c22382ad154203ca060c02500ba01bc845828d037a09fc01f8558815f09346dc402580e219ec08a8d65004a32840578dd92032379c6c480c1027604b2060c0711aca009465080af1bb2406406086ab1bce362411b85b10cf604540de90350526339a060c141207a0a1a057cd650182379c0128ca100de01c46c48237015e339c09d813f19a63784210922714c502be11b85890b620094650867b022a014c4138805100e1f7c44185dd079637840a080af19a503066b2867b022a03046a08d890456071a060c07f1aca0094650867b022a36240608cd3027609d46738d711b7208cc56482a88183378433d8421005a37c434d8ded018203ae1198db881833a2c15580051a3a2062012cd5300de01c433d8115004a03041e380eb1bb239940848de707a237846c48287027a04b66e08ce6821301c47328f43050d03ae33d81150ace0f346f3807f1bc100960278029004e00946ec8d411a123a0417d8db91b4e362418791808183013c037867b022a01ec3e988830182379c2b389390dba04246ec8d410b0e011c6f789ab23b5030608a8df10d3637b42cd8d8880df01bc075407f8d4e37c2037c12d037a334c6c4867b244e01fc650825304b235946f3899119ce01bc18e407f83e615f40fb80c11b1208a4038867b022a0ac440c834b0f9e36e403f8de7038a37c203fc1c900fe0d142ef412d80e203ac6c482290cf6045415881f3103215f43e7812d0bfa096412a8f43194235946dc8dd9009e00a40d99180825b362433d811504520ac440c87cf069603ac0f9857d03ee00fc0388de7025a32840e485df00fe0d146dc41c9878e0f3c1d98dd8825b050409d8253025903ae6c482290cf604546a0827f050e02f40e48de70b1603ac0138ca1083204ec7b141c9850e35046c4822900e219ec08a85f30bfa3d646ec81c78b2e25da037cd890cf6045411482b110320d2c0608071075201bc6ec81c70d4e1a7c09f8de71bda32841e789d4838f334c6f0814d0842096458a83cb1bcd071634d82551bda200c6b241c19a460b6c6bb419983322e2a096c12d1bc106fe7e282ce80f30b7c03c41b7a44e160a005c0350172002a0d3d22707250696149829103a9067635886ad0a6a07e202ac0551556292419e8ac083330d941bd40b5804e02d20cbc4e710d906063ce877082d315cc2bc860482c348bc2978f3c82ab006c5944151803616145a4836b160503ce079800501e9051637086f106e504ce099868d02a904ce6ef868b1b0904b66c48de719ce06646b241179b12379c3428dec821b489c0714109809e1ff475e410183e60dfc7e2845104de0a3420c825a81df066c1be40af815e03ba07fc5d30a1245ca071c01b1421035e1448e2281ab0e143cc40cd84aa12e2063d2270f6d030606c856c815703842ab403180620c0c2be409f837e04240e7408d8bce02ac2be40818afa40b4018407d870223d41c2879080f30c142be4055868629b419c8a5280a3006c534402b9bce00ac6ec403182d20b7200ccc8b0abe35e2006c01b131d002e02c801e80130de4106400780161d740048047095e3dac25984ed09c600647409227001a10bc30384df08ae001c02883eb006236ec17d874100aa065c3db81a7181d015625784b50b8605f404d87b700fa3172018c00900a20fac2578019001a0edc913800b0eba31dc01884b1172217d45cc4051803200240068607000e12bc7b584b308ae10bc1db8e81244e002c3ae84eb09de138c1fd89250b7e17a4060805500a238e410a405189da13bc17d833100a100360049227095e3dac06a8009095e00348128348801b002400684af1ed612d4250922701c625a2006c0090032489c005875d095e3dac2d5852f09da149c271892d087a10341f3800d1b761d043db808100f2003a040c4b3095e1be48a040198102489c00c800b0eba00242578f6b0b5612cc27681f30e021d14046825f07ca0d2465b8c0d18ce30c462d868d0bfa0e0a046c52f096a149c1f3808d094210f2040d2270032002c3ae8009095e3dac2d5852f0966149c27183b7085e07cc20684fb08ae1c041d3816104be027c65b8c0d18c630c462d868f070501e63b08c688033489c0048253008e006487081f320d5003627784e3035e0334004400b895e00247b585ab096613bc005800d204a489c04087010df20c0403c4081801212bc8128f6b0b5614c425984ed09de489c04084d10a56001c39b86ff19020c040f98e391cfa33dc2f285bf05da0cc40788b7905ca2ff2006c00b0012011c2578f6b0a5e12d427584ed09c6031c1fd800d244e1344360891704ea128406b800700ba04b404591271b7626ac16886e908ba03c46128bbd182608bc5fe400d801212bc27584e3018e0fec7b584b5244e003425080e381160352006c00b001216ac25984af0e020c047b580c7244e14bc293840d18ee2d3401884b1001a2e62063c00b095e00247b583e709de031c1808e390871031e00484b506da002491384af1ed60f9c2778e3901a901e63ee80d4801b12c43478b96801712bc0048f6b0a6214bc276852709c6031c3a0800b0eee489c006896900f210343db8c6518d231ac60787250d162da2006c00d018e13b42718741001614c42938777244e12bc0048f6b0a5e) (ReplayFast.packedGroup 6 0xf8489284f7052a0c9c1a88a58805b00a46b8800d00723624011801519ce02cc0168d6504a6439c07283c707ce379c6ec858920ca289c44d402d99ce35c430980230b66210a014c02d00523592016c00d04ea334c01c8d890046193400a825321ce03941e383e71bce045c6ec858920ca220c40e894f0516339a014c00d04ea334c6c480230c9a16cc0168ce7023640d40148259022d00b6006802d1d0620546c480390046193400a80590552045c12c9088805b36242d98db9004634e48308dcf051e339a014c023002a265a011cdb9001a00a401f8d89004608a432680151882093412582331bce32846b282750b46420487382a10a2e064c1f1832909ed00a66c4800d002a06f40148ca11b7209341198de71aca47742d190810b7e0a240c982c30089008e0118ca1005303046c440238452003400a8059007202946c480af1bce0fbc0068229004636240578de704ea0096006801500724424005818d00b2029428b864d1882167c5d183e307d63e940b684f72402355c15e815d08161af41b940239b1206f414580eb1ac900366a0800d005200b40128ca100b20a1c1148cf50046379a019cca11f8a002a016c28704fe3624014800d1a821934145828f1aca373c01687ff1d061fcc40a81e1055237643318116805b36242d98d391b7100a66a08db9005208fc6c44029801a00a46508db9006601646a08015005a3424017827f0092012c90581f11bde165c6ec83eb204a00ec05184c7018601360c681b0809737843fb87ef220e006c0ef81391b11012613f8d41005a3424017800d005232846dc803300b2378432680151bce31cc2c585af241215f43fb87fb06121f8444185dd078e0f2c6ec803b0b4e0ed405180c3096e067c0a7816a805b36e401687f104fe00a46508037001a00cc02c828b018635940a781571b4e0c3c10987ff009239642b2402d805232840068db900663a0c13f828b1aca15f401b8db9001a00b417f8da70f563622016c059022200b2024c1ed1a8100ce02c8d4100ea0bac684803702ae00b6061800b037100a66c492271bc204dc013c015072500366a08ce71b1200a46508241001a378422386871952206440a87f511022a3c821400d99ce36240148ca1024235041208027009a0a1c006819f00ee1f343f9802c801b339c6c480291942048400a8371001900b64c481e11bce198c6ec4029805a00a433d828704fe02f46738d891a82005403f8de704862d5c0248dd8805b0a1c13f8d8919ce193400a8de1024e111c01691a3244e2702016c0bd002a3ee2014c28704fe02f46c48ce70c9a00540148de1024e111c34389d323463ee2014cd890c9a00a40168257022e489c019404999fe0782019cce7002a048c4e3402d805208a4143827f017a339c6a080151aca014c0164029850e09fc05e8d8919ce350400a80291aca014c115802da0b21ffc3f981e116ae3762014c2871b12339c6a0864d002a24dc6f381170486266a012c2451b7100560168103002a09fc0128117006600a46b2828915ea2a6c1d54029802a3504143802d1bda362401286871bc205046508027022a00a2019c0151a8200b40128117050e37b46c486871bc2198c6ec859702823284120810319ce013408a825b1a82009c10c8db9035201dc3e687f303e234dc03a82eb11ae342200ac1031b1200b400a8d65053e03ac0818ce71b1200b46f690611d06205413a8a8919a5005600a80330092012c0328067a44e29aa032c0330206108a025ccd30206339c6c4802d1bda005408a8687022e378412a8be5078e0fbc65087f91b51012601981bd0512362402480c1194101260818039075500ce6c480331bce02bc0168033022e00b46f68d890206339c08a827520ae35c2019c03f005a37b46c480151882033412a859f0b7e181491380d30a2a37c439a8033198e29ac1d8868707be3782019c5151b12310439a8db9198e092c1d883ed194100b6019802d1aca0a340de803f02060a5c1d54033805a3594146827e805b36240818ce7005a01246a0828701ba11140138033194240646ec40498206339c6c48115009232840a1823504ea16d46b84049805a167c0818015188247746418259106a021c1f889af029237c41dd8737020e05640a98306805b379c6c4810319ce209c7418815046e4172014c371046a013c2e34025899a00566c4802d194200546ec80491bc20f340148025022a040c6738065009637c2032cca1009a37646f083cd0052379c355824f123e0a343e58d710fb609e2025c04d0d3637b422380c1123e1f2c3ed80f4809300546ec802d194201bc24f807f1bce0f3c6c4824f244e298200ac02d194203cc6f38d89049e0124012806f00e204546208db902120054025806700ca04b46f0813f016a350209fce651ed6065c2b5412d9b7201240168ca100de127c545922707424262084c0410212422c11386ab0ae2127c1d941098082042413f80bd003e0ec42f380f71c2244140188387093e143c26492270582056c19586ab0b8a0e3a084c0411cca3a0406983bb093e065c16083b1040a1aaa079c103005a01fc0a540c1849636e2024c02d004a01240de828b028d0126038849f1cca0a1a016c025005a01bc24f805d02820a1c2079230805b03040128071022a378435585bf203242046ec830b01e6334c14381bd084200b401c843b23ba)))) (q (q (q (ReplayFast.packedGroup 6 0x161403e864d10e2038c0c7878906fe1d442008013011a0b1422f8359003902364fe807f83f6404203ed22706fe01dc3cd858300f6161438580150a12013c26685d30ea21e6438b807d0c12234c75a87270b221b0c14281f3202101f6913875106fe1e6438b804f1442010c2538393002a00b41dc804500f601dc3cd8583099a01d41ed86d701c63f1491388bd021e13d42c282cf091e0a1422f82b51b4a07d409a81c08087489c00a8a21005a0ee4027804506fe01dc3cd858300f6161438584cd0ea246240718fc5067e44e40c4887101fe234c153864d072a18240d0879908260f6c2a984e709ea1c6c10d806b099e167422f804304c101ee91380770f36160c00a804f099a066c3cb864d1442011403d915500a101ee9138a21005a2bd41c98c9310b23b9a03bd227009e1d4403a80150ede01dc5af8553145e01ec142816f244e16142668583056a174c6d7407780ee013c391807b0ea2005426685d30a56489c1d78df900362c3203dc7511f1e2a0203bd2271e6e160a027d22700ee013c2c140778036489c00a85091db201d4655879d15ba2ca420b870b16722c342a682f9157a18d416a851d0a0614a436186e305e619742f088df119a1c6c80e807d14d2067435484650b960f64396806b1ed20cda016d227005901d6913801b160501c62d2864680df063c28c8711186e3734253914f08a6149429c8cfc80cf1c441bf838b094e3732032c5fb03e6098202bd227013100e62eb8489232900be01a8039050d00869138562802b489c0174011a0220232001d2270006178c02b80110afa012c0108365002a158a010cd8d191e351a00ac2d505a609c42244003a44e005416a8199244e005426f8057002219ec3918d8d1bd6351c12180211ae6000c6f9866d0d3241346f2401580221c8c00a922700cd015e91385fb00ae0194033c6a90cce1984224819880cb489c02b82d50331015e2fd8229002215f433d87231a8e36346f5801508b2139426c86e5004235cc0018df30cce2a1418b817f05c234341e182f71be9000e2c58e471136227472d87f320ce000c73c40218b1609cc66a866904621fec6b48883051a391c6f940159bd6351c2c58d8d0cf609fc354828d052635a43328cea802319ec01080110d521ac433386610892015c0de806703ee110c37280651b1a00146b98167002a04f46754067804219ec00886a90cce198422480570a6e099202bd22704ea0a3414981991b1a37ac66a8d69132233aa008d227004215f42fd85e30a7a25c488c8271002211240cc82ee80a7489c02b4021a44e0b54391845904f609dc0338199221e00e40108e8104ee09ec33d8d8d19aa35cc6ee8ca5016204ac029819f00de1a543518df31bca419c210834e80df32946f58865049e2d52029d10f0afa014c0b3837902060a8434c857480cf489c375867b04521b940328d8d19aa059c6b981151e8a040c0a880b120760aac6758dd31be6205470582971ad10196913819880a7489c1a08dbc809f0b5453e81808097489c0284049a44e0552022d22706c100ce2c185d3005f006c58d402d80362cd2015c27d086609fa014c75109ae1b8c37983770209009e7e285b70755009606e8166804705ec0be4015845215fc283880d194a395c129825917990006000877b0cf60014335828704fe00540118029004a0a3c015855b045a00b40138d4318fe183c25240278cf6009c26080330fe21d1c6c54027994631ec30785b3005e009c32a40338cf6013c26087f10fe63a0c40b906f112e08441558df31ba237a4189813717e100b6116867b1ad2359c6a78d17190a183c2608c990fe21fcc44088170cb219541558ca708da1a9c6b040258ef60a8c3c38d8d1a8e35a41158024805709fc1478973002900a600a81ef0cd609fc144828b050e008c4b7832e802b19ac1438015004700f45114015a44e26c45118287006a1f1c24b4001850e000413f828f051619ac138801504ba00d451140158be60f1406a400184fe19ac14382290ef619ec0028015051200940008d8b19d2359c01183c91bd1008e11485fd0be61a9c6f183d7082a107c7ac8dda800308a433d860f0046336c66e85b301ce19540008027890222c2011c60f045219ec0118d4f004e35843538ca70caa22042414027824e111c2b482aa804b37cc6758d690047014c33940158cd622f43cc853903a500360788dbc800b489c0138d89001a00146f68015052609fa00ac0051bda0a4c0118015000a37b46f8869f1f7606f421882991aca0a6c20a8025005600ca012c023000a37b46c48835026a3282011cc611b1100360918ce6800b00a46f0800519a604c49138026800b00a46f08023001a09d46c48d710d0e0014673812720ad00160068d8904ea35c40148de10d0e008c3268005194200946f386ab00ce094c6dc80491ac90096006802904b20092002c00d1b1209d46b8861300523784343803f004604dc81d82ab0006001440c88150f9e396c254807b04d235941e882950b6e379c1a8825517460b0456840298052489c6508d89026a009a014d227001a362401180291ae201146b2802d04b2379c6dc8049895220541b7402d808a359401680591b1200a46b88613037a003401c864d10ea33d41e383e71bce045c6ec8589072101160068029037a00b400580590072008c00a8c4104a6168c8738517031a) (ReplayFast.packedGroup 6 0x9c1f480070276021c009cf630775001e01383e9099a012c00e8005008207a401f8a4b019a001c06985bb08120f7c00c868d00250106013804b003a0104274805100ae08b42df806d101645bc78c81ce8083012c022806109ea010411640618096011401383d3003a09fc116828b00820754194878b200101165e78b7b04822ffa020caf5198d009e39a8739004e00f609d8f63006a034c1dd840913c6061a013c7370e6a1ce4266804b003a00147b0802703d200fc2cf83ad01a6102401e80190d1a004c09e8f6300d2018c0ba40139b6a004c056403d97ca0a540b080071406052a013c04b04fe08b42ed828b01ae009c36a81a305ad009e184803d0512009a00ec87f0082007405b81a702960114025822d10421ce439b8735080a176c2be8309060a00f44818027095e0c8c663404581ea007600e804502cd01665118054808b21fc078804b02820104022802b1ec634f41dd822b00ba3582022c1411b0a00ae7b180d3028200d41dd8409010e017c0e790f5008900760258035008203c443f84cd0056050404d8015003a166406d82030b7a16fc3a98461008900762eb8ddf08fa0072015c04b008203c443f81a701e634a467080bb024a09cc0158d84808303c443f8041009601842ad8ba92056145c27d84dd09a203cc26680c7031e2ffc02c84431e3e038a030c06102cd03ce0d382a50999016602c8d8480c309241168061210a3cbc41040599a42016467a80f31b0d0106078887f027604f40208015086a0c6474a85bf01fd010609d887f008203ec07fc22d009503ee09d813d07ee018457a9084808304ec43f8041009608b42db82951f8903d643f8249009503c635080f501e2012a07ac87f1a42361c02580f3848e35e2078c6a101e21a8443f8d3f049a34c2078c04b047e090c6db40eb9b6636d41e58db681cf36146c383cb1b0502567b184ca80ff0ef400a407b812a01f403d848b00fd03969138150801b489c00640e3a44e11d206fd2270b09035691380f0812b489c04a40c3a44e11e2060d2270af502d691384a28167489c1ea40b1a44e0cda057d2271211028e913861a8133489c4ad408da44e256203fd227165501f69138b2880f7489c4df4077a44e2cd2037d2271605019e91387b080ab489c3d94051a44e1ed2027d2271691010e9138adc806712bc0038e6080071e9c0eb80028063489c00d8b48805b026c00a40138472092c6a84011889a0052000d2270022012c0bc80330026005401085850002150401881b70bb20cf4576848708de11ec1c9802d12ea0122018c6fb0065000601980010df606da000d227002615ec0bc85850022012c01980150a1217643858f0b067a232c00080e31846062451d89b115f200b2000d22700ea004c2bd80210a9e1d2c00a850902f21614008804b0bb23c2c4668c970ece188419e812f16721c2c49786c3006200cc6a28da10aa239948c480008063489c0bc801300420044025803300ea005414286eb00aa06dc2ec87848023489c0bc8033002601d400a8011050a1bac0db85090b2200842c2870b01f50046913801300860dfc0bc8033009e13cc27a8195031e19ac3cc8757078a0b3c7f0838103f6004413080310dee1684017817c809f05e4019801300ea013c1d281b700a219ac7e281d10a721e6427387050e2e0b3c91380391b62367c1aa8d6f03a214b40108585065a0c6c0d0828b04361df41be4039a44e00e2028c013006609441d2885b1445013e2f985fb078a10ac34d86a10f321c5c0f9801104fe000414386f9017a10b47e285d08087006c2bd4033a44e004c03a837f02f216140218051050a00cc8c480e31f8a0b1c4874033a44e014402785cb00ea004c510804502f200cc021858502ce01bc14e87be80a3489c2668015009e175c02885cb00ea004c5108045006605e4021858506fe01dc253806700de36d41898d61037e1c443ab86df0f321d0414c89d880ef0dfc08080770eae1492037ca21094e01bc6da40778e220dfc0818101143e104c225807f043901be51084a7011a019a027d22700ea004c510804502f200cc02187110b0a0dfc027804b00ee01ec03e833b01c6462403784a7011b0c346d2407d9b6e30946de831b0e72331a03bd22700ea05e42c280130066010c027807700961b7c0b48db70f7e0cec071407b86fe06fa03bd22700960a1415a83351b6e367c0b482c8809f489c03a8015099a004c0108a21008a00cc021801b0a9e1c4401683b906fe01dc0f787990c9a148c310804f0ec901de009802100ea288402280330086153c1bf874b00ee236c47288330fd601ec22584850206129c6ef407b83e606ec18283090566057c1ad81cb04c6032429f40778026008403a84cd0086153c3a58faf0ece0124310804f81be288a021c363004100ce91381790b0a2884016804506fe004c01084cd002a1edc2c180330a121c2c021857b033215048f284270d8615cc0ff90108087489c3db8057188e374c6de806b062a138201cc585067e038a00ec0dd0091004e91380770f36160c03d85850e160054284804f099a174c510802d0772004c0258f0b030a234c0718609231200e41c94013a44e288401680770f36160c03d85850e16013c266801500860e4c03e864d00260a142c88eb51196234c776860911761a4a009d227002a2884016804f099a01dc3cd858300f6)) (q (ReplayFast.packedGroup 6 0x3e00080c0800b076403c80010042004c00a80df0312067c00b8075018201b40428a23009200c400780cf136a0194025833b000900560cf8053012d004e0ec8079002a012c0008021033e433406f80c103120cec002867b003200dc02c8dbc800b01d40dd80df00f2012c2a7808d0132133437d803101ca3c6c33a858111da23bc15b88db148a20b44ca91b908aa004c310858d0c22098c1078895037a203440c80050f1e0ab4671401980f201d486680df0002008400c8049136a241402788db144202445118eed00ee19343e1805a80330004010807900ea1d2c86680df06760624060806b010a022c232805f0102175c03b882b0fce124c8408163009e32f42be81fd144500560ec807900f601c400a806f003100560008f631446007c067826f0a7d00060cf807500a601e48668f6301be01fc018802f0e9a2aa447787e5007606dc001805d099a0054000804b00f601540388493003e01dc137806f08210006035818900f23d8c0cf833b0a1606ac02d80410a02089404a801f0f4a0734137806f23660004813401580ea01fc017803b036e1ba40cf805300f2433406f8031155223b44308f63002e021c064806d010a01bc2328049035a007c78c827b0c4210a47618395002a012a01dc19f00a601e486680df00ea01fc0188aa911de20b43f2870d01ca00bc0c4850d007228f40f5803b063e172c10582b3060e057c0d5806b047a151c025407f833e014c03c90cd01be3cdc76d8a210122288c0db84cd00ee1934036887100b6005a02ec15f02ca3aac3d2403b8d861bd476a87a4802b153400184cd00ea1d340dd90270f4a12b40c5872f0076005403b404d82da013200ac07f00ba005204dc0850571025e03c90cc812301e4048837f1e7101a60c7809080c701a4031818f00f20252049c02d036902461bf807903a9023e0a681a6811705240d340878296069a02fc05f034d017602e81a680b7016c0d3405580aa069a020c041034d00b601681a6810b03740d34083893a069a040c491034d01ee04881a680f3040c0d34071810a069a037c0d3034d01b606c81a680d3020c0d34063811e069a011c4d1004501861e383b4802b0fd400a405f8936005202ec4950029016e049801480ab027400a404587460052020c087002900fe0458014807b025c00a403b8a2a0052019c54f06ad00be00d80fd0af900960948c9080171aac0554001804a002c01d80010711009649d8e89005e0f741f39019008a143c26d84f1008206dc40f82d502ce027404384cd009603541cb85d521d200946df402f9d1200ec26d9015127613c4005802f0eda03dc3738145007a02cc019403d8a1e12bc1df40339b7a34ec68282f10af900be2878fe505be0b5c0ed82828017406401d85ab00663dac732903d202a143c1ee802f09e20b5401e800b007e0104059804587fa066c2b540418dce130a01fc2d50a1e00fc2b580410eda01ec6e240418a3e135201fc4f1070a069c13d811d05aa155c01f8dbf1b8a35ec3b5876d0d0a13546e18e19018900fe16a807a8017069c13d81f301424424005811c807b00bc13b827b1cca3dac01d85ab202a40f404e80871a92080426a839701f20522017ce651ed616ac01d802f02ce0274043820702e20eea017ce651ed600ec2d5903d037a059c04e820702e215bc0a4402b9a520432013c5170029004e037804f06d6473a000c28701ba036413f80bd028240ac00984cd004e03840158409035a02542968539010e000405784691b2900ae009828701ba40ac0154027850e09fc05e80d90079004e143827f017a036401e828701ba40ac13f80bd0b820104013828702821ab401f827f017a036402a8013010e016c02287691d9e146c0174013850e0374815801280ab037481580d900aa179c1dd4055810e011478c81ac808b00040334041807e009c143814104fe03642fd85f9014e016c02f80410d5a1cdc39a82e3130a240a020c0bd007900fe143814104fe02f406c86ab007b10240d24027850e037481580d90106001a007c055001d0096061807d08d601da011c39f0aaa1dda00ec4990029005e0a18119034d002e221807107fa0352003c18f012900160b380050096001c0a086a7043d001e012801701d2012c005801d043e034c204855b012a021c02e80150a22039c6ae80eb000e358a00ec01d0206052a00ec04b0016034c2048025002e03a4002869b0ab6012c00580272106029a00bc005003a1a9c00b401d8096002c0698249193e156c02e80198812025200bc04b0016034c204804b003a002c13f80190ab6009c0538017005e1ce428d81cf000214b429c806715ea1ddc7678023010100be2ad83ab039e00f419285330e6a11fc03c4027810e025200cc22d0516052a005c005003a00bc01f8249045a09fc353828b16e5001e126823b1a9d00160028007003a059c0c7800b1c4e290a005c18f006a002c69480950a5a14e40458001015d002e01a80b90016245c5d48fc507c60fc41f680a308e100160258007034e1334152801d000a006401a8167031e009c045809500163f146c3829b0cfa362a013c007003a001402584cd0032059c01a8015014a00045d485d700a201546948c3d0a32064478c4019834e0a9405b8d870cfa009c14c8d8a800f13340038018804f1a2c645823d1a9d006600e80050096087c0a08132800f) (ReplayFast.packedGroup 4 0xda4021877f067a23b447788e910f622142e583ff1546002c21b86c30cce011401140058022006c027800f001a152427e801500ea06ec3a6802f0052000c14081b7044a1564579836900861dfc47688ef148a17844428013000900a602784cd003234a439f80ed0226010c2278076803313441658f190dd2014200ac4d10022006c027800f001a152425b84ad010a005403a8287099a06ec3a68831010a1554268809b087e119404083ff030601da00ac4d1010a0a1c00a80830b56011c04780610059004600d8f37036e3b6c266800f001a00642be818f06fe28841128069005201dc0b9807d023e004200cc00f001a3ba48c986cf0bc2010c46690d52276012a00ac0830135004e0f98a5506ba0b4a007c00102190036000810d00361e94289801310a205dc0f189a7004206dc0c7809f035e0304031800f006203940338c35001a1b0c01a8ebb20c5003e0c7800e8027063c03a802f001f0dfc5f68a22801b032c68681c319a900167be804a8003076c00080c1001a00140db8001033e076403c800f0026015c038807b1b7a02c41bc80ee802700340ec800f000a06dc0cf8d8d045219ec15788191cae01e46758013061608644938d68802700e46de400f800a0004009400d83b2003c0028001033e01e4866800d0027031c033866b0121))) (q (q (ReplayFast.packedGroup 3 0x63c0398e3a8007006c0008021001e063c0ea90cd00ea0da41bf8043005e013c55488ed0fd2291464b80328003003c00680010022006c027800300fa00140c78075001643340158043155223b42f08fa105e6057c3618e3b04d5002e00d8005000601f4006811300f2047c03b4005801e009c0018011031e01d40178093031e027c0138005231606bc0b9906306b2005a002c18f013e009c01e803f0015000e03a800f000a009c2688011031e027c0178003003234a4087854b0017013400f4003801e0014013801b002200bc044804b009e1d340dd855509a215740068549095a000c140801d036e08942ac84ff15e6) (ReplayFast.packedGroup 2 0x84002857d06ca0034369815f0616003c08580751cde288c0348677056a00dc0124005801e000c013817302da0d647b0803f000d000e00180790006003427e80010042003c0ee811300ea030403b86cd0e9611cc2be8005036e1b2c06888db11ca2384656885d110a3a8c025862908ce013c07280b4800b)) (q (ReplayFast.packedGroup 1 0x2c0188075000e001400080210cea2aa415988ed01520c1a005c00f00060dfc013820c800f003c00180270002008400d857d017e0dfc10640058002) (ReplayFast.packedGroup 0 0x780010006009c00480de8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27050 : (runProg 6 (evenMask 217) (s27050,get4 s27050 0) p27050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h64 h78 h79 h81 h87 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u81 81),(R (R Z5002 u32 32) u93 93),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u45 Z1892 45),(R Z6462 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2675,Z7835,Z2675,Z2675⟩⟩,⟨⟨Z167,Z3735,Z167,Z167⟩,⟨(R Z1144 u88 88),(R (R Z5432 u22 22) u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2064,Z6787,Z2064,Z2064⟩,Z2844⟩,⟨⟨Z333,(R Z4012 u32 32),Z333,Z333⟩,⟨Z1353,(R (R Z5711 u32 32) u93 93),Z1353,Z1353⟩,⟨(R u43 Z2246 43),(R (R Z7248 u92 92) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2997⟩,⟨⟨Z509,(R Z4696 u112 112),Z509,Z509⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),Z6018,(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2518 113),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R u87 Z979 87),(R Z5042 u112 112),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1956,Z6526,Z1956,Z1956⟩,Z2734⟩,⟨⟨Z188,Z3799,Z188,Z188⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5471 u22 22) u32 32),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2096 u112 112),(R Z6852 u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2877⟩,⟨⟨Z359,Z4096,Z359,Z359⟩,⟨Z1385,(R Z5759 u32 32),Z1385,Z1385⟩,⟨(R u45 Z2307 45),(R (R Z7425 u88 88) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3047⟩,⟨⟨Z573,(R Z4801 u22 22),Z573,Z573⟩,⟨Z1768,Z6102,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z7695 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3604,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5323 u22 22),Z1001,Z1001⟩,⟨Z1995,(R Z6586 u94 94),Z1995,Z1995⟩,Z2778⟩,⟨⟨(R u65 Z231 65),Z3842,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1283,(R Z5614 u32 32),Z1283,Z1283⟩,⟨Z2176,(R Z6905 u88 88),Z2176,Z2176⟩,Z2942⟩,⟨⟨Z392,(R Z4476 u32 32),Z392,Z392⟩,⟨Z1427,(R Z5778 u32 32),Z1427,Z1427⟩,⟨(R u45 Z2332 45),(R Z7457 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u14 Z677 14),(R Z4861 u32 32),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u107 Z1819 107),Z6206,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),(R Z7755 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5373 u32 32),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2047 u111 111),Z6677,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u87 Z2817 87)⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1315,(R Z5669 u32 32),Z1315,Z1315⟩,⟨(R u43 Z2225 43),(R (R Z7109 u88 88) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2978⟩,⟨⟨(R u14 Z466 14),(R Z4580 u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1526,Z5827,Z1526,Z1526⟩,⟨(R u49 Z2490 49),(R Z7533 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4944,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1870,Z6386,Z1870,Z1870⟩,⟨Z2654,(R Z7783 u94 94),Z2654,Z2654⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z934 u81 81),(R Z5012 u32 32),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1918 109),(R Z6478 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2679,Z7843,Z2679,Z2679⟩⟩,⟨⟨Z175,Z3758,Z175,Z175⟩,⟨(R u87 Z1185 87),(R Z5440 u22 22),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2068,Z6812,Z2068,Z2068⟩,Z2852⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R Z4032 u112 112),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5715 u32 32) u93 93),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2250 43),(R Z7261 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u43 Z522 43),Z4732,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),Z6046,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2525 49),(R (R Z7656 u88 88) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z5048 u112 112),Z989,Z989⟩,⟨Z1966,(R Z6546 u92 92),Z1966,Z1966⟩,(R Z2759 u22 22)⟩,⟨⟨Z192,Z3813,Z192,Z192⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R Z5504 u22 22),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨(R Z2101 u112 112),Z6863,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z2888 u88 88)⟩,⟨⟨(R u16 Z364 16),Z4112,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1404,(R (R Z5763 u32 32) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R Z7434 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u16 Z582 16),(R Z4812 u22 22),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1772,(R Z6130 u92 92),Z1772,Z1772⟩,⟨(R u113 Z2557 113),(R Z7703 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3303⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1005,(R Z5342 u32 32),Z1005,Z1005⟩,⟨Z2008,(R (R Z6598 u64 64) u94 94),Z2008,Z2008⟩,Z2782⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R (R Z1302 u81 81) u93 93),Z5623,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2198,(R Z6950 u94 94),Z2198,Z2198⟩,Z2952⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4515 u32 32) u93 93),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R Z1434 u32 32),(R (R Z5782 u32 32) u112 112),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7484,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u14 Z688 14),(R Z4865 u32 32),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1847,Z6226,Z1847,Z1847⟩,⟨Z2626,(R (R Z7762 u64 64) u92 92),Z2626,Z2626⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3686,Z139,Z139⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5377 u32 32) u112 112),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2051,(R Z6698 u64 64),Z2051,Z2051⟩,Z2821⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1320,Z5681,Z1320,Z1320⟩,⟨(R u107 Z2230 107),(R Z7142 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2985⟩,⟨⟨(R u14 Z478 14),(R Z4604 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1572,Z5869,Z1572,Z1572⟩,⟨(R u49 Z2496 49),(R (R Z7538 u64 64) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3185⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨Z1877,(R Z6410 u92 92),Z1877,Z1877⟩,⟨Z2662,(R Z7788 u94 94),Z2662,Z2662⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R (R Z5016 u32 32) u112 112),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1931 109),(R Z6493 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u87 Z1189 87),(R (R (R Z5454 u22 22) u32 32) u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R Z6830 u94 94),Z2079,Z2079⟩,(R Z2861 u64 64)⟩,⟨⟨(R u79 Z344 79),Z4048,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5745 u93 93) u112 112),Z1364,Z1364⟩,⟨(R u107 Z2271 107),(R Z7286 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z547 107),Z4749,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6062 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7674 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R Z5315 u22 22),Z993,Z993⟩,⟨Z1982,(R Z6562 u92 92),Z1982,Z1982⟩,Z2769⟩,⟨⟨(R u1 Z200 1),Z3821,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z5600 u93 93),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6872,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z368 16),(R Z4276 u32 32),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1410 u92 92),(R Z5767 u32 32),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z7444 u92 92) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4834,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1779,Z6162,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R (R Z7733 u92 92) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1009,Z5350,Z1009,Z1009⟩,⟨Z2028,Z6634,Z2028,Z2028⟩,Z2793⟩,⟨⟨(R Z270 u22 22),Z3861,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1307,(R (R Z5658 u93 93) u112 112),Z1307,Z1307⟩,⟨Z2204,(R Z7004 u94 94),Z2204,Z2204⟩,Z2963⟩,⟨⟨(R u1 Z414 1),(R Z4556 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,(R Z5786 u32 32),Z1468,Z1468⟩,⟨(R u109 Z2360 109),(R Z7506 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z4883,(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1856,Z6350,Z1856,Z1856⟩,⟨Z2643,(R Z7773 u94 94),Z2643,Z2643⟩,Z3357⟩⟩,⟨⟨⟨Z159,Z3713,Z159,Z159⟩,⟨(R u87 Z1072 87),(R Z5381 u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2055,(R Z6722 u94 94),Z2055,Z2055⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z323 u23 23),Z3884,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1324,(R Z5698 u112 112),Z1324,Z1324⟩,⟨(R u107 Z2238 107),(R Z7193 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2989⟩,⟨⟨Z495,Z4652,Z495,Z495⟩,⟨(R u79 Z1604 79),Z5974,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u113 Z2506 113),(R Z7601 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3206 u94 94)⟩,⟨⟨Z907,Z4989,Z907,Z907⟩,⟨Z1883,Z6426,Z1883,Z1883⟩,⟨Z2666,(R (R Z7793 u64 64) u94 94),Z2666,Z2666⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z967 87),(R Z5020 u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1946,Z6510,Z1946,Z1946⟩,(R u113 Z2718 113)⟩,⟨⟨Z184,Z3774,Z184,Z184⟩,⟨(R u87 Z1193 87),(R (R Z5467 u22 22) u32 32),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2087,(R (R Z6847 u64 64) u92 92),Z2087,Z2087⟩,Z2869⟩,⟨⟨(R u16 Z355 16),(R Z4081 u32 32),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1369,(R Z5755 u32 32),Z1369,Z1369⟩,⟨(R u107 Z2278 107),Z7405,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z4794 u112 112),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1745,Z6082,Z1745,Z1745⟩,⟨(R u113 Z2549 113),(R Z7679 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5319 u22 22),Z997,Z997⟩,⟨Z1991,(R Z6574 u94 94),Z1991,Z1991⟩,Z2773⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1275,(R Z5610 u32 32),Z1275,Z1275⟩,⟨Z2169,(R Z6891 u92 92),Z2169,Z2169⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z373 16),(R (R Z4352 u22 22) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1417,(R (R Z5774 u32 32) u112 112),Z1417,Z1417⟩,⟨(R u109 Z2327 109),(R Z7451 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3095⟩,⟨⟨Z618,(R (R Z4849 u32 32) u93 93),Z618,Z618⟩,⟨(R u43 Z1789 43),(R Z6186 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2602 113),(R (R Z7737 u92 92) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R Z5363 u32 32) u93 93),Z1031,Z1031⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,(R Z2811 u23 23)⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨Z1311,(R Z5664 u32 32),Z1311,Z1311⟩,⟨(R u43 Z2212 43),(R Z7030 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2971⟩,⟨⟨(R u65 Z446 65),(R (R Z4569 u32 32) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R Z5823 u112 112),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7525 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4896 u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1863,(R Z6366 u94 94),Z1863,Z1863⟩,⟨Z2648,(R Z7778 u94 94),Z2648,Z2648⟩,Z3378⟩⟩,⟨⟨⟨Z163,Z3719,Z163,Z163⟩,⟨Z1131,(R Z5392 u112 112),Z1131,Z1131⟩,⟨Z2059,Z6742,Z2059,Z2059⟩,Z2834⟩,⟨⟨(R u79 Z328 79),Z3997,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,Z5704,Z1330,Z1330⟩,⟨Z2242,(R (R Z7229 u88 88) u94 94),Z2242,Z2242⟩,Z2993⟩,⟨⟨Z505,Z4668,Z505,Z505⟩,⟨(R u87 (R u79 Z1615 79) 87),(R Z5990 u92 92),(R u87 (R u79 Z1615 79) 87),(R u87 (R u79 Z1615 79) 87)⟩,⟨(R u113 Z2512 113),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3210 u94 94)⟩,⟨⟨Z923,(R Z4997 u112 112),Z923,Z923⟩,⟨Z1887,Z6442,Z1887,Z1887⟩,⟨Z2671,(R Z7826 u64 64),Z2671,Z2671⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z931 u81 81),(R Z5006 u93 93),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u45 Z1898 45),(R Z6466 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2676,Z7837,Z2676,Z2676⟩⟩,⟨⟨Z172,Z3737,Z172,Z172⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5433 u22 22) u32 32),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2065,(R Z6792 u64 64),Z2065,Z2065⟩,Z2846⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4020,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5712 u32 32) u93 93) u112 112),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2247 43),(R Z7255 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2998⟩,⟨⟨(R Z510 u78 78),(R Z4700 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z6022,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7653 u88 88) u94 94),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z980 87),Z5043,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1959,(R (R Z6533 u92 92) u94 94),Z1959,Z1959⟩,Z2748⟩,⟨⟨Z189,Z3800,Z189,Z189⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5472 u22 22) u32 32),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2097 u112 112),(R Z6853 u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2878⟩,⟨⟨(R u16 Z361 16),Z4100,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1397,(R Z5760 u32 32),Z1397,Z1397⟩,⟨(R u45 Z2309 45),(R Z7428 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3052⟩,⟨⟨(R u16 Z576 16),(R (R Z4802 u22 22) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1769,Z6118,Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3608,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5324 u22 22),Z1002,Z1002⟩,⟨Z1996,(R Z6590 u94 94),Z1996,Z1996⟩,Z2779⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1284,(R Z5615 u32 32),Z1284,Z1284⟩,⟨Z2177,Z6912,Z2177,Z2177⟩,Z2946⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4488,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1428,(R (R Z5779 u32 32) u112 112),Z1428,Z1428⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7458 u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4862 u32 32),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u107 Z1828 107),Z6210,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7756 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z5374 u32 32),Z1042,Z1042⟩,⟨(R Z2048 u111 111),Z6682,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2818⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1316,(R Z5670 u32 32),Z1316,Z1316⟩,⟨(R u107 Z2226 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2979⟩,⟨⟨(R u14 Z471 14),(R Z4584 u32 32),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u14 Z1529 14),(R Z5838 u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2491 49),(R Z7534 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4946,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,Z6394,Z1873,Z1873⟩,⟨Z2659,(R Z7784 u94 94),Z2659,Z2659⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R Z5013 u32 32),Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z6482 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2680,(R Z7847 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨(R u87 Z1186 87),(R (R Z5444 u22 22) u32 32),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2069,(R (R Z6820 u88 88) u94 94),Z2069,Z2069⟩,Z2853⟩,⟨⟨(R u79 Z341 79),Z4036,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1360,(R (R Z5716 u32 32) u93 93),Z1360,Z1360⟩,⟨(R u43 Z2251 43),(R Z7263 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 Z532 43),(R Z4741 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1678,Z6050,Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R (R Z7657 u88 88) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5049 u112 112),Z990,Z990⟩,⟨Z1967,(R Z6550 u92 92),Z1967,Z1967⟩,Z2762⟩,⟨⟨Z193,Z3816,Z193,Z193⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5588 u32 32),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2102,Z6869,Z2102,Z2102⟩,(R Z2889 u88 88)⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨(R Z1407 u92 92),(R Z5764 u32 32),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7435 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z589,Z4826,Z589,Z589⟩,⟨Z1774,(R Z6134 u94 94),Z1774,Z1774⟩,⟨(R u113 Z2558 113),(R (R Z7704 u64 64) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3305⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z1006,Z5343,Z1006,Z1006⟩,⟨Z2017,(R (R Z6599 u64 64) u94 94),Z2017,Z2017⟩,Z2783⟩,⟨⟨(R u14 Z256 14),Z3858,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1304 u81 81),Z5626,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2201,(R (R Z6972 u88 88) u92 92),Z2201,Z2201⟩,Z2958⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4516 u32 32) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1435 u32 32),(R Z5783 u32 32),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u45 Z2337 45),(R Z7488 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u14 Z696 14),(R Z4866 u32 32),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1849,(R Z6230 u64 64),Z1849,Z1849⟩,⟨Z2628,(R Z7764 u92 92),Z2628,Z2628⟩,Z3351⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5378 u32 32),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2052,(R Z6710 u64 64),Z2052,Z2052⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,Z5683,Z1321,Z1321⟩,⟨(R u107 Z2232 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2986⟩,⟨⟨Z483,Z4628,Z483,Z483⟩,⟨Z1585,(R Z5907 u88 88),Z1585,Z1585⟩,⟨(R u49 Z2497 49),(R Z7560 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3186⟩,⟨⟨(R Z904 u22 22),(R Z4980 u93 93),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1879,(R Z6414 u94 94),Z1879,Z1879⟩,⟨Z2663,(R (R Z7790 u64 64) u94 94),Z2663,Z2663⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u23 23),(R Z5017 u32 32),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1939,(R Z6494 u92 92),Z1939,Z1939⟩,(R u49 Z2694 49)⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R u87 Z1190 87),(R (R Z5464 u22 22) u32 32),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,Z6833,Z2081,Z2081⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4064 u22 22),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1365,(R Z5748 u93 93),Z1365,Z1365⟩,⟨(R u107 Z2272 107),(R Z7399 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z548 107),(R Z4784 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6066 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7675 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,(R (R Z5316 u22 22) u93 93),Z994,Z994⟩,⟨Z1985,(R (R Z6566 u64 64) u92 92),Z1985,Z1985⟩,Z2770⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R (R Z5603 u93 93) u112 112),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2893⟩,⟨⟨Z369,(R Z4296 u112 112),Z369,Z369⟩,⟨(R Z1411 u92 92),(R Z5768 u32 32),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7447 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3079⟩,⟨⟨(R Z615 u92 92),(R Z4839 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1780,(R Z6166 u64 64),Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R (R Z7734 u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1018,(R Z5353 u32 32),Z1018,Z1018⟩,⟨Z2029,Z6638,Z2029,Z2029⟩,Z2795⟩,⟨⟨Z276,Z3862,Z276,Z276⟩,⟨Z1308,(R Z5659 u93 93),Z1308,Z1308⟩,⟨Z2205,(R Z7005 u94 94),Z2205,Z2205⟩,Z2965⟩,⟨⟨(R u65 Z434 65),(R Z4560 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5787 u32 32),Z1471,Z1471⟩,⟨(R u109 Z2361 109),(R Z7507 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4885,(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1858,(R Z6354 u88 88),Z1858,Z1858⟩,⟨Z2645,(R (R Z7775 u64 64) u94 94),Z2645,Z2645⟩,Z3359⟩⟩,⟨⟨⟨Z160,Z3715,Z160,Z160⟩,⟨(R (R Z1093 u81 81) u93 93),Z5386,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2056,Z6725,Z2056,Z2056⟩,Z2830⟩,⟨⟨(R (R Z324 u15 15) u23 23),Z3885,(R (R Z324 u15 15) u23 23),(R (R Z324 u15 15) u23 23)⟩,⟨Z1325,(R Z5701 u112 112),Z1325,Z1325⟩,⟨(R u107 Z2239 107),Z7200,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2990⟩,⟨⟨Z499,(R Z4656 u112 112),Z499,Z499⟩,⟨(R u87 (R u79 Z1606 79) 87),Z5978,(R u87 (R u79 Z1606 79) 87),(R u87 (R u79 Z1606 79) 87)⟩,⟨(R u113 Z2508 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3207 u94 94)⟩,⟨⟨Z920,(R Z4991 u93 93),Z920,Z920⟩,⟨Z1884,Z6430,Z1884,Z1884⟩,⟨Z2667,(R (R Z7795 u64 64) u94 94),Z2667,Z2667⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z968 87),Z5023,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1947,Z6514,Z1947,Z1947⟩,(R u113 Z2719 113)⟩,⟨⟨Z185,Z3793,Z185,Z185⟩,⟨(R u87 Z1194 87),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2088,(R Z6849 u94 94),Z2088,Z2088⟩,Z2871⟩,⟨⟨Z356,(R Z4083 u32 32),Z356,Z356⟩,⟨Z1371,(R (R Z5756 u32 32) u112 112),Z1371,Z1371⟩,⟨(R Z2294 u112 112),Z7406,(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4795,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1754,Z6086,Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R Z5320 u22 22),Z998,Z998⟩,⟨Z1992,(R Z6578 u94 94),Z1992,Z1992⟩,Z2774⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1276,(R Z5611 u32 32),Z1276,Z1276⟩,⟨Z2170,(R Z6892 u94 94),Z2170,Z2170⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,(R Z4432 u32 32),Z380,Z380⟩,⟨Z1421,(R Z5775 u32 32),Z1421,Z1421⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7452 u64 64) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3099⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4853 u93 93),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u43 Z1802 43),Z6190,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2603 113),(R (R Z7739 u92 92) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5367 u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2043 u111 111),Z6666,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2812 u23 23)⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨Z1312,(R Z5666 u32 32),Z1312,Z1312⟩,⟨(R u43 Z2213 43),(R Z7073 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2973⟩,⟨⟨(R u65 Z449 65),(R (R Z4571 u32 32) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z5824,Z1491,Z1491⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7526 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4937 u22 22),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1866,Z6374,Z1866,Z1866⟩,⟨Z2650,(R Z7779 u94 94),Z2650,Z2650⟩,Z3382⟩⟩,⟨⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z1140,(R Z5408 u112 112),Z1140,Z1140⟩,⟨Z2060,(R Z6755 u94 94),Z2060,Z2060⟩,Z2840⟩,⟨⟨(R u87 Z329 87),(R Z4008 u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1341,(R (R Z5708 u32 32) u93 93),Z1341,Z1341⟩,⟨(R u43 Z2243 43),(R Z7238 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2994⟩,⟨⟨(R Z506 u78 78),Z4672,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1616 87),(R Z5994 u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2513 113),(R (R Z7646 u88 88) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3211⟩,⟨⟨Z924,Z4998,Z924,Z924⟩,⟨Z1888,(R Z6450 u88 88),Z1888,Z1888⟩,⟨Z2672,(R Z7831 u64 64),Z2672,Z2672⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z932 u81 81),(R (R Z5007 u93 93) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u45 Z1899 45),(R Z6470 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2677,(R Z7839 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z173,Z3739,Z173,Z173⟩,⟨(R Z1146 u94 94),(R Z5434 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2066,(R Z6797 u94 94),Z2066,Z2066⟩,Z2847⟩,⟨⟨(R u79 Z335 79),Z4024,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5713 u32 32) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z7256 u64 64) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2999⟩,⟨⟨(R Z511 u78 78),(R Z4704 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z6026 u64 64),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z7654 u88 88) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z981 87),Z5044,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1962,(R (R Z6534 u92 92) u94 94),Z1962,Z1962⟩,(R Z2756 u22 22)⟩,⟨⟨Z190,Z3810,Z190,Z190⟩,⟨Z1220,(R Z5482 u22 22),Z1220,Z1220⟩,⟨(R Z2099 u112 112),(R (R Z6855 u64 64) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2880⟩,⟨⟨(R u16 Z362 16),(R Z4104 u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1399,(R Z5761 u32 32),Z1399,Z1399⟩,⟨(R u45 Z2312 45),(R Z7429 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3067⟩,⟨⟨(R u16 Z577 16),(R (R Z4803 u22 22) u32 32),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1770,(R Z6122 u88 88),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z7699 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R Z5325 u22 22),Z1003,Z1003⟩,⟨Z1999,(R Z6594 u94 94),Z1999,Z1999⟩,Z2780⟩,⟨⟨(R u65 Z233 65),Z3848,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z5616 u32 32),Z1290,Z1290⟩,⟨Z2178,(R Z6916 u64 64),Z2178,Z2178⟩,Z2949⟩,⟨⟨(R Z401 u80 80),(R Z4496 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1429,(R (R Z5780 u32 32) u112 112),Z1429,Z1429⟩,⟨(R u45 Z2334 45),(R Z7459 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R Z4863 u32 32) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1833,Z6214,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7758 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1062,(R Z5375 u32 32),Z1062,Z1062⟩,⟨Z2049,(R Z6686 u64 64),Z2049,Z2049⟩,Z2819⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨Z1318,(R Z5671 u32 32),Z1318,Z1318⟩,⟨(R u107 Z2228 107),(R Z7131 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2983⟩,⟨⟨(R u14 Z472 14),(R Z4588 u32 32),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1538 14),(R Z5854 u112 112),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2492 49),(R Z7535 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4949,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1875,(R Z6402 u88 88),Z1875,Z1875⟩,⟨Z2660,(R (R Z7786 u64 64) u94 94),Z2660,Z2660⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z944,(R Z5014 u32 32),Z944,Z944⟩,⟨(R u109 Z1925 109),(R Z6486 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7850 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z177,Z3760,Z177,Z177⟩,⟨(R u87 Z1187 87),(R Z5450 u22 22),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2076,(R Z6823 u88 88),Z2076,Z2076⟩,Z2856⟩,⟨⟨(R u87 Z342 87),Z4040,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1361,(R Z5726 u93 93),Z1361,Z1361⟩,⟨(R u43 Z2252 43),(R (R Z7264 u64 64) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z542 107),Z4745,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R (R Z7659 u64 64) u88 88) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R Z5050 u112 112),Z991,Z991⟩,⟨Z1969,(R Z6554 u92 92),Z1969,Z1969⟩,Z2763⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),Z5594,(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6870,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2890 u88 88)⟩,⟨⟨Z366,Z4120,Z366,Z366⟩,⟨(R Z1408 u92 92),(R Z5765 u32 32),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),Z7442,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3076⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4828 u32 32),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1775,Z6142,Z1775,Z1775⟩,⟨Z2575,Z7708,Z2575,Z2575⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,Z5348,Z1007,Z1007⟩,⟨Z2018,Z6614,Z2018,Z2018⟩,Z2787⟩,⟨⟨(R u14 Z262 14),Z3859,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5645 u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2202,(R (R Z6973 u88 88) u94 94),Z2202,Z2202⟩,Z2959⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4528 u93 93),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R Z1436 u32 32),(R Z5784 u32 32),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7502 u88 88) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u79 Z762 79),(R Z4867 u32 32),(R u79 Z762 79),(R u79 Z762 79)⟩,⟨Z1850,Z6298,Z1850,Z1850⟩,⟨Z2633,(R Z7770 u94 94),Z2633,Z2633⟩,Z3352⟩⟩,⟨⟨⟨Z151,Z3708,Z151,Z151⟩,⟨(R Z1068 u23 23),(R Z5379 u32 32),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2053,Z6713,Z2053,Z2053⟩,(R u87 Z2823 87)⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1322,Z5689,Z1322,Z1322⟩,⟨(R u107 Z2233 107),Z7191,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2987⟩,⟨⟨Z488,(R Z4632 u112 112),Z488,Z488⟩,⟨(R (R Z1594 u23 23) u32 32),Z5954,(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u49 Z2499 49),Z7584,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3195⟩,⟨⟨(R Z905 u22 22),(R Z4981 u32 32),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1880,Z6418,Z1880,Z1880⟩,⟨Z2664,(R Z7791 u94 94),Z2664,Z2664⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R Z5018 u32 32),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1943,(R Z6498 u94 94),Z1943,Z1943⟩,(R u113 Z2708 113)⟩,⟨⟨Z181,Z3769,Z181,Z181⟩,⟨(R u87 Z1191 87),(R (R Z5465 u22 22) u32 32),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(R (R Z6839 u92 92) u94 94),Z2082,Z2082⟩,Z2867⟩,⟨⟨Z353,Z4076,Z353,Z353⟩,⟨Z1366,(R Z5753 u32 32),Z1366,Z1366⟩,⟨(R u107 Z2276 107),(R Z7401 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4787,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1731,Z6074,Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R (R Z5317 u22 22) u32 32),Z995,Z995⟩,⟨Z1988,(R Z6569 u94 94),Z1988,Z1988⟩,Z2771⟩,⟨⟨(R u1 Z211 1),Z3825,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1255,(R Z5608 u32 32),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6882 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z370 16),(R Z4319 u22 22),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1415,(R (R Z5769 u32 32) u112 112),Z1415,Z1415⟩,⟨(R u109 Z2325 109),(R Z7448 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3083⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4843,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1781,Z6178,Z1781,Z1781⟩,⟨(R u49 Z2590 49),(R (R Z7735 u92 92) u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3652,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1019,Z5357,Z1019,Z1019⟩,⟨Z2032,Z6646,Z2032,Z2032⟩,(R Z2809 u23 23)⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨Z1309,(R Z5661 u93 93),Z1309,Z1309⟩,⟨Z2206,(R (R Z7008 u64 64) u94 94),Z2206,Z2206⟩,Z2968⟩,⟨⟨(R u65 Z437 65),(R Z4564 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1477,Z5790,Z1477,Z1477⟩,⟨(R u109 Z2363 109),(R (R Z7511 u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R Z4889 u112 112),(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨Z2646,(R Z7776 u94 94),Z2646,Z2646⟩,Z3372⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1127,Z5387,Z1127,Z1127⟩,⟨Z2057,(R Z6736 u88 88),Z2057,Z2057⟩,(R u87 Z2831 87)⟩,⟨⟨(R (R Z325 u15 15) u23 23),(R Z3954 u112 112),(R (R Z325 u15 15) u23 23),(R (R Z325 u15 15) u23 23)⟩,⟨Z1326,Z5702,Z1326,Z1326⟩,⟨(R u107 Z2240 107),(R Z7201 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2991⟩,⟨⟨Z500,Z4660,Z500,Z500⟩,⟨(R u87 Z1607 87),(R Z5982 u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2509 113),Z7608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3208 u94 94)⟩,⟨⟨Z921,(R Z4992 u32 32),Z921,Z921⟩,⟨Z1885,Z6434,Z1885,Z1885⟩,⟨Z2669,(R (R Z7796 u64 64) u94 94),Z2669,Z2669⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3551,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z969 87),Z5030,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1949,Z6518,Z1949,Z1949⟩,(R u113 Z2720 113)⟩,⟨⟨Z186,Z3794,Z186,Z186⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5469 u22 22) u32 32),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2091,(R Z6850 u94 94),Z2091,Z2091⟩,Z2872⟩,⟨⟨Z357,(R Z4084 u32 32),Z357,Z357⟩,⟨Z1377,(R Z5757 u32 32),Z1377,Z1377⟩,⟨(R u45 Z2299 45),(R Z7410 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z558 107),Z4796,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1755,Z6094,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7682 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5321 u22 22),Z999,Z999⟩,⟨Z1993,(R Z6582 u94 94),Z1993,Z1993⟩,Z2775⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1278,(R (R Z5612 u32 32) u112 112),Z1278,Z1278⟩,⟨Z2173,Z6902,Z2173,Z2173⟩,(R u113 Z2934 113)⟩,⟨⟨Z383,Z4444,Z383,Z383⟩,⟨Z1422,(R Z5776 u32 32),Z1422,Z1422⟩,⟨(R u45 Z2330 45),(R Z7455 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4859 u32 32),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u107 Z1815 107),(R Z6194 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),(R Z5370 u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2044 u111 111),(R Z6670 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2815⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨Z1313,(R (R Z5667 u32 32) u112 112),Z1313,Z1313⟩,⟨(R u43 Z2216 43),(R Z7086 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2975⟩,⟨⟨Z455,(R (R Z4572 u32 32) u112 112),Z455,Z455⟩,⟨Z1492,Z5825,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7530 u64 64) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3158⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4941 u93 93),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1867,Z6378,Z1867,Z1867⟩,⟨Z2651,(R (R Z7781 u64 64) u94 94),Z2651,Z2651⟩,Z3385⟩⟩,⟨⟨⟨Z165,Z3722,Z165,Z165⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5409 u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2061,Z6758,Z2061,Z2061⟩,Z2841⟩,⟨⟨Z330,(R Z4009 u32 32),Z330,Z330⟩,⟨Z1342,(R (R Z5709 u32 32) u93 93),Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R Z7239 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2995⟩,⟨⟨(R Z507 u78 78),(R Z4676 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u79 Z1617 79),Z6002,(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2515 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z926,Z4999,Z926,Z926⟩,⟨Z1889,(R (R Z6454 u88 88) u92 92),Z1889,Z1889⟩,⟨Z2673,Z7833,Z2673,Z2673⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z933 u81 81),(R Z5009 u93 93),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u45 Z1905 45),(R Z6474 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2678,(R Z7841 u64 64),Z2678,Z2678⟩⟩,⟨⟨Z174,Z3756,Z174,Z174⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5439 u22 22),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2067,Z6800,Z2067,Z2067⟩,Z2850⟩,⟨⟨(R u87 Z336 87),Z4028,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5714 u32 32) u93 93),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z7260 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u43 Z3002 43)⟩,⟨⟨Z512,(R Z4708 u112 112),Z512,Z512⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6034,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),(R (R Z7655 u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u81 81),Z5046,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1965,(R Z6542 u92 92),Z1965,Z1965⟩,(R Z2757 u22 22)⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z5503 u22 22),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R Z2100 u112 112),Z6857,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2883⟩,⟨⟨Z363,Z4108,Z363,Z363⟩,⟨Z1401,(R Z5762 u32 32),Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z579,(R Z4809 u22 22),Z579,Z579⟩,⟨Z1771,Z6126,Z1771,Z1771⟩,⟨(R u113 Z2556 113),(R Z7701 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z5326 u22 22),Z1004,Z1004⟩,⟨Z2006,(R (R Z6597 u64 64) u94 94),Z2006,Z2006⟩,Z2781⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R (R Z1301 u81 81) u93 93),Z5621,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2195,(R Z6937 u94 94),Z2195,Z2195⟩,Z2950⟩,⟨⟨(R Z402 u88 88),Z4500,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1433,(R (R Z5781 u32 32) u112 112),Z1433,Z1433⟩,⟨(R u45 Z2335 45),(R (R Z7460 u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3105⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4864 u32 32),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7759 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5376 u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,(R u87 Z2820 87)⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1319,Z5676,Z1319,Z1319⟩,⟨(R u107 Z2229 107),(R Z7141 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2984⟩,⟨⟨(R u14 Z477 14),Z4596,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1541 u22 22) u32 32),Z5862,(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u49 Z2495 49),(R Z7536 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4956 u22 22) u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1876,Z6406,Z1876,Z1876⟩,⟨Z2661,(R Z7787 u94 94),Z2661,Z2661⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z945,(R Z5015 u32 32),Z945,Z945⟩,⟨(R u109 Z1930 109),(R (R Z6490 u64 64) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2682 49)⟩,⟨⟨Z178,Z3761,Z178,Z178⟩,⟨(R u87 Z1188 87),(R Z5451 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R (R Z6828 u64 64) u88 88),Z2078,Z2078⟩,Z2859⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4044,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1362,(R (R Z5744 u93 93) u112 112),Z1362,Z1362⟩,⟨(R u107 Z2270 107),Z7278,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R Z4746 u112 112),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6058,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7673 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R Z5314 u22 22),Z992,Z992⟩,⟨Z1981,(R Z6558 u92 92),Z1981,Z1981⟩,Z2764⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R Z5598 u32 32) u93 93),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6871,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u16 Z367 16),(R Z4256 u22 22),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1409 u92 92),(R Z5766 u32 32),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7443 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z613 u80 80),Z4830,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1778,Z6150,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z7726 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5349,Z1008,Z1008⟩,⟨Z2021,Z6630,Z2021,Z2021⟩,Z2790⟩,⟨⟨(R u14 Z265 14),Z3860,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5653 u32 32) u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2203,(R Z6995 u92 92),Z2203,Z2203⟩,Z2962⟩,⟨⟨Z406,(R (R Z4536 u93 93) u112 112),Z406,Z406⟩,⟨Z1467,(R Z5785 u32 32),Z1467,Z1467⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7503 u88 88) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4870,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1853,(R Z6314 u94 94),Z1853,Z1853⟩,⟨Z2637,(R Z7772 u94 94),Z2637,Z2637⟩,Z3353⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨(R u87 Z1071 87),(R Z5380 u32 32),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2054,(R Z6719 u88 88),Z2054,Z2054⟩,Z2827⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z3883,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,⟨Z1323,Z5694,Z1323,Z1323⟩,⟨(R u107 Z2234 107),(R Z7192 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2988⟩,⟨⟨Z489,Z4648,Z489,Z489⟩,⟨(R u87 Z1603 87),Z5962,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2505 49),(R (R Z7588 u92 92) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3205⟩,⟨⟨(R Z906 u22 22),(R Z4986 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1882,Z6422,Z1882,Z1882⟩,⟨Z2665,(R Z7792 u94 94),Z2665,Z2665⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z5019 u32 32),Z960,Z960⟩,⟨Z1944,Z6506,Z1944,Z1944⟩,(R u113 Z2714 113)⟩,⟨⟨Z182,Z3773,Z182,Z182⟩,⟨(R u87 Z1192 87),(R (R Z5466 u22 22) u32 32),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2085,(R Z6842 u92 92),Z2085,Z2085⟩,Z2868⟩,⟨⟨Z354,(R Z4080 u93 93),Z354,Z354⟩,⟨Z1368,(R Z5754 u32 32),Z1368,Z1368⟩,⟨(R u107 Z2277 107),(R Z7402 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z554 107),(R Z4789 u32 32),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1742,Z6078,Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7678 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z5318 u22 22),Z996,Z996⟩,⟨Z1990,(R Z6570 u94 94),Z1990,Z1990⟩,Z2772⟩,⟨⟨(R u1 Z213 1),Z3827,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1267,(R Z5609 u32 32),Z1267,Z1267⟩,⟨Z2155,(R Z6889 u88 88),Z2155,Z2155⟩,(R u49 Z2911 49)⟩,⟨⟨Z372,(R (R Z4332 u22 22) u32 32),Z372,Z372⟩,⟨Z1416,(R Z5770 u32 32),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z7449 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3089⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4845,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1782,Z6182,Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R (R Z7736 u92 92) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,Z5361,Z1025,Z1025⟩,⟨Z2038,(R Z6650 u64 64),Z2038,Z2038⟩,(R Z2810 u23 23)⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨Z1310,(R Z5663 u32 32),Z1310,Z1310⟩,⟨(R u43 Z2210 43),Z7022,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2970⟩,⟨⟨(R u65 Z440 65),(R Z4568 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,Z5817,Z1489,Z1489⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7522 u92 92) u94 94),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4893,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1862,(R Z6362 u92 92),Z1862,Z1862⟩,⟨Z2647,(R Z7777 u94 94),Z2647,Z2647⟩,Z3373⟩⟩,⟨⟨⟨Z162,Z3718,Z162,Z162⟩,⟨Z1128,Z5391,Z1128,Z1128⟩,⟨Z2058,(R Z6739 u94 94),Z2058,Z2058⟩,(R u87 Z2833 87)⟩,⟨⟨(R (R Z326 u15 15) u23 23),Z3976,(R (R Z326 u15 15) u23 23),(R (R Z326 u15 15) u23 23)⟩,⟨Z1327,Z5703,Z1327,Z1327⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7206 u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z2992⟩,⟨⟨Z501,Z4664,Z501,Z501⟩,⟨(R u79 Z1608 79),Z5986,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u113 Z2511 113),(R Z7637 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3209 u94 94)⟩,⟨⟨Z922,Z4996,Z922,Z922⟩,⟨Z1886,Z6438,Z1886,Z1886⟩,⟨Z2670,Z7818,Z2670,Z2670⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3553,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z970,Z5036,Z970,Z970⟩,⟨Z1955,Z6522,Z1955,Z1955⟩,Z2731⟩,⟨⟨Z187,Z3795,Z187,Z187⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5470 u22 22) u32 32),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2094,(R Z6851 u94 94),Z2094,Z2094⟩,Z2874⟩,⟨⟨(R u16 Z358 16),Z4092,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1383,(R Z5758 u32 32),Z1383,Z1383⟩,⟨(R u45 Z2306 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R Z4800 u22 22),Z565,Z565⟩,⟨Z1756,(R Z6098 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z7688 u92 92) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R (R Z5322 u22 22) u112 112),Z1000,Z1000⟩,⟨Z1994,(R Z6585 u94 94),Z1994,Z1994⟩,Z2776⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1279,(R Z5613 u32 32),Z1279,Z1279⟩,⟨Z2175,Z6903,Z2175,Z2175⟩,(R u113 Z2937 113)⟩,⟨⟨Z386,(R Z4452 u112 112),Z386,Z386⟩,⟨Z1423,(R Z5777 u32 32),Z1423,Z1423⟩,⟨(R u45 Z2331 45),(R Z7456 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4860 u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u107 Z1818 107),(R Z6198 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7754 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5371 u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z2046 u111 111),Z6674,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2816⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1314,(R Z5668 u32 32),Z1314,Z1314⟩,⟨(R u43 Z2222 43),(R (R Z7108 u88 88) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2976⟩,⟨⟨Z459,(R Z4576 u32 32),Z459,Z459⟩,⟨(R u14 Z1525 14),Z5826,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R Z2456 u64 64),(R Z7532 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3163⟩,⟨⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R Z4942 u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨Z1869,Z6382,Z1869,Z1869⟩,⟨Z2653,(R Z7782 u94 94),Z2653,Z2653⟩,Z3388⟩⟩,⟨⟨⟨Z166,Z3733,Z166,Z166⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5431 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2063,(R Z6784 u94 94),Z2063,Z2063⟩,Z2843⟩,⟨⟨(R u79 Z331 79),(R Z4011 u32 32),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,(R (R Z5710 u32 32) u93 93),Z1343,Z1343⟩,⟨(R u43 Z2245 43),(R Z7247 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2996⟩,⟨⟨(R Z508 u78 78),Z4692,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u87 (R u79 Z1618 79) 87),Z6014,(R u87 (R u79 Z1618 79) 87),(R u87 (R u79 Z1618 79) 87)⟩,⟨(R u113 Z2516 113),(R (R Z7648 u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z927,Z5001,Z927,Z927⟩,⟨Z1890,(R (R Z6458 u88 88) u94 94),Z1890,Z1890⟩,⟨Z2674,Z7834,Z2674,Z2674⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27050 ok27050)
